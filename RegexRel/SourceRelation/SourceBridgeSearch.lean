module

public import RegexRel.SourceRelation.Pin
public import RegexRel.SourceRelation.Search

/-! Decode and execute the insertion-result and cap branches of the pinned
product worker. The branch targets determine whether the pending key is
dropped as a duplicate, reported as a refusal, or allocated and queued. -/

@[expose] public section
namespace RegexRel.SourceRelation.SourceBridgeSearch

open SourceMatch.Artifact (rows)
open RustSearchMachine RustSearchStorage RustSearchInit
open RustSearchSuccessor (Attempt)

def worker : Pin.Body := Pin.analysisBodies[10]'(by decide)

def insertSwitch : Pin.Block := worker.blocks[21]'(by decide)

def capSwitch : Pin.Block := worker.blocks[24]'(by decide)

inductive Comparison where
  | ge | gt
  deriving DecidableEq

def Comparison.test : Comparison → Nat → Nat → Bool
  | .ge, count, cap => decide (cap ≤ count)
  | .gt, count, cap => decide (cap < count)

structure Program where
  inserted : Nat × Nat
  compare : Comparison
  capacity : Nat × Nat
  deriving DecidableEq

def canonical : Program := ⟨(68, 67), .ge, (73, 70)⟩

/-- The recognized register and destination layout gives explicit meanings
to the two switches. The comparison opcode is decoded independently of
the switch outcomes. -/
def decodeBranches (insertion cap : String) : Option Program :=
  if insertion == "        switchInt(move _110) -> [0: bb68, otherwise: bb67];\n" then
    if cap == r###"        _117 = copy ((*_4).1: usize);
        _114 = Ge(move _115, move _117);
        switchInt(move _114) -> [0: bb73, otherwise: bb70];
"### then some ⟨(68, 67), .ge, (73, 70)⟩
    else if cap == r###"        _117 = copy ((*_4).1: usize);
        _114 = Gt(move _115, move _117);
        switchInt(move _114) -> [0: bb73, otherwise: bb70];
"### then some ⟨(68, 67), .gt, (73, 70)⟩
    else none
  else none

def decode (mir : String) : Option Program := do
  let body ← worker.select (rows mir)
  let insertion ← insertSwitch.select (rows body)
  let cap ← capSwitch.select (rows body)
  decodeBranches insertion cap

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem decode_checked {mir : String} (pin : Pin.check mir = true) : decode mir = some canonical := by
  have workerPresent : worker ∈ Pin.analysisBodies := List.getElem_mem _
  have insertPresent : insertSwitch ∈ worker.blocks := List.getElem_mem _
  have capPresent : capSwitch ∈ worker.blocks := List.getElem_mem _
  obtain ⟨body, selected, inserted⟩ := Pin.admitted_block pin workerPresent insertPresent
  obtain ⟨body', selected', cap⟩ := Pin.admitted_block pin workerPresent capPresent
  rw [selected] at selected'
  cases Option.some.inj selected'
  simp only [decode, selected, inserted, cap, Bind.bind, Option.bind]
  decide +kernel

inductive Next where
  | duplicate | refused | append
  deriving DecidableEq

def Program.execute (program : Program) (fresh : Bool) (count cap : Nat) : Option Next :=
  match (if fresh then program.inserted.2 else program.inserted.1) with
  | 68 => some .duplicate
  | 67 =>
    match (if program.compare.test count cap then program.capacity.2 else program.capacity.1) with
    | 70 => some .refused
    | 73 => some .append
    | _ => none
  | _ => none

theorem pinned_duplicate_bypasses_cap {mir : String} (pin : Pin.check mir = true) (count cap : Nat) :
    (decode mir).bind (fun program => program.execute false count cap) = some .duplicate := by
  rw [decode_checked pin]
  rfl

theorem pinned_fresh_capacity {mir : String} (pin : Pin.check mir = true) (count cap : Nat) :
    (decode mir).bind (fun program => program.execute true count cap) =
      some (if cap ≤ count then .refused else .append) := by
  rw [decode_checked pin]
  by_cases h : cap ≤ count <;> simp [Program.execute, Comparison.test, canonical, h]

/-- Apply the chosen successor to the local product store. The fresh key
has already been placed in the visited set when the cap result is consumed. -/
def applyBranch {query : Query} (advanced : State query) (key : Key query)
    (parent : Nat) (letter : Scalar) : Next → Attempt query
  | .duplicate => .duplicate advanced
  | .refused =>
    .limit {advanced with store := {advanced.store with visited := advanced.store.visited ++ [key]}}
  | .append =>
    let id := advanced.store.nodes.length
    .queued id {advanced with store := ⟨advanced.store.nodes ++ [⟨key, some (parent, letter)⟩],
      advanced.store.visited ++ [key], advanced.store.queue ++ [id]⟩}

def run {query : Query} (mir : String) (profile : Profile query) (cap : Nat)
    (before : State query) (parent : Nat) (letter : Scalar) : Option (Attempt query) := do
  let program ← decode mir
  let advanced := {before with generated := before.generated + 1}
  let current ← nodeAt before.store parent
  let key ← step query profile current.key letter
  let branch ← program.execute (!visitedLookup before.store key) before.store.nodes.length cap
  pure (applyBranch advanced key parent letter branch)

theorem run_exact {mir : String} (pin : Pin.check mir = true)
    (kind : ProductQuery) (left right : RustNfaArena.Nfa)
    (profile : Profile (.product kind left right)) (cap : Nat)
    (before : State (.product kind left right)) (parent : Nat) (letter : Scalar) :
    run mir profile cap before parent letter = Search.attempt profile cap before parent letter := by
  unfold run Search.attempt
  rw [decode_checked pin]
  change (nodeAt before.store parent >>= _) = (nodeAt before.store parent >>= _)
  cases selected : nodeAt before.store parent with
  | none => rfl
  | some current =>
    simp only [Bind.bind, Option.bind]
    cases moved : step (.product kind left right) profile current.key letter with
    | none => rfl
    | some key =>
      cases seen : visitedLookup before.store key <;> by_cases full : cap ≤ before.store.nodes.length <;>
        simp [moved, seen, full, Program.execute, Comparison.test, canonical, applyBranch]

end RegexRel.SourceRelation.SourceBridgeSearch
