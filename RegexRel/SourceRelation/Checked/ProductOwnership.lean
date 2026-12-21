module

public import RegexRel.SourceRelation.Checked.Workers
public import RegexRel.SourceRelation.Checked.Preflight

/-! Ownership on the normal product insertion path. The two step results
are moved into the caller's ProductKey. Its borrow survives both vector
clones. Only the returned key enters HashSet. The original remains live
until one of two distinct drops or a transfer through the node temporary.

The projection uses typed local slots for the live vectors and keys.
The frame names and references are local to one insertion. Allocation,
library vector cloning, set lookup, push, destructor effects and the NFA
methods use their normal-return service contracts. There is no claim
about unwinding, physical pointer provenance or library alias analysis. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.ProductOwnership

open RustSearchMachine (ProductQuery Query Profile Key)
open RustNfaArena (Nfa)
open RustSearchStorage (Store Node nodeAt visitedLookup queuePop)
open RustSearchInit (State)
open RustSearchExpand (ObservationSupply poll outgoing representatives)
open RustSearchSuccessor (Attempt)
open RustSearchResources (fanout)
open RustSearchDriver (Report)
open SourceMatch.Artifact (rows)

abbrev Pair := List Nat × List Nat

structure Make where
  left : Nat
  right : Nat
  deriving DecidableEq, Repr

structure Project where
  fields : Make
  next : Make
  pack : Make
  deriving DecidableEq, Repr

structure Call where
  keyRef : Nat
  returnTo : Nat
  setArg : Nat
  keyArg : Nat
  insertNext : Nat
  deriving DecidableEq, Repr

structure Release where
  reg : Nat
  dest : Nat
  deriving DecidableEq, Repr

structure Program where
  step : Project
  clone : Project
  call : Call
  duplicate : Release
  refusal : Release
  push : Make
  queue : Release
  deriving DecidableEq, Repr

def canonical : Program :=
  ⟨⟨⟨0,1⟩,⟨61,64⟩,⟨100,105⟩⟩, ⟨⟨0,1⟩,⟨1,2⟩,⟨2,4⟩⟩,
    ⟨99,65,111,112,66⟩, ⟨99,48⟩, ⟨99,82⟩, ⟨99,127⟩, ⟨122,48⟩⟩

/-- The candidate reader extracts operands independently of admission.
The inventory checks every other instruction, including the fixed opcode,
result register, receiver and unwind edges. -/
def number (s marker : String) : Option Nat := do
  let [_,tail] := s.splitOn marker | none
  (String.ofList (tail.toList.takeWhile Char.isDigit)).toNat?

def makeOperands (s : String) : Option Make := do
  return ⟨← number s "left: move _", ← number s "right: move _"⟩

def release (s : String) : Option Release := do
  return ⟨← number s "drop(_", ← number s "return: bb"⟩

def readBlocks (worker clone : String) : Option Program := do
  let main := Expansion.blockText (rows worker)
  let sub := Expansion.blockText (rows clone)
  let left ← main 59
  let right ← main 62
  let pack ← main 64
  let insert ← main 65
  let first ← sub 0
  let second ← sub 1
  let node ← main 74
  let queue ← main 75
  let steps : Project :=
    ⟨⟨← number left "ProductKey).",← number right "ProductKey)."⟩,
     ⟨← number (← main 60) "return: bb",← number (← main 63) "return: bb"⟩,
     ← makeOperands pack⟩
  let clones : Project :=
    ⟨⟨← number first "((*_1).",← number second "((*_1)."⟩,
     ⟨← number first "return: bb",← number second "return: bb"⟩,← makeOperands (← sub 2)⟩
  let call : Call :=
    ⟨← number pack "_113 = &_",← number pack "return: bb",← number insert "::insert(move _",
      ← number insert ", move _",← number insert "return: bb"⟩
  return ⟨steps,clones,call,← release (← main 68),← release (← main 72),
    ⟨← number node "_127 = move _",← number node "key: move _"⟩,
    ⟨← number queue ", copy _",← number queue "return: bb"⟩⟩

def candidate (mir : String) : Option Program := do
  let source := rows mir
  readBlocks (← Inventory.product.select source) (← Inventory.ProductKeyClone_clone.select source)

def decode (mir : String) : Option Program := do
  if Inventory.check mir then
    let program ← candidate mir
    if program = canonical then some program else none
  else none

theorem decode_iff {mir : String} {p : Program} :
    decode mir = some p ↔ Inventory.check mir = true ∧ candidate mir = some p ∧ p = canonical := by
  unfold decode
  cases Inventory.check mir with
  | false => simp
  | true =>
    cases candidate mir with
    | none => simp
    | some actual =>
      by_cases h : actual = canonical
      · subst actual
        simp
        exact fun h => h.symm
      · simp [h]
        intro e
        exact fun a => h (e.trans a)

theorem bodies {mir : String} {p : Program} (ok : decode mir = some p) :
    Inventory.product.select (rows mir) = some Inventory.product.text ∧
    Inventory.ProductKeyClone_clone.select (rows mir) = some Inventory.ProductKeyClone_clone.text ∧
    readBlocks Inventory.product.text Inventory.ProductKeyClone_clone.text = some p := by
  obtain ⟨pin,read,_⟩ := decode_iff.mp ok
  have a := Inventory.checked_product pin
  have b := (Inventory.checked_body pin
    (show Inventory.ProductKeyClone_clone ∈ Inventory.bodies by simp [Inventory.bodies])).1
  refine ⟨a,b,?_⟩
  simpa [candidate,a,b] using read

/-- Two typed register slots. A move empties its source before the
second operand is evaluated, even when both vectors have equal contents. -/
structure Slots (α : Type) where
  first : Option α
  second : Option α
  deriving DecidableEq, Repr

def Slots.take (s : Slots α) (address : Make) (reg : Nat) : Option (α × Slots α) := do
  if reg == address.left then
    return (← s.first,{s with first := none})
  else if reg == address.right then
    return (← s.second,{s with second := none})
  else none

theorem take_twice (s : Slots α) (address : Make) (reg : Nat) {x : α} {rest : Slots α}
    (moved : s.take address reg = some (x,rest)) : rest.take address reg = none := by
  unfold Slots.take at *
  split at moved
  · rename_i h
    obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp moved
    cases e
    rw [ite_eq_left h]; rfl
  · rename_i h
    split at moved
    · rename_i k
      obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp moved
      cases e
      rw [ite_eq_right h,ite_eq_left k]; rfl
    · contradiction

def assemble (address operands : Make) (left right : List Nat) : Option Pair := do
  let regs : Slots (List Nat) := ⟨some left,some right⟩
  let (a,rest) ← regs.take address operands.left
  let (b,_) ← rest.take address operands.right
  return (a,b)

theorem cannot_reuse (address : Make) (reg : Nat) (left right : List Nat) :
    assemble address ⟨reg,reg⟩ left right = none := by
  simp only [assemble]
  cases moved : (Slots.mk (some left) (some right)).take address reg with
  | none => rfl
  | some pair =>
    obtain ⟨a,rest⟩ := pair
    simp [take_twice _ _ _ moved]

def project (pair : Pair) : Nat → Option (List Nat)
  | 0 => some pair.1
  | 1 => some pair.2
  | _ => none

/-- Caller slots 99 and 112 are live across a call at bb64. The borrowed
reference in the callee is read-only. Its target must be a live key. -/
abbrev Caller := Slots Pair

def callerRegs : Make := ⟨99,112⟩

def borrow (s : Caller) (reg field : Nat) : Option (List Nat) := do
  let key ← if reg == 99 then s.first else if reg == 112 then s.second else none
  project key field

def cloneKey (p : Program) (s : Caller) : Option Caller := do
  guard s.second.isNone
  let a ← borrow s p.call.keyRef p.clone.fields.left
  guard (p.clone.next.left == 1)
  let b ← borrow s p.call.keyRef p.clone.fields.right
  guard (p.clone.next.right == 2)
  let returned ← assemble ⟨2,4⟩ p.clone.pack a b
  guard (p.call.returnTo == 65)
  return {s with second := some returned}

theorem clone_preserves (key : Pair) :
    cloneKey canonical ⟨some key,none⟩ = some ⟨some key,some key⟩ ∧
    borrow ⟨some key,some key⟩ 99 0 = some key.1 ∧
    borrow ⟨some key,some key⟩ 99 1 = some key.2 := by
  exact ⟨rfl,rfl,rfl⟩

theorem clone_requires_owner (p : Program) :
    cloneKey p ⟨none,none⟩ = none := by
  simp [cloneKey,borrow]

theorem cannot_overwrite (p : Program) (s : Option Pair) (key : Pair) :
    cloneKey p ⟨s,some key⟩ = none := by simp [cloneKey]

/-- From bb64 to the insertion-result switch. Moving the clone into the
set cannot consume the key reserved for a new search node. -/
structure Pending where
  caller : Caller
  visited : List Pair
  fresh : Bool

def insert (p : Program) (key : Pair) (visited : List Pair) : Option Pending := do
  let ready ← cloneKey p ⟨some key,none⟩
  guard (p.call.setArg == 111)
  let (payload,rest) ← ready.take callerRegs p.call.keyArg
  let fresh := !visited.contains payload
  let next := if fresh then visited ++ [payload] else visited
  guard (p.call.insertNext == 66)
  return ⟨rest,next,fresh⟩

def pending (key : Pair) (visited : List Pair) : Pending :=
  ⟨⟨some key,none⟩,if !visited.contains key then visited ++ [key] else visited,!visited.contains key⟩

theorem insert_exact (key : Pair) (visited : List Pair) :
    insert canonical key visited = some (pending key visited) := by
  rfl

theorem key_survives {mir : String} {p : Program} (ok : decode mir = some p)
    (key : Pair) (visited : List Pair) {s : Pending} (ran : insert p key visited = some s) :
    s.caller.take callerRegs 112 = none ∧ borrow s.caller 112 0 = none ∧
    borrow s.caller 99 0 = some key.1 ∧ borrow s.caller 99 1 = some key.2 ∧
    (s.fresh = true ↔ key ∉ visited) := by
  rw [(decode_iff.mp ok).2.2,insert_exact] at ran
  cases ran
  exact ⟨rfl,rfl,rfl,rfl,by simp [pending]⟩

inductive Disposal where
  | drop (site : Nat)
  | transfer (key : Pair)
  deriving DecidableEq, Repr

structure Exit where
  residual : Caller
  visited : List Pair
  action : Disposal
  resumeAt : Nat
  deriving DecidableEq, Repr

def finishDrop (op : Release) (s : Pending) (site dest : Nat) : Option Exit := do
  let (_,rest) ← s.caller.take callerRegs op.reg
  guard (op.dest == dest)
  return ⟨rest,s.visited,.drop site,op.dest⟩

/-- The node constructor reads temporary 127, which becomes live only
after the move from 99. Register 112 must have been consumed by insert. -/
def transfer (p : Program) (s : Pending) : Option Exit := do
  let (key,rest) ← s.caller.take callerRegs p.push.left
  guard rest.second.isNone
  let tmp := Slots.mk (some key) (none : Option Pair)
  let (payload,_) ← tmp.take ⟨127,99⟩ p.push.right
  guard (p.queue.reg == 122 && p.queue.dest == 48)
  return ⟨rest,s.visited,.transfer payload,p.queue.dest⟩

def round (p : Program) (branch : SourceBridgeSearch.Program) (count cap : Nat)
    (key : Pair) (visited : List Pair) : Option Exit := do
  let s ← insert p key visited
  match ← branch.execute s.fresh count cap with
  | .duplicate => finishDrop p.duplicate s 68 48
  | .refused => finishDrop p.refusal s 72 82
  | .append => transfer p s

def vacant : Caller := ⟨none,none⟩

theorem round_duplicate (key : Pair) (visited : List Pair) (count cap : Nat)
    (present : key ∈ visited) :
    round canonical SourceBridgeSearch.canonical count cap key visited =
      some ⟨vacant,visited,.drop 68,48⟩ := by
  simp only [round,insert_exact,pending,List.contains_iff_mem.mpr present]
  rfl

theorem round_fresh (key : Pair) (visited : List Pair) (count cap : Nat)
    (fresh : key ∉ visited) :
    round canonical SourceBridgeSearch.canonical count cap key visited =
      some ⟨vacant,visited ++ [key],if cap ≤ count then .drop 72 else .transfer key,
        if cap ≤ count then 82 else 48⟩ := by
  have miss : visited.contains key = false := by simpa using fresh
  have branch : SourceBridgeSearch.canonical.execute true count cap =
      some (if cap ≤ count then .refused else .append) := by
    by_cases full : cap ≤ count <;>
      simp [SourceBridgeSearch.Program.execute,SourceBridgeSearch.Comparison.test,
        SourceBridgeSearch.canonical,full]
  simp only [round,insert_exact,pending,miss,Bool.not_false,Bind.bind,Option.bind_some,branch]
  by_cases full : cap ≤ count <;> simp only [full,↓reduceIte] <;> rfl

/-- A completed iteration invalidates both borrows and every additional
move from either owner. The refusal arm is the only return to bb82. -/
theorem no_reuse {mir : String} {p : Program} (admitted : decode mir = some p)
    {count cap : Nat} {key : Pair} {visited : List Pair} {out : Exit}
    (ran : round p SourceBridgeSearch.canonical count cap key visited = some out) :
    (∀ idx fld, borrow out.residual idx fld = none) ∧
    (∀ idx, out.residual.take callerRegs idx = none) ∧
    (out.resumeAt = 82 ↔ key ∉ visited ∧ cap ≤ count) := by
  have clear : ∀ idx fld, borrow vacant idx fld = none := by
    intro idx fld
    simp [borrow,vacant]
  have dead : ∀ idx, vacant.take callerRegs idx = none := by
    intro idx
    simp [Slots.take,vacant]
  rw [(decode_iff.mp admitted).2.2] at ran
  by_cases seen : key ∈ visited
  · rw [round_duplicate _ _ _ _ seen] at ran
    cases ran
    exact ⟨clear,dead,by simp [seen]⟩
  · rw [round_fresh _ _ _ _ seen] at ran
    cases ran
    refine ⟨clear,dead,?_⟩
    by_cases full : cap ≤ count <;> simp [seen,full]

theorem drop_requires_owner {mir : String} {p : Program} (ok : decode mir = some p)
    {key : Pair} {visited : List Pair} {s : Pending} (ran : insert p key visited = some s)
    (op : Release) (site dest : Nat) :
    (finishDrop op s site dest).isSome = true ↔ op.reg = 99 ∧ op.dest = dest := by
  rw [(decode_iff.mp ok).2.2,insert_exact] at ran
  cases ran
  by_cases h : op.reg = 99
  · by_cases e : op.dest = dest <;> simp [finishDrop,Slots.take,callerRegs,pending,h,e]
  · simp [finishDrop,Slots.take,callerRegs,pending,h]

variable {k : ProductQuery} {l r : Nfa}

def step (p : Program) (profile : Profile (.product k l r))
    (pair : Pair) (letter : Scalar) : Option Pair := do
  let a ← project pair p.step.fields.left
  let x ← RustNfaStep.step l profile.1.capacity a letter
  guard (p.step.next.left == 61)
  let b ← project pair p.step.fields.right
  let y ← RustNfaStep.step r profile.2.capacity b letter
  guard (p.step.next.right == 64)
  assemble ⟨100,105⟩ p.step.pack x y

theorem step_exact (profile : Profile (.product k l r)) (pair : Pair) (letter : Scalar) :
    step canonical profile pair letter =
      RustSearchMachine.step (.product k l r) profile pair letter := by
  cases profile
  cases pair
  rfl

abbrev Live (k : ProductQuery) (l r : Nfa) := State (.product k l r)

def resume (s : Live k l r) (out : Exit) (parent : Nat) (letter : Scalar) :
    Option (Attempt (.product k l r)) :=
  let store := {s.store with visited := out.visited}
  match out.action, out.resumeAt with
  | .drop 68,48 => some (.duplicate {s with store})
  | .drop 72,82 => some (.limit {s with store})
  | .transfer payload,48 =>
    let id := store.nodes.length
    let nodes := store.nodes ++ [Node.mk payload (some (parent,letter))]
    some (.queued id {s with store := {store with nodes,queue := store.queue ++ [id]}})
  | _,_ => none

open MatchRelG3CliEndpoint (wordMax)

/-- The overflow assertion precedes the first NFA call. Its failed path
cannot produce a capacity refusal or a deadline reply. -/
def attempt (p : Program) (edges : Expansion.Program) (profile : Profile (.product k l r))
    (cap : Nat) (before : Live k l r) (parent : Nat) (letter : Scalar) :
    Option (Attempt (.product k l r)) := do
  let generated ← Expansion.generatedNext (some wordMax) before.generated edges.productEdges.increment
  let current ← nodeAt before.store parent
  let key ← step p profile current.key letter
  let out ← round p edges.productInsertion before.store.nodes.length cap key before.store.visited
  resume {before with generated} out parent letter

theorem overflow (p : Program) (profile : Profile (.product k l r))
    (cap : Nat) (before : Live k l r) (parent : Nat) (letter : Scalar)
    (full : wordMax ≤ before.generated) :
    attempt p Expansion.canonical profile cap before parent letter = none := by
  have bad : ¬before.generated + 1 ≤ wordMax := by omega
  simp [attempt,Expansion.generatedNext,Expansion.canonical,bad]

theorem attempt_exact (profile : Profile (.product k l r))
    (cap : Nat) (before : Live k l r) (parent : Nat) (letter : Scalar)
    (room : before.generated < wordMax) :
    attempt canonical Expansion.canonical profile cap before parent letter =
      Search.attempt profile cap before parent letter := by
  have add : Expansion.generatedNext (some wordMax) before.generated
      Expansion.canonical.productEdges.increment = some (before.generated + 1) :=
    Expansion.generatedNext_fits _ _ room
  unfold attempt Search.attempt
  rw [add]
  cases selected : nodeAt before.store parent with
  | none => rfl
  | some current =>
    simp only [Bind.bind,Option.bind_some,step_exact]
    cases computed : RustSearchMachine.step (.product k l r) profile current.key letter with
    | none => rfl
    | some key =>
      have program : Expansion.canonical.productInsertion = SourceBridgeSearch.canonical := rfl
      simp only [Option.bind_some,program,RustSearchStorage.visited_lookup_exact]
      by_cases seen : key ∈ before.store.visited
      · rw [round_duplicate _ _ _ _ seen,ite_eq_left seen]
        rfl
      · rw [round_fresh _ _ _ _ seen,ite_eq_right seen]
        by_cases full : cap ≤ before.store.nodes.length <;> simp only [full,↓reduceIte] <;> rfl

/-- The observation cursor is a bound on indexing the external trace.
It is a model guard, distinct from the generated counter in bb57. -/
def scan (p : Program) (edges : Expansion.Program) (profile : Profile (.product k l r))
    (cap parent deadline : Nat) (clock : ObservationSupply) :
    List Scalar → Live k l r → Option (RustSearchExpand.Result (.product k l r))
  | [], s => do
    let more ← Expansion.iteratorContinues (.product k l r)
      (edges.productEdges.iteratorTarget false)
    if more then none else return .complete s
  | letter :: later, s => do
    let more ← Expansion.iteratorContinues (.product k l r)
      (edges.productEdges.iteratorTarget true)
    if !more then return .complete s
    if wordMax ≤ s.observations then none else
      let polled := poll s
      let late ← Expansion.deadlineStops (.product k l r)
        (edges.productEdges.deadlineTarget (clock s.observations) deadline)
      if late then return .timeout polled (letter :: later)
      match ← attempt p edges profile cap polled parent letter with
      | .limit after => return .limit after later
      | .duplicate after | .queued _ after =>
        scan p edges profile cap parent deadline clock later after

theorem attempted_poll {q : Query} (profile : Profile q) (cap parent : Nat)
    (before after : State q) (letter : Scalar) {id : Nat}
    (ran : Search.attempt profile cap (poll before) parent letter = some (.duplicate after) ∨
      Search.attempt profile cap (poll before) parent letter = some (.queued id after)) :
    after.observations = before.observations + 1 ∧ after.generated = before.generated + 1 := by
  unfold Search.attempt at ran
  rcases ran with ran | ran
  all_goals
    obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    dsimp only at ran
    split at ran <;> try split at ran
    all_goals cases ran
  all_goals exact ⟨rfl,rfl⟩

theorem scan_exact (profile : Profile (.product k l r)) (cap parent deadline : Nat)
    (clock : ObservationSupply) (letters : List Scalar) (before : Live k l r)
    (adds : before.generated + letters.length ≤ wordMax)
    (reads : before.observations + letters.length ≤ wordMax) :
    scan canonical Expansion.canonical profile cap parent deadline clock letters before =
      Search.expand profile cap parent deadline clock letters before := by
  induction letters generalizing before with
  | nil => rfl
  | cons letter tail ih =>
    have time := Expansion.canonical_deadline (.product k l r) (clock before.observations) deadline
    change Expansion.deadlineStops (.product k l r)
      (Expansion.canonical.productEdges.deadlineTarget _ _) = _ at time
    have iter : Expansion.iteratorContinues (.product k l r)
        (Expansion.canonical.productEdges.iteratorTarget true) = some true := rfl
    simp only [List.length_cons] at adds reads
    have safe : ¬wordMax ≤ before.observations := by omega
    have room : (poll before).generated < wordMax := by
      change before.generated < wordMax
      omega
    rw [scan, Search.expand]
    simp only [iter, Bind.bind,Option.bind_some,Bool.not_true,Bool.false_eq_true,
      safe,↓reduceIte,time,decide_eq_true_eq]
    by_cases late : deadline ≤ clock before.observations
    · simp [late]
    · simp only [late,↓reduceIte,attempt_exact profile cap _ parent letter room]
      cases ran : Search.attempt profile cap (poll before) parent letter with
      | none => rfl
      | some result =>
        cases result with
        | limit => rfl
        | duplicate after =>
          have h := attempted_poll (id := 0) profile cap parent before after letter (.inl ran)
          exact ih after (by omega) (by omega)
        | queued id after =>
          have h := attempted_poll (id := id) profile cap parent before after letter (.inr ran)
          exact ih after (by omega) (by omega)

def listEdges (q : Query) (key : Key q) : Option (List Scalar) :=
  (outgoing q key).map representatives

def expandAt (enumerate : Key (.product k l r) → Option (List Scalar)) (p : Program)
    (edges : Expansion.Program) (profile : Profile (.product k l r)) (cap deadline : Nat)
    (clock : ObservationSupply) (id : Nat) (before : Live k l r) :
    Option (RustSearchExpand.Result (.product k l r)) := do
  let node ← nodeAt before.store id
  let letters ← enumerate node.key
  scan p edges profile cap id deadline clock letters before

def boundedHead (image : Image) (deadline : Nat) (clock : ObservationSupply)
    {q : Query} (fuel : Nat) (s : State q) : Option (Head q) :=
  if fuel = 0 ∨ s.store.queue = [] ∨ s.observations < wordMax then
    readHead image deadline clock fuel s
  else none

def executeWith (enumerate : Key (.product k l r) → Option (List Scalar)) (p : Program)
    (image : Image) (profile : Profile (.product k l r)) (cap deadline : Nat)
    (clock : ObservationSupply) : Option (Report (.product k l r)) :=
  (readSeed image profile).bind (loop (boundedHead image deadline clock)
    (expandAt enumerate p image.edges profile cap deadline clock) (max 1 cap))

def execute (p : Program) (image : Image) (profile : Profile (.product k l r))
    (cap deadline : Nat) (clock : ObservationSupply) : Option (Report (.product k l r)) :=
  executeWith (listEdges (.product k l r)) p image profile cap deadline clock

theorem executeWith_exact {enumerate : Key (.product k l r) → Option (List Scalar)}
    (eq : ∀ key, enumerate key = (outgoing (.product k l r) key).map representatives)
    (p : Program) (image : Image) (profile : Profile (.product k l r))
    (cap deadline : Nat) (clock : ObservationSupply) :
    executeWith enumerate p image profile cap deadline clock =
      execute p image profile cap deadline clock := by
  have same : enumerate = listEdges (.product k l r) := funext eq
  rw [same]; rfl

open RustSearchExpand (Ready)
open RustSearchInit (rootStore)

/-- The projected head is in range whenever a poll is needed. Exhaustion
does not read the clock, even at the maximal cursor. -/
theorem head_exact {q : Query} (deadline : Nat) (clock : ObservationSupply)
    (fuel : Nat) (s : State q)
    (space : s.observations + fuel * (fanout q + 1) ≤ wordMax) :
    boundedHead supported deadline clock fuel s = headSpec deadline clock fuel s := by
  have ok : fuel = 0 ∨ s.store.queue = [] ∨ s.observations < wordMax := by
    cases fuel with
    | zero => exact .inl rfl
    | succ j =>
      rw [Nat.succ_mul] at space
      exact .inr (.inr (by omega))
  rw [boundedHead,ite_eq_left ok,head_supported]

theorem pop_ready {q : Query} (profile : Profile q) (cap id : Nat)
    (s : State q) (tail : List Nat) (ready : Ready profile cap s)
    (pop : s.store.queue = id :: tail) :
    Ready profile cap (poll {s with store := {s.store with queue := tail}}) := by
  have le : tail.length ≤ s.store.queue.length := by simp [pop]
  obtain ⟨wf,parents,edges,count,queued⟩ := ready
  exact ⟨⟨wf.nodesFit,wf.keysFit,le.trans wf.queueFits,wf.uniqueNodes,wf.uniqueKeys,wf.admitted,
    fun j mem => wf.queued j (pop ▸ List.mem_cons_of_mem id mem),wf.synchronized,wf.pendingNew⟩,
    ⟨parents.root,parents.child⟩,⟨edges.initialized,edges.connected⟩,count,le.trans queued⟩

/-- A nonterminal scan re-establishes the full search invariant, including
predecessor edges and synchronization of the node arena and visited keys.
The timing and generated bounds are carried separately through the scan. -/
theorem scan_account (profile : Profile (.product k l r)) (cap deadline : Nat)
    (clock : ObservationSupply) (id : Nat) (s : Live k l r)
    (node : Node (.product k l r)) (selected : nodeAt s.store id = some node)
    (ready : Ready profile cap s)
    (adds : s.generated + fanout (.product k l r) ≤ wordMax)
    (reads : s.observations + fanout (.product k l r) ≤ wordMax) :
    let worker := expandAt (listEdges (.product k l r)) canonical Expansion.canonical
      profile cap deadline clock id s
    worker = Search.expandAt profile cap id deadline clock s ∧
    ∀ after, worker = some (.complete after) →
      Ready profile cap after ∧
      after.generated ≤ s.generated + fanout (.product k l r) ∧
      after.observations ≤ s.observations + fanout (.product k l r) := by
  have valid : RustSearchMachine.Valid (.product k l r) node.key :=
    ready.store.admitted node.key ((ready.store.synchronized node.key).mpr
      (.inl (List.mem_map_of_mem (List.mem_of_getElem? selected))))
  have bounds := RustSearchResources.outgoing_bound (.product k l r) node.key
  obtain ⟨labels,outcome,listed,computed,account⟩ :=
    RustSearchExpand.expand_contract profile cap id deadline wordMax clock s node ready selected
      (fun ls h => (Nat.add_le_add_left (bounds ls valid h) _).trans adds)
  have limit := (RustSearchExpand.length_bound labels).trans (bounds labels valid listed)
  have equal : expandAt (listEdges (.product k l r)) canonical Expansion.canonical
      profile cap deadline clock id s = Search.expandAt profile cap id deadline clock s := by
    simp only [expandAt,listEdges,selected,listed,Option.map_some,Search.expandAt,
      Bind.bind,Option.bind_some]
    exact scan_exact profile cap id deadline clock _ _
      ((Nat.add_le_add_left limit _).trans adds) ((Nat.add_le_add_left limit _).trans reads)
  refine ⟨equal,?_⟩
  intro after ran
  have live : Search.Live cap s := ⟨ready.store.nodesFit,ready.counts,ready.queue⟩
  have agrees := (Search.expandAt_agrees profile cap id deadline clock s live).1
  have same := Option.some.inj (computed.symm.trans (agrees.symm.trans (equal.symm.trans ran)))
  subst outcome
  obtain ⟨kept,_,count,time⟩ := account
  exact ⟨kept,by rw [count]; exact Nat.add_le_add_left limit _,
    by rw [time]; exact Nat.add_le_add_left limit _⟩

theorem loop_exact (profile : Profile (.product k l r)) (cap deadline : Nat)
    (clock : ObservationSupply) (fuel : Nat) (s : Live k l r)
    (ready : Ready profile cap s)
    (adds : s.generated + fuel * fanout (.product k l r) ≤ wordMax)
    (reads : s.observations + fuel * (fanout (.product k l r) + 1) ≤ wordMax) :
    loop (boundedHead supported deadline clock)
      (expandAt (listEdges (.product k l r)) canonical Expansion.canonical
        profile cap deadline clock) fuel s =
      Search.drive profile cap deadline clock fuel s := by
  induction fuel generalizing s with
  | zero =>
    rw [loop,head_exact _ _ _ s reads,headSpec,Search.drive]
    cases queuePop s.store <;> rfl
  | succ fuel ih =>
    rw [loop,head_exact _ _ _ s reads,headSpec,Search.drive]
    cases pop : s.store.queue with
    | nil => simp [queuePop,pop]
    | cons id tail =>
      let active := poll {s with store := {s.store with queue := tail}}
      have kept : Ready profile cap active := pop_ready profile cap id s tail ready pop
      have added : active.generated = s.generated := rfl
      have polled : active.observations = s.observations + 1 := rfl
      rw [Nat.succ_mul] at adds reads
      simp only [queuePop,pop]
      by_cases late : deadline ≤ clock s.observations
      · simp [late]
      · simp only [late,↓reduceIte,Bind.bind]
        cases found : nodeAt active.store id with
        | none => rfl
        | some node =>
          simp only [Option.bind_some]
          cases RustSearchMachine.queryBad (.product k l r) node.key with
          | none => rfl
          | some hit =>
            simp only [Option.bind_some]
            cases hit with
            | true => cases Search.sourceReconstruct active.store id <;> rfl
            | false =>
              obtain ⟨equal,account⟩ :=
                scan_account profile cap deadline clock id active node found kept (by omega) (by omega)
              change (expandAt _ _ _ _ _ _ _ id active >>= _) =
                (Search.expandAt profile cap id deadline clock active >>= _)
              rw [← equal]
              cases ran : expandAt (listEdges (.product k l r)) canonical Expansion.canonical
                  profile cap deadline clock id active with
              | none => rfl
              | some result =>
                cases result with
                | complete after =>
                  obtain ⟨valid,used,read⟩ := account after ran
                  exact ih after valid (by omega) (by omega)
                | timeout | limit => rfl

/-- Both the operational arithmetic assertion and the external trace
cursor bound follow from preparation of the actual product profile. -/
theorem execute_exact {mir : String} {p : Program} {image : Image}
    (admitted : Checked.decode mir = some image) (owned : decode mir = some p)
    (profile : Profile (.product k l r)) (cap deadline : Nat) (clock : ObservationSupply)
    (safe : Resource.prepareCheck cap ⟨.product k l r,profile⟩ = true) :
    execute p image profile cap deadline clock = Checked.execute image profile cap deadline clock := by
  rw [Checked.execute_exact admitted]
  obtain rfl := (Checked.decode_iff.mp admitted).2.2
  obtain rfl := (decode_iff.mp owned).2.2
  have width := (Resource.prepare_check_width cap ⟨.product k l r,profile⟩ safe).2
  have pos := width.positive
  obtain ⟨key,started,valid,_⟩ := RustSearchMachine.start_correct (.product k l r) profile
  rw [execute,executeWith,seed_supported,seedSpec,Search.run]
  simp only [started,Bind.bind,Option.bind_some,max_eq_right (Nat.succ_le_of_lt pos)]
  refine loop_exact profile cap deadline clock _ _ ?_ ?_ ?_
  · exact ⟨RustSearchInit.exact_root_store key _ valid ⟨pos,Nat.zero_lt_succ _,pos⟩,
      RustSearchInit.root_parents key,RustSearchInit.root_edges profile key started,
      rfl,Nat.le_refl _⟩
  · simpa using width.transitions
  · simpa using width.observations

end RegexRel.SourceRelation.Checked.ProductOwnership
