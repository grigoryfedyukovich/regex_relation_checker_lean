module

public import RegexRel.SourceMatch.Trust.WorkerCounter
public import RegexRel.SourceMatch.Trust.RouteBranches

@[expose] public section
namespace RegexRel.SourceMatch.Trust

open RustNfaMatch (Key)
open MatchRelA4Matches (Methods)
open MatchRelC3Timed (Fault Invocation)
open MatchRelC3Seen (Calls LiveRunning)
open MatchSource (asNanos nanos)

def checkLoopWiring (blocks : List PublicPin.Block) : Bool :=
  let operations := fun (pc : Nat) => blocks[pc]?.map fun b => b.statements ++ [b.terminator]
  operations 21 == some ["_13 = move (_36.0: usize);", "_39 = &_7;",
    "_38 = <Vec<usize> as Deref>::deref(copy _39) -> [return: bb22, unwind unreachable];"] &&
  operations 22 == some ["_37 = Nfa::step(copy _1, copy _38, copy _20) -> [return: bb23, unwind unreachable];"] &&
  (blocks[30]?.map (·.terminator)) == some "drop(_37) -> [return: bb47, unwind unreachable];" &&
  operations 31 == some ["_58 = &mut _8;", "_60 = &_37;",
    "_59 = <Vec<usize> as Clone>::clone(move _60) -> [return: bb32, unwind unreachable];"] &&
  operations 32 == some ["_57 = HashSet::<Vec<usize>>::insert(move _58, move _59) -> [return: bb33, unwind unreachable];"] &&
  operations 33 == some ["_61 = move _37;", "drop(_7) -> [return: bb34, unwind unreachable];"] &&
  operations 34 == some ["_7 = move _61;", "goto -> bb9;"]

theorem pinned_loop_wiring : checkLoopWiring PublicPin.pin6609.blocks = true := by decide +kernel

def loopDeclarations : List String :=
  ["            let mut _7: std::vec::Vec<usize>;",
   "                let mut _8: std::collections::HashSet<std::vec::Vec<usize>>;",
   "                            let _20: char;",
   "                                let _37: std::vec::Vec<usize>;",
   "    let _38: &[usize];",
   "    let _39: &std::vec::Vec<usize>;",
   "    let mut _58: &mut std::collections::HashSet<std::vec::Vec<usize>>;",
   "    let mut _59: std::vec::Vec<usize>;",
   "    let mut _60: &std::vec::Vec<usize>;",
   "    let mut _61: std::vec::Vec<usize>;"]

structure OwnerPlan where
  current : Nat
  candidate : Nat
  temporary : Nat
  deriving DecidableEq, Repr

def decodeOwnerPlan (blocks : List PublicPin.Block) : Option OwnerPlan := do
  let moveBlock ← blocks[33]?
  let storeBlock ← blocks[34]?
  let [save] := moveBlock.statements | none
  let [restore] := storeBlock.statements | none
  let (temporary, .operand (.move candidate)) ← decodeAssignment save | none
  let .drop current 34 ← decodeTerminator moveBlock.terminator | none
  let (destination, .operand (.move transfer)) ← decodeAssignment restore | none
  let .jump 9 ← decodeTerminator storeBlock.terminator | none
  guard (destination == current && transfer == temporary)
  guard (current != candidate && current != temporary && candidate != temporary)
  return ⟨current, candidate, temporary⟩

def pinnedOwnerPlan : OwnerPlan := ⟨7, 37, 61⟩

theorem pinned_owner_plan : decodeOwnerPlan PublicPin.pin6609.blocks = some pinnedOwnerPlan := by
  decide +kernel

structure WorkerLoopCertificate (rows : List String) where
  counter : WorkerCounterCertificate rows
  branches : WorkerBranchCertificate rows
  wiring : checkLoopWiring PublicPin.pin6609.blocks = true
  owners : OwnerPlan
  decodedOwners : decodeOwnerPlan PublicPin.pin6609.blocks = some owners
  types : loopDeclarations.all (PublicPin.pin6609.localDecls rows).contains = true

def certifyWorkerLoop (rows : List String) : Option (WorkerLoopCertificate rows) := do
  let counter ← certifyWorkerCounter rows
  let branches ← certifyWorkerBranches rows
  if types : loopDeclarations.all (PublicPin.pin6609.localDecls rows).contains = true then
    some ⟨counter, branches, pinned_loop_wiring, pinnedOwnerPlan, pinned_owner_plan, types⟩
  else none

theorem WorkerLoopCertificate.owners_eq {rows} (cert : WorkerLoopCertificate rows) :
    cert.owners = pinnedOwnerPlan :=
  Option.some.inj (cert.decodedOwners.symm.trans pinned_owner_plan)

/-- Ownership state of vector locals, with None for moved and dropped
storage. Each write changes only the named local. -/
abbrev Owners := Nat → Option Key

def writeOwner (state : Owners) (reg : Nat) (value : Option Key) : Owners :=
  fun j => if j = reg then value else state j

def OwnerPlan.commit (plan : OwnerPlan) (state : Owners) : Option Owners := do
  let next ← state plan.candidate
  let moved := writeOwner (writeOwner state plan.candidate none) plan.temporary (some next)
  let _old ← moved plan.current
  let dropped := writeOwner moved plan.current none
  let next ← dropped plan.temporary
  return writeOwner (writeOwner dropped plan.temporary none) plan.current (some next)

def OwnerPlan.entry (plan : OwnerPlan) (prior next : Key) : Owners :=
  writeOwner (writeOwner (fun _ => none) plan.current (some prior)) plan.candidate (some next)

theorem pinned_owner_commit (prior next : Key) :
    (pinnedOwnerPlan.commit (pinnedOwnerPlan.entry prior next)).map (fun state =>
      (state 7, state 37, state 61)) = some (some next, none, none) := rfl

theorem certified_owner_commit {rows} (cert : WorkerLoopCertificate rows) (prior next : Key) :
    (cert.owners.commit (cert.owners.entry prior next)).bind (· cert.owners.current) = some next := by
  rw [cert.owners_eq]
  rfl

inductive RetainBranch where
  | hit | refused | inserted
  deriving DecidableEq, Repr

def RetainBranch.blocks : RetainBranch → List Nat
  | .hit => [23, 24, 33, 34, 9]
  | .refused => [23, 24, 25, 26, 27, 28, 29, 30, 47]
  | .inserted => [23, 24, 25, 26, 31, 32, 33, 34, 9]

def chooseRetain {rows T} (cert : WorkerLoopCertificate rows) (seen : Calls T)
    (table : T) (key : Key) (cap : Nat) : RetainBranch :=
  if cert.branches.edges.seen.select (seen.contains table key) = 33 then .hit
  else if cert.branches.edges.capacity.select (decide (cap ≤ seen.len table)) = 27 then .refused
  else .inserted

theorem certified_loop_select {rows T} (cert : WorkerLoopCertificate rows) (seen : Calls T)
    (table : T) (key : Key) (cap : Nat) :
    chooseRetain cert seen table key cap =
      if seen.contains table key then .hit else if cap ≤ seen.len table then .refused else .inserted := by
  simp only [chooseRetain, cert.branches.edges_eq, pinnedWorkerEdges]
  cases seen.contains table key <;>
    by_cases full : cap ≤ seen.len table <;> simp [BoolEdges.select, full]

theorem certified_retain_path {rows T} (cert : WorkerLoopCertificate rows) (seen : Calls T)
    (table : T) (key : Key) (cap : Nat) :
    Timed.follows (chooseRetain cert seen table key cap).blocks = true := by
  cases chooseRetain cert seen table key cap <;> decide +kernel

/-- Compile the owner update separately from the chosen collection
operations. On a hit the table is preserved. On an insertion the clone
is consumed by the insertion, while the candidate moves into the loop. -/
def checkedRetain {rows T} (cert : WorkerLoopCertificate rows) (seen : Calls T) (x : Invocation)
    (offset : Nat) (s : LiveRunning T) (ch : Scalar) (sample : Nat) (key : Key)
    (resume : LiveRunning T → Except Fault (Timed.Output T)) : Except Fault (Timed.Output T) :=
  let commit := fun table inserted => do
    match (cert.owners.commit (cert.owners.entry s.subset key)).bind (· cert.owners.current) with
    | some subset =>
      (resume {s with subset, seen := table, cursor := s.cursor + 1}).map
        (Timed.Output.prepend (.pass ch key inserted sample))
    | none => .error .callFailed
  match chooseRetain cert seen s.seen key x.cap with
  | .hit => commit s.seen false
  | .refused => .ok (Timed.abortLoop seen x offset s ch sample (some key))
  | .inserted => commit (seen.insert s.seen (seen.cloneKey key)).2 true

theorem certified_loop_retain {rows T} (cert : WorkerLoopCertificate rows)
    (seen : Calls T) (x : Invocation) (offset : Nat) (s : LiveRunning T)
    (ch : Scalar) (sample : Nat) (key : Key)
    (resume : LiveRunning T → Except Fault (Timed.Output T)) :
    checkedRetain cert seen x offset s ch sample key resume =
      Timed.retainKey seen x offset s ch sample key resume := by
  unfold checkedRetain Timed.retainKey
  rw [certified_loop_select cert, certified_owner_commit cert]
  cases seen.contains s.seen key <;> by_cases full : x.cap ≤ seen.len s.seen <;>
    simp [full]

/-- Execute the checked worker slice at a scalar iteration, with the NFA,
clock and table calls supplied separately. Clock reads advance before a
timeout or a successful checked increment. -/
def checkedAttempt {rows T} (cert : WorkerLoopCertificate rows) (seen : Calls T) (m : Methods)
    (x : Invocation) (offset : Nat) (s : LiveRunning T) (ch : Scalar)
    (resume : LiveRunning T → Except Fault (Timed.Output T)) : Except Fault (Timed.Output T) :=
  let sample := nanos x.samples s.reads
  let polled := { s with reads := s.reads + 1 }
  if cert.branches.edges.deadline.select (decide (asNanos x.deadlineMs ≤ sample)) = 16 then
    .ok (Timed.abortLoop seen x offset polled ch sample none)
  else
    match cert.counter.site.step (2^64) s.generated with
    | .error fault => .error fault
    | .ok (_, counter) =>
      let charged := { polled with generated := counter }
      match m.advance x.graph x.slots s.subset ch with
      | none => .error .callFailed
      | some key => checkedRetain cert seen x offset charged ch sample key resume

theorem certified_worker_attempt {rows T} (cert : WorkerLoopCertificate rows) (seen : Calls T)
    (m : Methods) (x : Invocation) (offset : Nat) (s : LiveRunning T) (ch : Scalar)
    (resume : LiveRunning T → Except Fault (Timed.Output T)) :
    checkedAttempt cert seen m x offset s ch resume = Timed.attempt seen m x offset s ch resume := by
  unfold checkedAttempt Timed.attempt
  rw [cert.branches.edges_eq]
  by_cases late : asNanos x.deadlineMs ≤ nanos x.samples s.reads
  · simp [pinnedWorkerEdges, BoolEdges.select, late]
  · simp only [pinnedWorkerEdges, BoolEdges.select, ite_false, certified_worker_counter, late]
    cases (Timed.addOne s.generated).2 <;> simp [certified_loop_retain cert]
    cases m.advance x.graph x.slots s.subset ch <;> rfl

/-- A reached table service may be replaced using only the actual
membership decision, the current length and the installed storage on the
branch that clones and inserts. -/
structure RetainAgreement {T : Type} (old replacement : Calls T) (table : T)
    (key : Key) (cap : Nat) : Prop where
  contains : old.contains table key = replacement.contains table key
  length : old.contains table key = false → old.len table = replacement.len table
  install : old.contains table key = false → old.len table < cap →
    (old.insert table (old.cloneKey key)).2 = (replacement.insert table (replacement.cloneKey key)).2

theorem certified_table_substitution {rows T} (cert : WorkerLoopCertificate rows)
    (old replacement : Calls T) (x : Invocation) (offset : Nat) (s : LiveRunning T)
    (ch : Scalar) (sample : Nat) (key : Key)
    (resume : LiveRunning T → Except Fault (Timed.Output T))
    (agree : RetainAgreement old replacement s.seen key x.cap) :
    checkedRetain cert old x offset s ch sample key resume =
      checkedRetain cert replacement x offset s ch sample key resume := by
  simp only [certified_loop_retain, Timed.retainKey]
  cases hit : old.contains s.seen key with
  | true => simp [hit, ← agree.contains]
  | false =>
    have length := agree.length hit
    simp only [hit, ← agree.contains, Bool.false_eq_true, ite_false, ← length]
    by_cases full : x.cap ≤ old.len s.seen
    · simp only [ge_iff_le, ite_eq_left full, Timed.abortLoop, ← length]
    · simp only [ge_iff_le, ite_eq_right full, agree.install hit (Nat.lt_of_not_ge full)]

end RegexRel.SourceMatch.Trust
