module

public import RegexRel.MatchRelA1Operands

@[expose] public section
namespace RegexRel.MatchRelA1Execute

open MatchRelA1Image

inductive Fault where
  | unwind | trap | unsupported | missingLocal | invalidBlock | fuel
  deriving DecidableEq, Repr

abbrev Outcome := Except Fault Bool

def terminal : Block → Option Outcome
  | .ret b => some (.ok b)
  | .unwind => some (.error .unwind)
  | .trap => some (.error .trap)
  | .unsupported => some (.error .unsupported)
  | _ => none

theorem exceptional_exits (b : Bool) :
    terminal .unwind = some (.error .unwind) ∧
    terminal .trap = some (.error .trap) ∧
    terminal .unsupported = some (.error .unsupported) ∧
    terminal .unwind ≠ some (.ok b) ∧
    terminal .trap ≠ some (.ok b) ∧
    terminal .unsupported ≠ some (.ok b) := by
  simp [terminal]

abbrev Value : Ty → Type
  | .receiver | .slice => List Interval
  | .scalar => Scalar
  | .endpoint | .index => Nat
  | .interval => Interval

structure Frame where
  receiver : List Interval
  scalar : Scalar
  slice : Option (List Interval) := none
  value : Option Nat := none
  insertion : Option Nat := none
  predecessor : Option Nat := none
  interval : Option Interval := none

def Frame.read (s : Frame) : Local t → Option (Value t)
  | .receiver => some s.receiver
  | .slice => s.slice
  | .scalar => some s.scalar
  | .value => s.value
  | .insertion => s.insertion
  | .predecessor => s.predecessor
  | .interval => s.interval

def Field.read : Field → Interval → Nat
  | .start, i => i.lo
  | .finish, i => i.hi

def Closure.test (closure : Closure) (captured : Nat) (argument : Interval) : Bool :=
  closure.compare.test (Field.read closure.field argument) captured

def requireSome (fault : Fault) : Option α → Except Fault α
  | some value => .ok value
  | none => .error fault

def Frame.require (s : Frame) (l : Local t) : Except Fault (Value t) :=
  requireSome .missingLocal (s.read l)

inductive Action where
  | advance (pc : Nat) (frame : Frame)
  | finished (result : Bool)

def executeBlock (s : Frame) : Block → Except Fault Action
  | .project r k => do
    let xs ← s.require r
    return .advance k {s with slice := some xs}
  | .cast c k => do
    let ch ← s.require c
    return .advance k {s with value := some ch.val}
  | .partition v c k => do
    let xs ← s.require v
    let captured ← s.require c.capture
    let n := (xs.takeWhile (Closure.test c captured)).length
    return .advance k {s with insertion := some n}
  | .guard i op z y n => do
    let index ← s.require i
    return .advance (if op.test index z then y else n) s
  | .subtract i offset k failed => do
    let index ← s.require i
    if offset ≤ index then
      return .advance k {s with predecessor := some (index - offset)}
    else
      return .advance failed s
  | .index sl i k failed => do
    let xs ← s.require sl
    let index ← s.require i
    match xs[index]? with
    | some interval => return .advance k {s with interval := some interval}
    | none => return .advance failed s
  | .endpoint i v field op => do
    let interval ← s.require i
    let endpoint ← s.require v
    return .finished (op.test (Field.read field interval) endpoint)
  | .ret b => .ok (.finished b)
  | .unwind => .error .unwind
  | .trap => .error .trap
  | .unsupported => .error .unsupported

def execute (p : Image) : Nat → Nat → Frame → Outcome
  | 0, _, _ => .error .fuel
  | remaining + 1, pc, frame => do
    let block ← requireSome .invalidBlock p.blocks[pc]?
    match ← executeBlock frame block with
    | .finished b => return b
    | .advance next updated => execute p remaining next updated

def run (fuel : Nat) (r : RawImage) (xs : List Interval) (ch : Scalar) : Outcome := do
  let p ← requireSome .unsupported (decode r)
  execute p fuel p.entry {receiver := xs, scalar := ch}

theorem closure_reads_cast {rc : RawClosure} {c : Closure} (ok : decodeClosure rc = some c)
    (f : Frame) (k : Nat) :
    ∃ after, executeBlock f (.cast .scalar k) = .ok (.advance k after) ∧
      after.read c.capture = some f.scalar.val :=
  by
    by_cases valid : rc.interval = Local.code .interval ∧ rc.capture = Local.code .value
    · have eq : c = ⟨.interval, .value, rc.field, rc.compare⟩ := by
        simpa [decodeClosure, valid] using ok.symm
      subst c
      exact ⟨{f with value := some f.scalar.val}, rfl, rfl⟩
    · simp [decodeClosure, valid] at ok

theorem zero_guard_dispatch (c : Closure) {f : Frame} {k y n : Nat}
    (ready : f.insertion = some k) :
    ∃ b, decodeBlock c (.guard (Local.code .insertion) .gt 0 y n) = some b ∧
      executeBlock f b = .ok (.advance (if 0 < k then y else n) f) := by
  refine ⟨_, MatchRelA1Operands.decode_guard c .gt 0 y n, ?_⟩
  simp [executeBlock, Frame.require, Frame.read, ready, requireSome, Comparison.test,
    Except.bind, Bind.bind, Pure.pure, Except.pure]

theorem read_checked_predecessor (c : Closure) (f : Frame) (xs : List Interval)
    {i offset : Nat} (haveSlice : f.slice = some xs) (inserted : f.insertion = some i)
    (safe : offset ≤ i) {edge : Interval} (found : xs[i-offset]? = some edge)
    (subNext subBad readNext readBad : Nat) :
    ∃ after loaded,
      executeBlock f (.subtract .insertion offset subNext subBad) =
        .ok (.advance subNext after) ∧
      decodeBlock c (.index (Local.code .slice) (Local.code .predecessor) readNext readBad) =
        some (.index .slice .predecessor readNext readBad) ∧
      executeBlock after (.index .slice .predecessor readNext readBad) =
        .ok (.advance readNext loaded) ∧
      loaded.read .interval = some edge := by
  refine ⟨{f with predecessor := some (i-offset)},
    {f with predecessor := some (i-offset), interval := some edge}, ?_, rfl, ?_, rfl⟩
  · simp [executeBlock, Frame.require, Frame.read, inserted, safe, requireSome,
      Except.bind, Bind.bind, Pure.pure, Except.pure]
  · simp [executeBlock, Frame.require, Frame.read, haveSlice, found, requireSome,
      Except.bind, Bind.bind, Pure.pure, Except.pure]

theorem rejects_unchecked_read (c : Closure) (k bad : Nat) :
    decodeBlock c (.index (Local.code .slice) (Local.code .insertion) k bad) = none := rfl

end RegexRel.MatchRelA1Execute
