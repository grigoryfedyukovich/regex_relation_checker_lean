module

public import RegexRel.MatchRelA1Execute

@[expose] public section
namespace RegexRel.MatchRelA1MirDecode

open MatchRelA1Image MatchRelA1Execute

/-- Parameters of the fully checked lookup CFG shape. Extraction keeps the
    comparison, field, literal, branch polarity and constant-return operands. -/
structure Lookup where
  predicateField : Field
  predicateCompare : Comparison
  threshold : Nat
  guardCompare : Comparison
  onTrueSubtracts : Bool
  offset : Nat
  endpointField : Field
  endpointCompare : Comparison
  shortResult : Bool
  deriving DecidableEq, Repr

def Lookup.yes (p : Lookup) : Nat := if p.onTrueSubtracts then 4 else 7

def Lookup.no (p : Lookup) : Nat := if p.onTrueSubtracts then 7 else 4

/-- Fuse the join with each return and split checked subtraction from indexing.
    The overflow assertion and index failure occupy separate terminal blocks. -/
def Lookup.lower (p : Lookup) : RawImage :=
  ⟨0, [
    .project 0 1,
    .cast 2 2,
    .partition 1 0 3,
    .guard 4 p.guardCompare p.threshold p.yes p.no,
    .subtract 4 p.offset 5 8,
    .index 1 5 6 9,
    .endpoint 6 3 p.endpointField p.endpointCompare,
    .ret p.shortResult,
    .trap,
    .trap
  ], [⟨6, 3, p.predicateField, p.predicateCompare⟩]⟩

def Lookup.typedClosure (p : Lookup) : Closure :=
  ⟨.interval, .value, p.predicateField, p.predicateCompare⟩

def Lookup.typed (p : Lookup) : Image :=
  ⟨0, [
    .project .receiver 1,
    .cast .scalar 2,
    .partition .slice p.typedClosure 3,
    .guard .insertion p.guardCompare p.threshold p.yes p.no,
    .subtract .insertion p.offset 5 8,
    .index .slice .predecessor 6 9,
    .endpoint .interval .value p.endpointField p.endpointCompare,
    .ret p.shortResult,
    .trap,
    .trap
  ]⟩

theorem lower_decodes (p : Lookup) : decode p.lower = some p.typed := by
  cases h : p.onTrueSubtracts <;>
    simp [Lookup.lower, Lookup.typed, Lookup.typedClosure, Lookup.yes, Lookup.no, h,
      decode, decodeClosure, decodeBlock, Local.code, closed, nextBlocks]

/-- The assumed partition-point contract returns the length of the initial true
    prefix. Its Rust use requires a partitioned slice for the predicate. -/
def Lookup.cut (p : Lookup) (xs : List Interval) (ch : Scalar) : Nat :=
  (xs.takeWhile fun i => p.predicateCompare.test (Field.read p.predicateField i) ch.val).length

def Lookup.subtracts (p : Lookup) (insertion : Nat) : Bool :=
  if p.guardCompare.test insertion p.threshold then p.onTrueSubtracts else !p.onTrueSubtracts

/-- A direct semantics for the admitted MIR shape with Vec and slice contracts.
    The selected subtraction path may reach either abort condition. -/
def Lookup.eval (p : Lookup) (xs : List Interval) (ch : Scalar) : Outcome :=
  let insertion := p.cut xs ch
  if p.subtracts insertion then
    if p.offset ≤ insertion then
      match xs[insertion - p.offset]? with
      | some interval => .ok (p.endpointCompare.test (Field.read p.endpointField interval) ch.val)
      | none => .error .trap
    else .error .trap
  else .ok p.shortResult

/-- The checker and instruction interpreter implement the shape semantics even
    for changed operands and guard destinations. -/
theorem lower_executes (p : Lookup) (xs : List Interval) (ch : Scalar) :
    run 7 p.lower xs ch = p.eval xs ch := by
  rw [run, lower_decodes]
  change execute p.typed 3
    (if p.guardCompare.test (p.cut xs ch) p.threshold then p.yes else p.no)
    {receiver := xs, scalar := ch, slice := some xs, value := some ch.val,
      insertion := some (p.cut xs ch)} = p.eval xs ch
  have target :
      (if p.guardCompare.test (p.cut xs ch) p.threshold then p.yes else p.no) =
        if p.subtracts (p.cut xs ch) then 4 else 7 := by
    cases polarity : p.onTrueSubtracts <;>
      cases guard : p.guardCompare.test (p.cut xs ch) p.threshold <;>
      simp [Lookup.yes, Lookup.no, Lookup.subtracts, polarity, guard]
  rw [target]
  unfold Lookup.eval
  cases route : p.subtracts (p.cut xs ch)
  · simp only [Bool.false_eq_true, ↓reduceIte, route]
    rfl
  · simp only [↓reduceIte, route]
    by_cases safe : p.offset ≤ p.cut xs ch
    · cases item : xs[p.cut xs ch - p.offset]? <;>
        simp [Lookup.typed, execute, executeBlock, Frame.require, Frame.read, requireSome,
          Except.bind, Bind.bind, Pure.pure, Except.pure, safe, item]
    · simp [Lookup.typed, execute, executeBlock, Frame.require, Frame.read, requireSome,
        Except.bind, Bind.bind, Pure.pure, Except.pure, safe]


end RegexRel.MatchRelA1MirDecode
