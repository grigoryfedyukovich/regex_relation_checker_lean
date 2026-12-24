module

public import Std

/-! Operands and finite operation contracts for size-check MIR admission. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.SizeRun10

inductive Compare where
  | gt | ge | lt | le | eq | ne
  deriving DecidableEq, Repr

def Compare.eval (op : Compare) (left right : Nat) : Bool :=
  match op with
  | .gt => decide (right < left)
  | .ge => decide (right ≤ left)
  | .lt => decide (left < right)
  | .le => decide (left ≤ right)
  | .eq => decide (left = right)
  | .ne => decide (left ≠ right)

def Compare.observes (op expected : Compare) : Bool :=
  (op.eval 0 0 == expected.eval 0 0) &&
    (op.eval 1 0 == expected.eval 1 0) && (op.eval 0 1 == expected.eval 0 1)

theorem Compare.observes_iff (op expected : Compare) :
    op.observes expected = true ↔ op = expected := by
  cases op <;> cases expected <;> decide

inductive Binary where
  | add | mul | max | sub
  deriving DecidableEq, Repr

def Binary.eval (op : Binary) (left right : Nat) : Nat :=
  match op with
  | .add => left + right
  | .mul => left * right
  | .max => Nat.max left right
  | .sub => left - right

def Binary.observes (op expected : Binary) : Bool :=
  op.eval 2 4 == expected.eval 2 4

theorem Binary.observes_iff (op expected : Binary) :
    op.observes expected = true ↔ op = expected := by
  cases op <;> cases expected <;> decide

structure Flow where
  depth : Compare
  leaf : Nat
  concatSeed : Nat
  altSeed : Nat
  openCopies : Binary
  openMinimum : Nat
  openJoints : Nat
  closedCopies : Binary
  closedJoints : Binary
  skip : Compare
  skipAt : Nat
  skippedBody : Nat
  repeatDepth : Binary
  repeatOffset : Nat
  repeatMul : Binary
  repeatJoints : Binary
  repeatEnd : Binary
  terminal : Nat
  countCap : Compare
  sumDepth : Binary
  sumOffset : Nat
  sumAdd : Binary
  sumCap : Compare
  deriving DecidableEq, Repr

def canonical : Flow where
  depth := .gt
  leaf := 2
  concatSeed := 0
  altSeed := 2
  openCopies := .max
  openMinimum := 1
  openJoints := 1
  closedCopies := .max
  closedJoints := .sub
  skip := .eq
  skipAt := 0
  skippedBody := 0
  repeatDepth := .add
  repeatOffset := 1
  repeatMul := .mul
  repeatJoints := .add
  repeatEnd := .add
  terminal := 2
  countCap := .gt
  sumDepth := .add
  sumOffset := 1
  sumAdd := .add
  sumCap := .gt

/-- The finite observations distinguish all decoded operators. Constants are
checked as operands of the translated instructions. -/
def Flow.admits (f : Flow) : Bool :=
  f.depth.observes .gt && (f.leaf == 2) && (f.concatSeed == 0) && (f.altSeed == 2) &&
    f.openCopies.observes .max && (f.openMinimum == 1) && (f.openJoints == 1) &&
    f.closedCopies.observes .max && f.closedJoints.observes .sub && f.skip.observes .eq &&
    (f.skipAt == 0) && (f.skippedBody == 0) && f.repeatDepth.observes .add &&
    (f.repeatOffset == 1) && f.repeatMul.observes .mul && f.repeatJoints.observes .add &&
    f.repeatEnd.observes .add && (f.terminal == 2) && f.countCap.observes .gt &&
    f.sumDepth.observes .add && (f.sumOffset == 1) && f.sumAdd.observes .add && f.sumCap.observes .gt

theorem Flow.admits_canonical (f : Flow) (h : f.admits = true) : f = canonical := by
  cases f
  simpa only [Flow.admits, Bool.and_eq_true, Compare.observes_iff, Binary.observes_iff,
    beq_iff_eq, canonical, Flow.mk.injEq, and_assoc] using h

end RegexRel.SourceMatch.Trust.SizeRun10
