module

public import RegexRel.RustCharsetPrimitives
public import RegexRel.MatchRelC2BuilderRefine

@[expose] public section

namespace RegexRel.MatchRelA3Charset

inductive WordSource where
  | first | second
  | fixedEndpoint (value : UInt32)
  deriving DecidableEq, Repr

def WordSource.read (port : WordSource) (first second : UInt32) : UInt32 :=
  match port with
  | .first => first
  | .second => second
  | .fixedEndpoint value => value

structure IntervalProgram where
  lower : WordSource
  upper : WordSource
  deriving DecidableEq, Repr

inductive Fault where
  | allocation | misaligned | nullAddress | reversed
  deriving DecidableEq, Repr

/-- The captured debug assertion branches before the aggregate write. -/
def IntervalProgram.run (p : IntervalProgram) (first second : UInt32) : Except Fault Interval :=
  if first ≤ second then
    .ok ⟨(p.lower.read first second).toNat, (p.upper.read first second).toNat⟩
  else .error .reversed

theorem interval_assert_fails (p : IntervalProgram) (first second : UInt32)
    (bad : second < first) : p.run first second = .error .reversed := by
  simp [IntervalProgram.run, UInt32.not_le.mpr bad]

structure BoxLayout where
  alignment : UInt64
  size : UInt64
  deriving DecidableEq, Repr

/-- On the recorded profile the address word is usize. The contiguous
one-element storage is represented by its initialized interval vector. -/
def BoxLayout.validate (layout : BoxLayout) (address : UInt64) : Except Fault Unit :=
  if address &&& (layout.alignment - 1) ≠ 0 then .error .misaligned
  else if address = 0 ∧ layout.size ≠ 0 then .error .nullAddress
  else .ok ()

def scalarWord (letter : Scalar) : UInt32 := UInt32.ofNat letter.val

theorem scalar_word_exact (letter : Scalar) : (scalarWord letter).toNat = letter.val := by
  apply UInt32.toNat_ofNat_of_lt'
  have fit := RustCharsetPrimitives.u32_fits letter
  unfold RustCharsetPrimitives.u32Max at fit
  change letter.val < 4294967296
  omega

structure VectorProgram where
  start : WordSource
  finish : WordSource
  normalizes : Bool
  deriving DecidableEq, Repr

/-- The allocation result belongs to the environment. Successful allocation
supplies a fresh writable region; the captured alignment and null tests
run before initializing its single element. -/
def VectorProgram.run (p : VectorProgram) (ctor : IntervalProgram) (layout : BoxLayout)
    (normalize : List Interval → List Interval) (allocation : Option UInt64)
    (first second : Scalar) : Except Fault (List Interval) := do
  let address ← match allocation with
    | none => .error .allocation
    | some address => .ok address
  let a := scalarWord first
  let b := scalarWord second
  let interval ← ctor.run (p.start.read a b) (p.finish.read a b)
  let _ ← layout.validate address
  let storage := [interval]
  return if p.normalizes then normalize storage else storage

theorem box_address_safe (layout : BoxLayout) (address : UInt64)
    (aligned : address &&& (layout.alignment - 1) = 0) (present : address ≠ 0) :
    layout.validate address = .ok () := by
  simp [BoxLayout.validate, aligned, present]

structure VectorCalls where
  empty : Bool
  cloneFromIntervals : Bool
  isEmptyFromIntervals : Bool
  deriving DecidableEq, Repr

def VectorCalls.emptySet (p : VectorCalls) : Option (List Interval) :=
  if p.empty then some [] else none

def VectorCalls.cloneSet (p : VectorCalls) (intervals : List Interval) : Option (List Interval) :=
  if p.cloneFromIntervals then some intervals else none

def VectorCalls.emptyTest (p : VectorCalls) (intervals : List Interval) : Option Bool :=
  if p.isEmptyFromIntervals then some intervals.isEmpty else none

end RegexRel.MatchRelA3Charset
