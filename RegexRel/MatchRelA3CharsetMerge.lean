module

public import RegexRel.MatchRelA3CharsetConstructRefine
public import RegexRel.RustParserClass

@[expose] public section

namespace RegexRel.MatchRelA3Charset

open RustCharsetPrimitives (u32Max)

inductive BoundField where
  | lower | upper
  deriving DecidableEq, Repr

def BoundField.read (field : BoundField) (interval : Interval) : Nat :=
  match field with
  | .lower => interval.lo
  | .upper => interval.hi

structure KeyProgram where
  first : BoundField
  second : BoundField
  deriving DecidableEq, Repr

def KeyProgram.compare (key : KeyProgram) (inclusive : Bool) (left right : Interval) : Bool :=
  let a := key.first.read left
  let b := key.first.read right
  if inclusive then decide (a < b ∨ a = b ∧ key.second.read left ≤ key.second.read right)
  else decide (a < b ∨ a = b ∧ key.second.read left < key.second.read right)

structure PushProgram where
  coming : BoundField
  ending : BoundField
  addition : Nat
  inclusive : Bool
  oldMax : BoundField
  newMax : BoundField
  deriving DecidableEq, Repr

/-- Live Rust last_mut corresponds to the head of the reversed accumulator.
On the append branch the incoming value becomes the new head. -/
def PushProgram.push (code : PushProgram) (ceiling : Nat) (prior : List Interval)
    (coming : Interval) : List Interval :=
  match prior with
  | [] => [coming]
  | last :: earlier =>
    let next := code.coming.read coming
    let threshold := min ceiling (code.ending.read last + code.addition)
    let fits := if code.inclusive then decide (next ≤ threshold) else decide (next < threshold)
    if fits then
      ⟨last.lo, max (code.oldMax.read last) (code.newMax.read coming)⟩ :: earlier
    else coming :: last :: earlier

theorem push_size_bound (code : PushProgram) (ceiling : Nat) (prior : List Interval)
    (coming : Interval) : (code.push ceiling prior coming).length ≤ prior.length + 1 := by
  cases prior with
  | nil => rfl
  | cons last earlier =>
    cases tested : code.inclusive <;>
      simp only [PushProgram.push, tested, Bool.false_eq_true, ite_false, ite_true, decide_eq_true_eq] <;>
      split <;> simp

structure NormalizeProgram where
  key : KeyProgram
  merge : PushProgram
  deriving DecidableEq, Repr

/-- The standard-library sorting operation uses the decoded key comparison.
The loop consumes the sorted vector and applies the decoded update. -/
def NormalizeProgram.run (p : NormalizeProgram) (items : List Interval) : List Interval :=
  ((items.mergeSort (p.key.compare true)).foldl (p.merge.push u32Max) []).reverse

structure UnionProgram where
  leftKey : KeyProgram
  rightKey : KeyProgram
  inclusive : Bool
  merge : PushProgram
  deriving DecidableEq, Repr

def UnionProgram.takeLeft (p : UnionProgram) (left right : Interval) : Bool :=
  let a := p.leftKey.first.read left
  let b := p.rightKey.first.read right
  if p.inclusive then decide (a < b ∨ a = b ∧ p.leftKey.second.read left ≤ p.rightKey.second.read right)
  else decide (a < b ∨ a = b ∧ p.leftKey.second.read left < p.rightKey.second.read right)

/-- The source indices advance on exactly the selected side. Representing
unread suffixes directly supplies the in-bounds read at every such branch. -/
def UnionProgram.select (p : UnionProgram) (left right : List Interval) : List Interval :=
  match left, right with
  | [], _ => right
  | _, [] => left
  | a :: as, b :: bs =>
    if p.takeLeft a b then a :: p.select as (b :: bs) else b :: p.select (a :: as) bs
termination_by left.length + right.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

inductive MergeFault where
  | overflow
  deriving DecidableEq, Repr

def UnionProgram.run (p : UnionProgram) (left right : List Interval) :
    Except MergeFault (List Interval) :=
  if left.length + right.length < 2^64 then
    .ok (((p.select left right).foldl (p.merge.push u32Max) []).reverse)
  else .error .overflow

theorem union_capacity_overflow (p : UnionProgram) (left right : List Interval)
    (overflow : 2^64 ≤ left.length + right.length) :
    p.run left right = .error .overflow := by
  rw [UnionProgram.run, ite_eq_right (Nat.not_lt_of_ge overflow)]

structure AlphabetProgram where
  ascii : List Interval
  unicode : List Interval
  deriving DecidableEq, Repr

def AlphabetProgram.intervals (p : AlphabetProgram) : Alphabet → List Interval
  | .ascii => p.ascii
  | .unicode => p.unicode

inductive ClassAction where
  | clip | complement
  deriving DecidableEq, Repr

/-- The captured parser delegates range and singleton items to the same
union loop before selecting the final default or negated publication. -/
structure ClassProgram where
  positive : ClassAction
  negative : ClassAction
  deriving DecidableEq, Repr

def ClassAction.publish (action : ClassAction)
    (subtract intersect : List Interval → List Interval → List Interval)
    (domain accum : List Interval) : List Interval :=
  match action with
  | .clip => intersect accum domain
  | .complement => subtract domain accum

def ClassProgram.accumulate (union : UnionProgram) :
    List Interval → List (List Interval) → Except MergeFault (List Interval)
  | seen, [] => .ok seen
  | seen, next :: tail => do
    let joined ← union.run seen next
    accumulate union joined tail

def ClassProgram.run (p : ClassProgram) (alphabet : AlphabetProgram) (union : UnionProgram)
    (normalize : NormalizeProgram)
    (subtract intersect : List Interval → List Interval → List Interval)
    (mode : Alphabet) (negated : Bool) (items : List (List Interval)) :
    Except MergeFault (List Interval) := do
  let accum ← accumulate union [] items
  let domain := normalize.run (alphabet.intervals mode)
  let action := if negated then p.negative else p.positive
  return action.publish subtract intersect domain accum

structure DotProgram where
  removeWhen : Bool
  newline : Scalar

def DotProgram.run (p : DotProgram) (alphabet : AlphabetProgram) (normalize : NormalizeProgram)
    (subtract : List Interval → List Interval → List Interval) (singleton : Scalar → List Interval)
    (mode : Alphabet) (matchesNewline : Bool) : List Interval :=
  let domain := normalize.run (alphabet.intervals mode)
  if matchesNewline = p.removeWhen then subtract domain (singleton p.newline) else domain

end RegexRel.MatchRelA3Charset
