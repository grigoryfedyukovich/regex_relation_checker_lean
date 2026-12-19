module

public import RegexRel.MatchRelA3CharsetShorthandRefine

@[expose] public section

namespace RegexRel.MatchRelA3Charset

open RustCharsetPrimitives (u32Max)

structure IntersectProgram where
  lowerL : BoundField
  lowerR : BoundField
  upperL : BoundField
  upperR : BoundField
  emitInclusive : Bool
  endL : BoundField
  endR : BoundField
  advanceInclusive : Bool
  deriving DecidableEq, Repr

def IntersectProgram.span (p : IntersectProgram) (a b : Interval) : Interval :=
  ⟨max (p.lowerL.read a) (p.lowerR.read b), min (p.upperL.read a) (p.upperR.read b)⟩

def IntersectProgram.emit (p : IntersectProgram) (a b : Interval) (later : List Interval) :
    List Interval :=
  let interval := p.span a b
  let keep := if p.emitInclusive then decide (interval.lo ≤ interval.hi)
    else decide (interval.lo < interval.hi)
  if keep then interval :: later else later

def IntersectProgram.advanceLeft (p : IntersectProgram) (a b : Interval) : Bool :=
  if p.advanceInclusive then decide (p.endL.read a ≤ p.endR.read b)
  else decide (p.endL.read a < p.endR.read b)

/-- Each successful current-pair read consumes one of the two remaining
suffixes. The emitted interval precedes what the next pair emits. -/
def IntersectProgram.walk (p : IntersectProgram) (left right : List Interval) : List Interval :=
  match left, right with
  | [], _ | _, [] => []
  | a :: as, b :: bs =>
    if p.advanceLeft a b then p.emit a b (p.walk as (b :: bs))
    else p.emit a b (p.walk (a :: as) bs)
termination_by left.length + right.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

inductive SetFault where
  | indexWidth
  | subtraction
  | intervalOrder
  deriving DecidableEq, Repr

def IntersectProgram.execute (p : IntersectProgram) (left right : List Interval) :
    Except SetFault (List Interval) :=
  if left.length < 2^64 ∧ right.length < 2^64 then .ok (p.walk left right)
  else .error .indexWidth

theorem intersection_index_fit {length index : Nat} (position : index < length)
    (lengthFits : length < 2^64) : index + 1 < 2^64 := by
  omega

structure SubtractProgram where
  initial : BoundField
  removedUpper : BoundField
  removedLower : BoundField
  sourceEnd : BoundField
  cutSubtrahend : Nat
  saturatingAddend : Nat
  deriving DecidableEq, Repr

def SubtractProgram.tail (cursor ending : Nat) : List Interval :=
  if cursor ≤ ending then [⟨cursor, ending⟩] else []

def SubtractProgram.cut (p : SubtractProgram) (cursor removedStart : Nat) :
    Except SetFault (List Interval) :=
  if cursor < removedStart then
    if p.cutSubtrahend ≤ removedStart then
      let ending := removedStart - p.cutSubtrahend
      if cursor ≤ ending then .ok [⟨cursor, ending⟩] else .error .intervalOrder
    else .error .subtraction
  else .ok []

def SubtractProgram.scan (p : SubtractProgram) (ceiling ending : Nat) :
    Nat → List Interval → Except SetFault (List Interval)
  | cursor, [] => .ok (SubtractProgram.tail cursor ending)
  | cursor, removed :: rest =>
    let low := p.removedLower.read removed
    let high := p.removedUpper.read removed
    if high < cursor ∨ ending < low then p.scan ceiling ending cursor rest
    else do
      let emitted ← p.cut cursor low
      let next := max cursor (min ceiling (high + p.saturatingAddend))
      let later ← if ending < next then .ok (SubtractProgram.tail next ending)
        else p.scan ceiling ending next rest
      return emitted ++ later

def SubtractProgram.execute (p : SubtractProgram) (source remove : List Interval) :
    Except SetFault (List Interval) := do
  let parts ← source.mapM (fun i => p.scan u32Max (p.sourceEnd.read i) (p.initial.read i) remove)
  return parts.flatten

def clippedCaptured (p : IntersectProgram) (mode : Alphabet) (ranges : List Interval) :=
  p.execute ranges (pinnedNormalize.run (pinnedAlphabet.intervals mode))

def complementCaptured (p : SubtractProgram) (mode : Alphabet) (ranges : List Interval) :=
  p.execute (pinnedNormalize.run (pinnedAlphabet.intervals mode)) ranges

inductive ClassFault where
  | merge (error : MergeFault)
  | finish (error : SetFault)
  deriving DecidableEq, Repr

def prepareCapturedClass (union : UnionProgram) (subtract : SubtractProgram) (intersect : IntersectProgram)
    (mode : Alphabet) (negated : Bool) (items : List (List Interval)) :
    Except ClassFault (List Interval) := do
  let accum ← (ClassProgram.accumulate union [] items).mapError .merge
  let action := if negated then pinnedClass.negative else pinnedClass.positive
  match action with
  | .clip => (clippedCaptured intersect mode accum).mapError .finish
  | .complement => (complementCaptured subtract mode accum).mapError .finish

end RegexRel.MatchRelA3Charset
