module

public import RegexRel.SourceMatch.Trust.CharsetGraph12
public import RegexRel.MatchRelA3CharsetSetOpsRefine

/-! Normal-return intersection. The two index guards at bb3 and bb5 supply
the current pair. The fixed max/min calls at bb8 and bb9 bind the overlap
endpoints. The decoded comparisons select bb11 for emission and bb14 for
incrementing the left index, respectively. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.CharsetIntersect12

open PublicPin (Body pin30293)
open CharsetGraph12 (Test scaffold readTest bodyFor certify)
open RepeatGuard10 (Comparison)
open MatchRelA3Charset (IntersectProgram SetFault pinnedIntersect BoundField)

structure Graph where
  leftBound : Test
  rightBound : Test
  emit : Test
  advance : Test
  deriving DecidableEq, Repr

def canonical : Graph :=
  ⟨⟨.lt, false, 18, 4⟩, ⟨.lt, false, 18, 6⟩, ⟨.le, false, 13, 11⟩,
    ⟨.lt, false, 16, 14⟩⟩

def readGraph (body : Body) : Option Graph := do
  guard (scaffold pin30293 body [3, 5, 10, 13])
  return ⟨← readTest pin30293 body 3 6 "move _7" "move _8",
    ← readTest pin30293 body 5 10 "move _11" "move _12",
    ← readTest pin30293 body 10 28 "copy _22" "copy _25",
    ← readTest pin30293 body 13 32 "move _33" "move _34"⟩

def decodeBodies (bodies : List Body) : Option {p : Graph // p = canonical} :=
  certify canonical ((bodyFor pin30293 bodies).bind readGraph)

theorem bound_body {mir : String} {bodies : List Body} {p : {p : Graph // p = canonical}}
    (image : PublicPin.Image mir.toUTF8 bodies) (accepted : decodeBodies bodies = some p) :
    ∃ body, PublicPin.Bound body (Artifact.rows mir) ∧ readGraph body = some p.val := by
  have graph := CharsetGraph12.certify_read (show
    certify canonical ((bodyFor pin30293 bodies).bind readGraph) = some p from accepted)
  obtain ⟨body, selected, decoded⟩ := Option.bind_eq_some_iff.mp graph
  exact ⟨body, image.read (CharsetGraph12.bodyFor_mem selected), decoded⟩

def Graph.enterLoop (p : Graph) (left right : Nat) : Bool :=
  p.leftBound.target 0 left == 4 && p.rightBound.target 0 right == 6

def Graph.push (p : Graph) (a b : Interval) (later : List Interval) : List Interval :=
  let start := max a.lo b.lo
  let ending := min a.hi b.hi
  if p.emit.target start ending == 11 then ⟨start, ending⟩ :: later else later

def Graph.walk (p : Graph) (left right : List Interval) : Option (List Interval) :=
  if p.enterLoop left.length right.length then
    match left, right with
    | a :: as, b :: bs =>
      let later := if p.advance.target a.hi b.hi == 14
        then p.walk as (b :: bs) else p.walk (a :: as) bs
      later.map (p.push a b)
    | _, _ => none
  else some []
termination_by left.length + right.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

def Graph.run (p : Graph) (left right : List Interval) : Option (Except SetFault (List Interval)) :=
  if left.length < 2^64 ∧ right.length < 2^64 then (p.walk left right).map Except.ok
  else some (.error .indexWidth)

theorem guarded_loop (left right : List Interval) :
    canonical.enterLoop left.length right.length = (!left.isEmpty && !right.isEmpty) := by
  cases left <;> cases right <;>
    simp [Graph.enterLoop, canonical, Test.target, Comparison.eval]

theorem emit_exact (a b : Interval) (later : List Interval) :
    canonical.push a b later = pinnedIntersect.emit a b later := by
  by_cases h : max a.lo b.lo ≤ min a.hi b.hi <;>
    simp only [Graph.push, canonical, Test.target, Comparison.eval, IntersectProgram.emit,
      IntersectProgram.span, pinnedIntersect, BoundField.read,
      Bool.false_eq_true, ite_false, ite_true, decide_eq_true_eq, h] <;> rfl

theorem advance_exact (a b : Interval) :
    (canonical.advance.target a.hi b.hi == 14) = pinnedIntersect.advanceLeft a b := by
  by_cases h : a.hi < b.hi <;>
    simp [canonical, Test.target, Comparison.eval, IntersectProgram.advanceLeft,
      pinnedIntersect, BoundField.read, h]

theorem walk_exact (left right : List Interval) :
    canonical.walk left right = some (pinnedIntersect.walk left right) := by
  cases left with
  | nil => simp [Graph.walk, IntersectProgram.walk, Graph.enterLoop, canonical, Test.target, Comparison.eval]
  | cons a as =>
    cases right with
    | nil => simp [Graph.walk, IntersectProgram.walk, Graph.enterLoop, canonical, Test.target, Comparison.eval]
    | cons b bs =>
      rw [Graph.walk, IntersectProgram.walk, guarded_loop, advance_exact]
      simp only [List.isEmpty_cons, Bool.not_false, Bool.and_self, ite_true]
      split
      · rw [walk_exact as (b :: bs), Option.map_some, emit_exact]
      · rw [walk_exact (a :: as) bs, Option.map_some, emit_exact]
termination_by left.length + right.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

theorem run_exact (left right : List Interval) :
    canonical.run left right = some (pinnedIntersect.execute left right) := by
  by_cases fit : left.length < 2^64 ∧ right.length < 2^64
  · simp only [Graph.run, IntersectProgram.execute, ite_eq_left fit, walk_exact, Option.map_some]
  · simp only [Graph.run, IntersectProgram.execute, ite_eq_right fit]

theorem decoded_run {bodies : List Body} {p : {p : Graph // p = canonical}}
    (_ : decodeBodies bodies = some p) (left right : List Interval)
    (leftFits : left.length < 2^64) (rightFits : right.length < 2^64) :
    p.val.run left right = some (.ok (RustCharsetIntersection.intersect left right)) := by
  rw [p.property, run_exact, MatchRelA3Charset.pinned_intersect_exact left right leftFits rightFits]

end RegexRel.SourceMatch.Trust.CharsetIntersect12
