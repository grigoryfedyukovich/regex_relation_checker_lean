module

public import RegexRel.SourceMatch.Trust.CharsetGraph12
public import RegexRel.MatchRelA3CharsetMergeRefine

/-! Normal-return union. At bb5 _10 and _11 are the two vector indices.
The list suffixes represent the rows remaining at those indices. In that
representation the bounds tests compare zero with the suffix lengths, and
bb10's equality compares the remaining right length with zero. The key
loads at bb16 through bb19 use the starts, then the ends. Reversing the
output accumulator puts Rust's last_mut at its head. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.CharsetUnion12

open PublicPin (Body pin30035 pin30736)
open CharsetGraph12 (Test scaffold readTest bodyFor certify)
open RepeatGuard10 (Comparison enclosed readSwitch Switch)
open MatchRelA3Charset (UnionProgram MergeFault PushProgram BoundField pinnedUnion)
open RustCharsetPrimitives (u32Max)

structure MergeGraph where
  adjacent : Test
  saturatingAddend : Nat
  deriving DecidableEq, Repr

def mergeCanonical : MergeGraph := ⟨⟨.le, false, 7, 5⟩, 1⟩

def readMerge (body : Body) : Option MergeGraph := do
  guard (scaffold pin30736 body [3, 4])
  let load ← body.blocks[3]?
  let expected ← pin30736.blocks[3]?
  guard (load.statements == expected.statements)
  let add ← (← enclosed load.terminator "_9 = core::num::<impl u32>::saturating_add(move _10, const "
    "_u32) -> [return: bb4, unwind unreachable];").toNat?
  return ⟨← readTest pin30736 body 4 7 "move _8" "move _9", add⟩

structure Graph where
  leftBound : Test
  rightBound : Test
  rightEnd : Test
  leftCheck : Test
  keyInclusive : Bool
  choice : Switch
  merge : MergeGraph
  deriving DecidableEq, Repr

def canonical : Graph :=
  ⟨⟨.lt, false, 7, 9⟩, ⟨.lt, false, 28, 9⟩, ⟨.eq, false, 12, 11⟩,
    ⟨.lt, false, 15, 14⟩, true, ⟨[(0, 24)], 21⟩, mergeCanonical⟩

def readGraph (body push : Body) : Option Graph := do
  guard (scaffold pin30035 body [6, 8, 10, 13, 19, 20])
  let key ← body.blocks[19]?
  let expected ← pin30035.blocks[19]?
  guard (key.statements == expected.statements)
  let ord ← enclosed key.terminator "_20 = <(u32, u32) as PartialOrd>::"
    "(move _29, move _39) -> [return: bb20, unwind unreachable];"
  let inclusive ← if ord == "le" then some true else if ord == "lt" then some false else none
  let branch ← body.blocks[20]?
  guard (branch.statements == ["_50 = copy _20;"])
  return ⟨← readTest pin30035 body 6 12 "move _13" "move _14",
    ← readTest pin30035 body 8 16 "move _17" "move _18",
    ← readTest pin30035 body 10 21 "move _22" "move _23",
    ← readTest pin30035 body 13 25 "move _26" "move _27",
    inclusive, ← readSwitch branch.terminator 50, ← readMerge push⟩

def decodeBodies (bodies : List Body) : Option {p : Graph // p = canonical} := do
  let body ← bodyFor pin30035 bodies
  let push ← bodyFor pin30736 bodies
  certify canonical (readGraph body push)

theorem bound_bodies {mir : String} {bodies : List Body} {p : {p : Graph // p = canonical}}
    (image : PublicPin.Image mir.toUTF8 bodies) (accepted : decodeBodies bodies = some p) :
    ∃ body push, PublicPin.Bound body (Artifact.rows mir) ∧
      PublicPin.Bound push (Artifact.rows mir) ∧ readGraph body push = some p.val := by
  simp only [decodeBodies, Bind.bind, Option.bind_eq_some_iff] at accepted
  obtain ⟨body, selected, push, selectedPush, certified⟩ := accepted
  exact ⟨body, push, image.read (CharsetGraph12.bodyFor_mem selected),
    image.read (CharsetGraph12.bodyFor_mem selectedPush), CharsetGraph12.certify_read certified⟩

def MergeGraph.push (p : MergeGraph) (prior : List Interval) (incoming : Interval) : List Interval :=
  match prior with
  | [] => [incoming]
  | last :: earlier =>
    if p.adjacent.target incoming.lo (min u32Max (last.hi + p.saturatingAddend)) == 5
      then ⟨last.lo, max last.hi incoming.hi⟩ :: earlier else incoming :: prior

def Graph.key (p : Graph) (a b : Interval) : Bool :=
  if p.keyInclusive then decide (a.lo < b.lo ∨ a.lo = b.lo ∧ a.hi ≤ b.hi)
  else decide (a.lo < b.lo ∨ a.lo = b.lo ∧ a.hi < b.hi)

def Graph.enterLoop (p : Graph) (left right : Nat) : Bool :=
  p.leftBound.target 0 left == 9 || p.rightBound.target 0 right == 9

def Graph.takeLeft (p : Graph) (left right : List Interval) : Bool :=
  let take :=
    if p.rightEnd.target 0 right.length == 11 then true
    else if p.leftCheck.target 0 left.length == 14 then
      match left, right with
      | a :: _, b :: _ => p.key a b
      | _, _ => false
    else false
  p.choice.target (if take then 1 else 0) == 21

/-- Both slice indices advance only on their respective selection arm. A
changed decision can index an exhausted side, which returns none here. -/
def Graph.select (p : Graph) (left right : List Interval) : Option (List Interval) :=
  if p.enterLoop left.length right.length then
    if p.takeLeft left right then
      match left with
      | [] => none
      | a :: tail => (p.select tail right).map (a :: ·)
    else
      match right with
      | [] => none
      | b :: tail => (p.select left tail).map (b :: ·)
  else some []
termination_by left.length + right.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

/-- Execute bb27's update before the back edge to bb5. The output buffer
does not participate in either input index test. -/
def Graph.loop (p : Graph) (left right prior : List Interval) : Option (List Interval) :=
  if p.enterLoop left.length right.length then
    if p.takeLeft left right then
      match left with
      | [] => none
      | a :: tail => p.loop tail right (p.merge.push prior a)
    else
      match right with
      | [] => none
      | b :: tail => p.loop left tail (p.merge.push prior b)
  else some prior
termination_by left.length + right.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

theorem loop_select (p : Graph) (left right prior : List Interval) :
    p.loop left right prior = (p.select left right).map (·.foldl p.merge.push prior) := by
  rw [Graph.loop.eq_def, Graph.select.eq_def]
  split
  · split
    · cases left with
      | nil => rfl
      | cons a tail =>
        change p.loop tail right (p.merge.push prior a) =
          ((p.select tail right).map (a :: ·)).map (·.foldl p.merge.push prior)
        rw [loop_select p tail right (p.merge.push prior a)]
        cases p.select tail right <;> rfl
    · cases right with
      | nil => rfl
      | cons b tail =>
        change p.loop left tail (p.merge.push prior b) =
          ((p.select left tail).map (b :: ·)).map (·.foldl p.merge.push prior)
        rw [loop_select p left tail (p.merge.push prior b)]
        cases p.select left tail <;> rfl
  · rfl
termination_by left.length + right.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

def Graph.run (p : Graph) (left right : List Interval) : Option (Except MergeFault (List Interval)) :=
  if left.length + right.length < 2^64 then
    (p.loop left right []).map fun reversed => .ok reversed.reverse
  else some (.error .overflow)

/-- Relate unconsumed lengths in the loop summary to the MIR comparisons
on indices, including the equality test when the right index is at the end. -/
theorem remaining (index length : Nat) (h : index ≤ length) :
    (index < length ↔ 0 < length - index) ∧ (index = length ↔ 0 = length - index) := by omega

theorem next_index_fits (index length : Nat) (live : index < length) (width : length < 2^64) :
    index + 1 ≤ length ∧ index + 1 < 2^64 := by omega

theorem push_exact (prior : List Interval) (incoming : Interval) :
    mergeCanonical.push prior incoming = pinnedUnion.merge.push u32Max prior incoming := by
  cases prior with
  | nil => rfl
  | cons last rest =>
    by_cases h : incoming.lo ≤ min u32Max (last.hi + 1) <;>
      simp [MergeGraph.push, mergeCanonical, Test.target, Comparison.eval, pinnedUnion,
        PushProgram.push, BoundField.read, h]

theorem key_exact (a b : Interval) : canonical.key a b = pinnedUnion.takeLeft a b := rfl

theorem guarded_loop (left right : List Interval) :
    canonical.enterLoop left.length right.length = (!left.isEmpty || !right.isEmpty) := by
  cases left <;> cases right <;>
    simp [Graph.enterLoop, canonical, Test.target, Comparison.eval]

theorem take_left_empty (a : Interval) (tail : List Interval) :
    canonical.takeLeft (a :: tail) [] = true := rfl

theorem take_right_empty (b : Interval) (tail : List Interval) :
    canonical.takeLeft [] (b :: tail) = false := by
  simp [Graph.takeLeft, canonical, Test.target, Comparison.eval, Switch.target]

theorem take_paired (a b : Interval) (as bs : List Interval) :
    canonical.takeLeft (a :: as) (b :: bs) = pinnedUnion.takeLeft a b := by
  have exhausted : (canonical.rightEnd.target 0 (b :: bs).length == 11) = false := by
    simp [canonical, Test.target, Comparison.eval]
  have valid : (canonical.leftCheck.target 0 (a :: as).length == 14) = true := by
    simp [canonical, Test.target, Comparison.eval]
  simp only [Graph.takeLeft, exhausted, valid, Bool.false_eq_true, ite_false, ite_true]
  rw [← key_exact]
  cases canonical.key a b <;> rfl

theorem select_exact (left right : List Interval) :
    canonical.select left right = some (pinnedUnion.select left right) := by
  cases left with
  | nil =>
    cases right with
    | nil => rw [Graph.select, UnionProgram.select, guarded_loop]; rfl
    | cons b bs =>
      rw [Graph.select, guarded_loop, take_right_empty]
      simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.not_true, Bool.not_false, Bool.false_or,
        ite_true, Bool.false_eq_true, ite_false, select_exact [] bs, Option.map_some, UnionProgram.select]
  | cons a as =>
    cases right with
    | nil =>
      rw [Graph.select, guarded_loop, take_left_empty]
      simp only [List.isEmpty_cons, Bool.not_false, Bool.true_or, ite_true,
        select_exact as [], Option.map_some, UnionProgram.select]
      cases as <;> simp only [UnionProgram.select]
    | cons b bs =>
      rw [Graph.select, guarded_loop, take_paired, UnionProgram.select]
      simp only [List.isEmpty_cons, Bool.not_false, Bool.true_or, ite_true]
      split
      · rw [select_exact as (b :: bs)]; rfl
      · rw [select_exact (a :: as) bs]; rfl
termination_by left.length + right.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

theorem run_exact (left right : List Interval) :
    canonical.run left right = some (pinnedUnion.run left right) := by
  have pushed : canonical.merge.push = pinnedUnion.merge.push u32Max := by
    funext prior incoming
    exact push_exact prior incoming
  by_cases fit : left.length + right.length < 2^64
  · simp only [Graph.run, UnionProgram.run, ite_eq_left fit, loop_select, select_exact,
      Option.map_some, pushed]
  · simp only [Graph.run, UnionProgram.run, ite_eq_right fit]

theorem decoded_run {bodies : List Body} {p : {p : Graph // p = canonical}}
    (_ : decodeBodies bodies = some p) (left right : List Interval)
    (fits : left.length + right.length < 2^64) :
    p.val.run left right = some (.ok (RustCharsetUnion.union u32Max left right)) := by
  rw [p.property, run_exact, MatchRelA3Charset.pinned_union_exact left right fits]

end RegexRel.SourceMatch.Trust.CharsetUnion12
