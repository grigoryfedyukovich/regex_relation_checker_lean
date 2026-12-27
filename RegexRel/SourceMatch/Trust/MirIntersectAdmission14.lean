module

public import RegexRel.SourceMatch.Trust.MirIntersect14

/-! Complete captured intersection body, with both live receiver indices,
max/min endpoints, actual Interval::new result and output transfer. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirIntersectAdmission14

open MirCursorAdmission14 (Template BoundTemplate check)
open MirIntervalAdmission14 (select blockShape)
open MirNormalization14 (WordInterval Vector project)
def intersect : Template := ⟨PublicPin.pin30293,[
  ([],r###"_3 = Vec::<Interval>::new() -> [return: bb1, unwind unreachable];"###),
  ([r###"_4 = const 0_usize;"###, r###"_5 = const 0_usize;"###],r###"goto -> bb2;"###),
  ([r###"_7 = copy _4;"###, r###"_9 = &((*_1).0: std::vec::Vec<charset::Interval>);"###],r###"_8 = Vec::<Interval>::len(move _9) -> [return: bb3, unwind unreachable];"###),
  ([r###"_6 = Lt(move _7, move _8);"###],r###"switchInt(move _6) -> [0: bb18, otherwise: bb4];"###),
  ([r###"_11 = copy _5;"###, r###"_13 = &((*_2).0: std::vec::Vec<charset::Interval>);"###],r###"_12 = Vec::<Interval>::len(move _13) -> [return: bb5, unwind unreachable];"###),
  ([r###"_10 = Lt(move _11, move _12);"###],r###"switchInt(move _10) -> [0: bb18, otherwise: bb6];"###),
  ([r###"_16 = &((*_1).0: std::vec::Vec<charset::Interval>);"###, r###"_17 = copy _4;"###],r###"_15 = <Vec<Interval> as std::ops::Index<usize>>::index(move _16, move _17) -> [return: bb7, unwind unreachable];"###),
  ([r###"_14 = copy (*_15);"###, r###"_20 = &((*_2).0: std::vec::Vec<charset::Interval>);"###, r###"_21 = copy _5;"###],r###"_19 = <Vec<Interval> as std::ops::Index<usize>>::index(move _20, move _21) -> [return: bb8, unwind unreachable];"###),
  ([r###"_18 = copy (*_19);"###, r###"_23 = copy (_14.0: u32);"###, r###"_24 = copy (_18.0: u32);"###],r###"_22 = <u32 as Ord>::max(move _23, move _24) -> [return: bb9, unwind unreachable];"###),
  ([r###"_26 = copy (_14.1: u32);"###, r###"_27 = copy (_18.1: u32);"###],r###"_25 = <u32 as Ord>::min(move _26, move _27) -> [return: bb10, unwind unreachable];"###),
  ([r###"_28 = Le(copy _22, copy _25);"###],r###"switchInt(move _28) -> [0: bb13, otherwise: bb11];"###),
  ([r###"_30 = &mut _3;"###],r###"_31 = Interval::new(copy _22, copy _25) -> [return: bb12, unwind unreachable];"###),
  ([],r###"_29 = Vec::<Interval>::push(move _30, move _31) -> [return: bb13, unwind unreachable];"###),
  ([r###"_33 = copy (_14.1: u32);"###, r###"_34 = copy (_18.1: u32);"###, r###"_32 = Lt(move _33, move _34);"###],r###"switchInt(move _32) -> [0: bb16, otherwise: bb14];"###),
  ([r###"_35 = AddWithOverflow(copy _4, const 1_usize);"###],r###"assert(!move (_35.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _4, const 1_usize) -> [success: bb15, unwind unreachable];"###),
  ([r###"_4 = move (_35.0: usize);"###],r###"goto -> bb2;"###),
  ([r###"_36 = AddWithOverflow(copy _5, const 1_usize);"###],r###"assert(!move (_36.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _5, const 1_usize) -> [success: bb17, unwind unreachable];"###),
  ([r###"_5 = move (_36.0: usize);"###],r###"goto -> bb2;"###),
  ([r###"_37 = move _3;"###, r###"_0 = CharSet { intervals: move _37 };"###],r###"return;"###)]⟩

def templates : List Template := [intersect]

structure Image (rows : List String) : Type where
  checked : templates.all (check rows) = true

def load (rows : List String) : Option (Image rows) :=
  if h : templates.all (check rows) = true then some ⟨h⟩ else none

theorem Image.bound (im : Image rows) (t : Template) (member : t ∈ templates) :
    BoundTemplate rows t := by
  have h := List.all_eq_true.mp im.checked t member
  unfold check at h
  cases got : select t.body Fix04.PublicPin.pinBodies with
  | none => simp [got] at h
  | some b =>
    simp only [got,Option.any_some,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨b,got,PublicPin.Body.check_iff.mp h.1,h.2⟩

theorem Image.execution (im : Image rows) (left right : Vector) (l r : MirBorrow14.Ref)
    (xs ys : List WordInterval) (hl : MirBorrow14.read left l = some xs)
    (hr : MirBorrow14.read right r = some ys) (widthL : xs.length < 2^64) (widthR : ys.length < 2^64) :
    BoundTemplate rows intersect ∧
      ∃ receipt, MirIntersect14.body left right l r = some receipt ∧ receipt.output.contents = none ∧
        receipt.value.map project = RustCharsetIntersection.intersect (xs.map project) (ys.map project) :=
  ⟨im.bound intersect (by simp [templates]),
    MirIntersect14.body_exact left right l r xs ys hl hr widthL widthR⟩

end RegexRel.SourceMatch.Trust.MirIntersectAdmission14
