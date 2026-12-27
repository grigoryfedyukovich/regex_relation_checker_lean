module

public import RegexRel.SourceMatch.Trust.MirSubtract14

/-! Complete captured subtraction blocks, including the two independently
advanced iterators, checked predecessor, saturating successor and both
Interval::new calls. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirSubtractAdmission14

open MirCursorAdmission14 (Template BoundTemplate check)
open MirIntervalAdmission14 (select blockShape)
open MirNormalization14 (WordInterval Vector project)
def subtract : Template := ⟨PublicPin.pin30460,[
  ([],r###"_3 = Vec::<Interval>::new() -> [return: bb1, unwind unreachable];"###),
  ([r###"_5 = &((*_1).0: std::vec::Vec<charset::Interval>);"###],r###"_4 = <&Vec<Interval> as IntoIterator>::into_iter(move _5) -> [return: bb2, unwind unreachable];"###),
  ([r###"_6 = move _4;"###],r###"goto -> bb3;"###),
  ([r###"_8 = &mut _6;"###],r###"_7 = <std::slice::Iter<'_, Interval> as Iterator>::next(copy _8) -> [return: bb4, unwind unreachable];"###),
  ([r###"_9 = discriminant(_7);"###],r###"switchInt(move _9) -> [0: bb7, 1: bb6, otherwise: bb5];"###),
  ([],r###"unreachable;"###),
  ([r###"_10 = copy ((_7 as Some).0: &charset::Interval);"###, r###"_11 = copy ((*_10).0: u32);"###, r###"_13 = &((*_2).0: std::vec::Vec<charset::Interval>);"###],r###"_12 = <&Vec<Interval> as IntoIterator>::into_iter(move _13) -> [return: bb8, unwind unreachable];"###),
  ([r###"_50 = move _3;"###, r###"_0 = CharSet { intervals: move _50 };"###],r###"return;"###),
  ([r###"_14 = move _12;"###],r###"goto -> bb9;"###),
  ([r###"_16 = &mut _14;"###],r###"_15 = <std::slice::Iter<'_, Interval> as Iterator>::next(copy _16) -> [return: bb10, unwind unreachable];"###),
  ([r###"_17 = discriminant(_15);"###],r###"switchInt(move _17) -> [0: bb20, 1: bb11, otherwise: bb5];"###),
  ([r###"_18 = copy ((_15 as Some).0: &charset::Interval);"###, r###"_20 = copy ((*_18).1: u32);"###, r###"_21 = copy _11;"###, r###"_19 = Lt(move _20, move _21);"###],r###"switchInt(move _19) -> [0: bb12, otherwise: bb9];"###),
  ([r###"_23 = copy ((*_18).0: u32);"###, r###"_24 = copy ((*_10).1: u32);"###, r###"_22 = Gt(move _23, move _24);"###],r###"switchInt(move _22) -> [0: bb13, otherwise: bb9];"###),
  ([r###"_26 = copy ((*_18).0: u32);"###, r###"_27 = copy _11;"###, r###"_25 = Gt(move _26, move _27);"###],r###"switchInt(move _25) -> [0: bb17, otherwise: bb14];"###),
  ([r###"_29 = &mut _3;"###, r###"_31 = copy _11;"###, r###"_33 = copy ((*_18).0: u32);"###, r###"_34 = SubWithOverflow(copy _33, const 1_u32);"###],r###"assert(!move (_34.1: bool), "attempt to compute `{} - {}`, which would overflow", move _33, const 1_u32) -> [success: bb15, unwind unreachable];"###),
  ([r###"_32 = move (_34.0: u32);"###],r###"_30 = Interval::new(move _31, move _32) -> [return: bb16, unwind unreachable];"###),
  ([],r###"_28 = Vec::<Interval>::push(move _29, move _30) -> [return: bb17, unwind unreachable];"###),
  ([r###"_36 = copy _11;"###, r###"_38 = copy ((*_18).1: u32);"###],r###"_37 = core::num::<impl u32>::saturating_add(move _38, const 1_u32) -> [return: bb18, unwind unreachable];"###),
  ([],r###"_35 = <u32 as Ord>::max(move _36, move _37) -> [return: bb19, unwind unreachable];"###),
  ([r###"_11 = move _35;"###, r###"_40 = copy _11;"###, r###"_41 = copy ((*_10).1: u32);"###, r###"_39 = Gt(move _40, move _41);"###],r###"switchInt(move _39) -> [0: bb9, otherwise: bb20];"###),
  ([r###"_43 = copy _11;"###, r###"_44 = copy ((*_10).1: u32);"###, r###"_42 = Le(move _43, move _44);"###],r###"switchInt(move _42) -> [0: bb3, otherwise: bb21];"###),
  ([r###"_46 = &mut _3;"###, r###"_48 = copy _11;"###, r###"_49 = copy ((*_10).1: u32);"###],r###"_47 = Interval::new(move _48, move _49) -> [return: bb22, unwind unreachable];"###),
  ([],r###"_45 = Vec::<Interval>::push(move _46, move _47) -> [return: bb3, unwind unreachable];"###)]⟩

def templates : List Template := [subtract]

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
    (source remove : List WordInterval) (hl : MirBorrow14.read left l = some source)
    (hr : MirBorrow14.read right r = some remove) :
    BoundTemplate rows subtract ∧
      ∃ receipt, MirSubtract14.body left right l r = some receipt ∧ receipt.output.contents = none ∧
        receipt.value.map project = RustCharsetSubtract.subtract RustCharsetPrimitives.u32Max (source.map project) (remove.map project) :=
  ⟨im.bound subtract (by simp [templates]),
    MirSubtract14.body_exact left right l r source remove hl hr⟩

end RegexRel.SourceMatch.Trust.MirSubtractAdmission14
