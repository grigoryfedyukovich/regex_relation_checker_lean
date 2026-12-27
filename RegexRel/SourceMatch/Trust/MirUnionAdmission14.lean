module

public import RegexRel.SourceMatch.Trust.MirUnion14

/-! Complete captured union body and its selected push_merged callee.
The logical index loop and callee proof share the original receiver
values, not a supplied sorted merge output. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirUnionAdmission14

open MirCursorAdmission14 (Template BoundTemplate check)
open MirIntervalAdmission14 (select blockShape)
open MirNormalization14 (WordInterval Vector project)
def union : Template := ⟨PublicPin.pin30035,[
  ([r###"_6 = &((*_1).0: std::vec::Vec<charset::Interval>);"###],r###"_5 = Vec::<Interval>::len(move _6) -> [return: bb1, unwind unreachable];"###),
  ([r###"_8 = &((*_2).0: std::vec::Vec<charset::Interval>);"###],r###"_7 = Vec::<Interval>::len(move _8) -> [return: bb2, unwind unreachable];"###),
  ([r###"_9 = AddWithOverflow(copy _5, copy _7);"###],r###"assert(!move (_9.1: bool), "attempt to compute `{} + {}`, which would overflow", move _5, move _7) -> [success: bb3, unwind unreachable];"###),
  ([r###"_4 = move (_9.0: usize);"###],r###"_3 = Vec::<Interval>::with_capacity(move _4) -> [return: bb4, unwind unreachable];"###),
  ([r###"_10 = const 0_usize;"###, r###"_11 = const 0_usize;"###],r###"goto -> bb5;"###),
  ([r###"_13 = copy _10;"###, r###"_15 = &((*_1).0: std::vec::Vec<charset::Interval>);"###],r###"_14 = Vec::<Interval>::len(move _15) -> [return: bb6, unwind unreachable];"###),
  ([r###"_12 = Lt(move _13, move _14);"###],r###"switchInt(move _12) -> [0: bb7, otherwise: bb9];"###),
  ([r###"_17 = copy _11;"###, r###"_19 = &((*_2).0: std::vec::Vec<charset::Interval>);"###],r###"_18 = Vec::<Interval>::len(move _19) -> [return: bb8, unwind unreachable];"###),
  ([r###"_16 = Lt(move _17, move _18);"###],r###"switchInt(move _16) -> [0: bb28, otherwise: bb9];"###),
  ([r###"_22 = copy _11;"###, r###"_24 = &((*_2).0: std::vec::Vec<charset::Interval>);"###],r###"_23 = Vec::<Interval>::len(move _24) -> [return: bb10, unwind unreachable];"###),
  ([r###"_21 = Eq(move _22, move _23);"###],r###"switchInt(move _21) -> [0: bb12, otherwise: bb11];"###),
  ([r###"_20 = const true;"###],r###"goto -> bb20;"###),
  ([r###"_26 = copy _10;"###, r###"_28 = &((*_1).0: std::vec::Vec<charset::Interval>);"###],r###"_27 = Vec::<Interval>::len(move _28) -> [return: bb13, unwind unreachable];"###),
  ([r###"_25 = Lt(move _26, move _27);"###],r###"switchInt(move _25) -> [0: bb15, otherwise: bb14];"###),
  ([r###"_33 = &((*_1).0: std::vec::Vec<charset::Interval>);"###, r###"_34 = copy _10;"###],r###"_32 = <Vec<Interval> as std::ops::Index<usize>>::index(move _33, move _34) -> [return: bb16, unwind unreachable];"###),
  ([r###"_20 = const false;"###],r###"goto -> bb20;"###),
  ([r###"_31 = copy ((*_32).0: u32);"###, r###"_37 = &((*_1).0: std::vec::Vec<charset::Interval>);"###, r###"_38 = copy _10;"###],r###"_36 = <Vec<Interval> as std::ops::Index<usize>>::index(move _37, move _38) -> [return: bb17, unwind unreachable];"###),
  ([r###"_35 = copy ((*_36).1: u32);"###, r###"_30 = (move _31, move _35);"###, r###"_29 = &_30;"###, r###"_43 = &((*_2).0: std::vec::Vec<charset::Interval>);"###, r###"_44 = copy _11;"###],r###"_42 = <Vec<Interval> as std::ops::Index<usize>>::index(move _43, move _44) -> [return: bb18, unwind unreachable];"###),
  ([r###"_41 = copy ((*_42).0: u32);"###, r###"_47 = &((*_2).0: std::vec::Vec<charset::Interval>);"###, r###"_48 = copy _11;"###],r###"_46 = <Vec<Interval> as std::ops::Index<usize>>::index(move _47, move _48) -> [return: bb19, unwind unreachable];"###),
  ([r###"_45 = copy ((*_46).1: u32);"###, r###"_40 = (move _41, move _45);"###, r###"_39 = &_40;"###],r###"_20 = <(u32, u32) as PartialOrd>::le(move _29, move _39) -> [return: bb20, unwind unreachable];"###),
  ([r###"_50 = copy _20;"###],r###"switchInt(move _50) -> [0: bb24, otherwise: bb21];"###),
  ([r###"_53 = &((*_1).0: std::vec::Vec<charset::Interval>);"###, r###"_54 = copy _10;"###],r###"_52 = <Vec<Interval> as std::ops::Index<usize>>::index(move _53, move _54) -> [return: bb22, unwind unreachable];"###),
  ([r###"_51 = copy (*_52);"###, r###"_55 = AddWithOverflow(copy _10, const 1_usize);"###],r###"assert(!move (_55.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _10, const 1_usize) -> [success: bb23, unwind unreachable];"###),
  ([r###"_10 = move (_55.0: usize);"###, r###"_49 = copy _51;"###],r###"goto -> bb27;"###),
  ([r###"_58 = &((*_2).0: std::vec::Vec<charset::Interval>);"###, r###"_59 = copy _11;"###],r###"_57 = <Vec<Interval> as std::ops::Index<usize>>::index(move _58, move _59) -> [return: bb25, unwind unreachable];"###),
  ([r###"_56 = copy (*_57);"###, r###"_60 = AddWithOverflow(copy _11, const 1_usize);"###],r###"assert(!move (_60.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _11, const 1_usize) -> [success: bb26, unwind unreachable];"###),
  ([r###"_11 = move (_60.0: usize);"###, r###"_49 = copy _56;"###],r###"goto -> bb27;"###),
  ([r###"_62 = &mut _3;"###, r###"_63 = copy _49;"###],r###"_61 = CharSet::push_merged(copy _62, move _63) -> [return: bb5, unwind unreachable];"###),
  ([r###"_64 = move _3;"###, r###"_0 = CharSet { intervals: move _64 };"###],r###"return;"###)]⟩

def push : Template := ⟨PublicPin.pin30736,[
  ([],r###"_4 = <Vec<Interval> as DerefMut>::deref_mut(copy _1) -> [return: bb1, unwind unreachable];"###),
  ([],r###"_3 = core::slice::<impl [Interval]>::last_mut(copy _4) -> [return: bb2, unwind unreachable];"###),
  ([r###"_5 = discriminant(_3);"###],r###"switchInt(move _5) -> [1: bb3, 0: bb7, otherwise: bb9];"###),
  ([r###"_6 = move ((_3 as Some).0: &mut charset::Interval);"###, r###"_8 = copy (_2.0: u32);"###, r###"_10 = copy ((*_6).1: u32);"###],r###"_9 = core::num::<impl u32>::saturating_add(move _10, const 1_u32) -> [return: bb4, unwind unreachable];"###),
  ([r###"_7 = Le(move _8, move _9);"###],r###"switchInt(move _7) -> [0: bb7, otherwise: bb5];"###),
  ([r###"_12 = copy ((*_6).1: u32);"###, r###"_13 = copy (_2.1: u32);"###],r###"_11 = <u32 as Ord>::max(move _12, move _13) -> [return: bb6, unwind unreachable];"###),
  ([r###"((*_6).1: u32) = move _11;"###],r###"goto -> bb8;"###),
  ([],r###"_14 = Vec::<Interval>::push(copy _1, copy _2) -> [return: bb8, unwind unreachable];"###),
  ([],r###"return;"###),
  ([],r###"unreachable;"###)]⟩

def templates : List Template := [union,push]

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
    (hr : MirBorrow14.read right r = some ys) (width : xs.length+ys.length < 2^64) :
    BoundTemplate rows union ∧ BoundTemplate rows push ∧
      ∃ receipt, MirUnion14.body left right l r = some receipt ∧ receipt.output.contents = none ∧
        receipt.value.map project = RustCharsetUnion.union RustCharsetPrimitives.u32Max (xs.map project) (ys.map project) :=
  ⟨im.bound union (by simp [templates]),im.bound push (by simp [templates]),
    MirUnion14.body_exact left right l r xs ys hl hr width⟩

end RegexRel.SourceMatch.Trust.MirUnionAdmission14
