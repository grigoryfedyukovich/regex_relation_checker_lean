module

public import RegexRel.SourceMatch.Trust.MirCursorAdmission14
public import RegexRel.SourceMatch.Trust.MirNormalizationEntry14

/-! Complete selected normalization body and sort-key closure. The
explicit layouts are the exact source pin statements for the entry, loop,
borrowed last-element update, vector append, and final owner moves. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirNormalizationAdmission14

open MirCursorAdmission14 (Template BoundTemplate check)
open MirIntervalAdmission14 (select blockShape)
open PublicPin (Bound)
open MirNormalization14 (Vector WordInterval project pushValue)
open MirNormalizationEntry14 (iterator output sorted)
open MirNormalizationLoop14 (Finished)
open MatchRelA3Charset (pinnedNormalize)

def normalizer : Template := ⟨PublicPin.pin29550,[
  -- bb0
  ([r###"_4 = &mut _1;"###],r###"_3 = <Vec<Interval> as DerefMut>::deref_mut(move _4) -> [return: bb1, unwind unreachable];"###),
  -- bb1
  ([],r###"_2 = std::slice::<impl [Interval]>::sort_by_key::<(u32, u32), {closure@src/charset.rs:54:31: 54:41}>(copy _3, const ZeroSized: {closure@src/charset.rs:54:31: 54:41}) -> [return: bb2, unwind unreachable];"###),
  -- bb2
  ([r###"_7 = &_1;"###],r###"_6 = Vec::<Interval>::len(move _7) -> [return: bb3, unwind unreachable];"###),
  -- bb3
  ([],r###"_5 = Vec::<Interval>::with_capacity(move _6) -> [return: bb4, unwind unreachable];"###),
  -- bb4
  ([r###"_9 = move _1;"###],r###"_8 = <Vec<Interval> as IntoIterator>::into_iter(move _9) -> [return: bb5, unwind unreachable];"###),
  -- bb5
  ([r###"_10 = move _8;"###],r###"goto -> bb6;"###),
  -- bb6
  ([r###"_12 = &mut _10;"###],r###"_11 = <std::vec::IntoIter<Interval> as Iterator>::next(copy _12) -> [return: bb7, unwind unreachable];"###),
  -- bb7
  ([r###"_13 = discriminant(_11);"###],r###"switchInt(move _13) -> [0: bb10, 1: bb9, otherwise: bb8];"###),
  -- bb8
  ([],r###"unreachable;"###),
  -- bb9
  ([r###"_14 = copy ((_11 as Some).0: charset::Interval);"###, r###"_17 = &mut _5;"###],r###"_16 = <Vec<Interval> as DerefMut>::deref_mut(move _17) -> [return: bb11, unwind unreachable];"###),
  -- bb10
  ([],r###"drop(_10) -> [return: bb18, unwind unreachable];"###),
  -- bb11
  ([],r###"_15 = core::slice::<impl [Interval]>::last_mut(copy _16) -> [return: bb12, unwind unreachable];"###),
  -- bb12
  ([r###"_18 = discriminant(_15);"###],r###"switchInt(move _18) -> [1: bb13, 0: bb17, otherwise: bb8];"###),
  -- bb13
  ([r###"_19 = move ((_15 as Some).0: &mut charset::Interval);"###, r###"_21 = copy (_14.0: u32);"###, r###"_23 = copy ((*_19).1: u32);"###],r###"_22 = core::num::<impl u32>::saturating_add(move _23, const 1_u32) -> [return: bb14, unwind unreachable];"###),
  -- bb14
  ([r###"_20 = Le(move _21, move _22);"###],r###"switchInt(move _20) -> [0: bb17, otherwise: bb15];"###),
  -- bb15
  ([r###"_25 = copy ((*_19).1: u32);"###, r###"_26 = copy (_14.1: u32);"###],r###"_24 = <u32 as Ord>::max(move _25, move _26) -> [return: bb16, unwind unreachable];"###),
  -- bb16
  ([r###"((*_19).1: u32) = move _24;"###],r###"goto -> bb6;"###),
  -- bb17
  ([r###"_28 = &mut _5;"###],r###"_27 = Vec::<Interval>::push(move _28, copy _14) -> [return: bb6, unwind unreachable];"###),
  -- bb18
  ([r###"_29 = move _5;"###, r###"_0 = CharSet { intervals: move _29 };"###],r###"return;"###)]⟩

def key : Template := ⟨PublicPin.pin29690,[
  -- bb0
  ([r###"_3 = copy ((*_2).0: u32);"###, r###"_4 = copy ((*_2).1: u32);"###, r###"_0 = (move _3, move _4);"###],r###"return;"###)]⟩

def templates : List Template := [normalizer,key]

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

theorem Image.execution (im : Image rows) (input : Vector) (xs : List WordInterval)
    (free : input.loans = []) (contents : input.contents = some xs)
    (width : xs.length < 2^64) :
    BoundTemplate rows normalizer ∧ BoundTemplate rows key ∧
      ∃ receipt, MirNormalizationEntry14.body input = some receipt ∧ receipt.source.contents = none ∧
        Finished receipt.loop (iterator input xs) (output input) (((sorted xs).foldl pushValue []).reverse) ∧
        receipt.loop.value.map project = pinnedNormalize.run (xs.map project) :=
  ⟨im.bound normalizer (by simp [templates]),im.bound key (by simp [templates]),
    MirNormalizationEntry14.body_exact input xs free contents width⟩

end RegexRel.SourceMatch.Trust.MirNormalizationAdmission14
