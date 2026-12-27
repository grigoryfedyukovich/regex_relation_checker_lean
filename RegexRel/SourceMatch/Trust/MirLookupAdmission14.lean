module

public import RegexRel.SourceMatch.Trust.MirLookup14

/-! Complete charset membership method and its actual captured closure.
The image is independently admitted from the relocated capture, and
its associated execution uses the logical typed receiver/callback proof. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirLookupAdmission14

open MirCursorAdmission14 (Template BoundTemplate check)
open MirIntervalAdmission14 (select blockShape)
open MirNormalization14 (WordInterval Vector project)

def lookup : Template := ⟨PublicPin.pin29951,[
  ([r###"_3 = copy _2 as u32 (IntToInt);"###, r###"_6 = &((*_1).0: std::vec::Vec<charset::Interval>);"###],r###"_5 = <Vec<Interval> as Deref>::deref(move _6) -> [return: bb1, unwind unreachable];"###),
  ([r###"_8 = &_3;"###, r###"_7 = {closure@src/charset.rs:104:30: 104:40} { value: move _8 };"###],r###"_4 = core::slice::<impl [Interval]>::partition_point::<{closure@src/charset.rs:104:30: 104:40}>(copy _5, move _7) -> [return: bb2, unwind unreachable];"###),
  ([r###"_9 = Gt(copy _4, const 0_usize);"###],r###"switchInt(move _9) -> [0: bb4, otherwise: bb3];"###),
  ([r###"_12 = &((*_1).0: std::vec::Vec<charset::Interval>);"###, r###"_14 = SubWithOverflow(copy _4, const 1_usize);"###],r###"assert(!move (_14.1: bool), "attempt to compute `{} - {}`, which would overflow", copy _4, const 1_usize) -> [success: bb5, unwind unreachable];"###),
  ([r###"_0 = const false;"###],r###"goto -> bb7;"###),
  ([r###"_13 = move (_14.0: usize);"###],r###"_11 = <Vec<Interval> as std::ops::Index<usize>>::index(move _12, move _13) -> [return: bb6, unwind unreachable];"###),
  ([r###"_10 = copy ((*_11).1: u32);"###, r###"_0 = Ge(move _10, copy _3);"###],r###"goto -> bb7;"###),
  ([],r###"return;"###)]⟩

def callback : Template := ⟨PublicPin.pin30018,[
  ([r###"_3 = copy ((*_2).0: u32);"###, r###"_5 = no_retag copy ((*_1).0: &u32);"###, r###"_4 = copy (*_5);"###, r###"_0 = Le(move _3, move _4);"###],r###"return;"###)]⟩

def templates : List Template := [lookup,callback]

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

theorem Image.execution (im : Image rows) (v : Vector) (r : MirBorrow14.Ref)
    (xs : List WordInterval) (c : Scalar)
    (live : MirBorrow14.read v r = some xs) (width : xs.length < 2^64)
    (norm : RustIntervals.Normalized (xs.map project)) :
    BoundTemplate rows lookup ∧ BoundTemplate rows callback ∧
      (MirLookup14.body v r c = some true ↔ ∃ i ∈ xs.map project, i.contains c = true) :=
  ⟨im.bound lookup (by simp [templates]),im.bound callback (by simp [templates]),
    MirLookup14.normalized_membership v r c xs live width norm⟩

end RegexRel.SourceMatch.Trust.MirLookupAdmission14
