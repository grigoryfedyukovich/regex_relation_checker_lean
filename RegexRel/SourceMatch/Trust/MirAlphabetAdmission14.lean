module

public import RegexRel.SourceMatch.Trust.MirAlphabet14

/-! The actual complement and clipping wrapper bodies and all five
alphabet constant/switch bodies, including the promoted DEL and Unicode
surrogate-gap values. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirAlphabetAdmission14

open MirCursorAdmission14 (Template BoundTemplate check)
open MirIntervalAdmission14 (select blockShape)
open MirNormalization14 (WordInterval Vector project)
def complement : Template := ⟨PublicPin.pin30663,[
  ([],r###"_5 = Alphabet::scalar_intervals(copy _2) -> [return: bb1, unwind unreachable];"###),
  ([],r###"_4 = std::slice::<impl [Interval]>::to_vec(copy _5) -> [return: bb2, unwind unreachable];"###),
  ([],r###"_3 = CharSet::from_u32_intervals(move _4) -> [return: bb3, unwind unreachable];"###),
  ([r###"_6 = &_3;"###],r###"_0 = CharSet::subtract(move _6, copy _1) -> [return: bb4, unwind unreachable];"###),
  ([],r###"drop(_3) -> [return: bb5, unwind unreachable];"###),
  ([],r###"return;"###)]⟩

def clipped : Template := ⟨PublicPin.pin30701,[
  ([],r###"_6 = Alphabet::scalar_intervals(copy _2) -> [return: bb1, unwind unreachable];"###),
  ([],r###"_5 = std::slice::<impl [Interval]>::to_vec(copy _6) -> [return: bb2, unwind unreachable];"###),
  ([],r###"_4 = CharSet::from_u32_intervals(move _5) -> [return: bb3, unwind unreachable];"###),
  ([r###"_3 = &_4;"###],r###"_0 = CharSet::intersect(copy _1, copy _3) -> [return: bb4, unwind unreachable];"###),
  ([],r###"drop(_4) -> [return: bb5, unwind unreachable];"###),
  ([],r###"return;"###)]⟩

def scalarIntervals : Template := ⟨PublicPin.pin33110,[
  ([r###"_2 = discriminant(_1);"###],r###"switchInt(move _2) -> [0: bb3, 1: bb2, otherwise: bb1];"###),
  ([],r###"unreachable;"###),
  ([r###"_0 = const config::Alphabet::scalar_intervals::UNICODE;"###],r###"goto -> bb4;"###),
  ([r###"_0 = const config::Alphabet::scalar_intervals::ASCII;"###],r###"goto -> bb4;"###),
  ([],r###"return;"###)]⟩

def asciiConst : Template := ⟨PublicPin.pin33139,[
  ([r###"StorageLive(_1);"###, r###"StorageLive(_2);"###, r###"_5 = const config::Alphabet::scalar_intervals::ASCII::promoted[0];"###, r###"_2 = &(*_5);"###, r###"_1 = &(*_2);"###, r###"_0 = move _1 as &[charset::Interval] (PointerCoercion(Unsize, Implicit));"###, r###"StorageDead(_2);"###, r###"StorageDead(_1);"###],r###"return;"###)]⟩

def asciiPromoted : Template := ⟨PublicPin.pin33160,[
  ([r###"_2 = Interval { start: const 0_u32, end: const 127_u32 };"###, r###"_1 = [move _2];"###, r###"_0 = &_1;"###],r###"return;"###)]⟩

def unicodeConst : Template := ⟨PublicPin.pin33173,[
  ([r###"StorageLive(_1);"###, r###"StorageLive(_2);"###, r###"_6 = const config::Alphabet::scalar_intervals::UNICODE::promoted[0];"###, r###"_2 = &(*_6);"###, r###"_1 = &(*_2);"###, r###"_0 = move _1 as &[charset::Interval] (PointerCoercion(Unsize, Implicit));"###, r###"StorageDead(_2);"###, r###"StorageDead(_1);"###],r###"return;"###)]⟩

def unicodePromoted : Template := ⟨PublicPin.pin33195,[
  ([r###"_2 = Interval { start: const 0_u32, end: const 55295_u32 };"###, r###"_3 = Interval { start: const 57344_u32, end: const 1114111_u32 };"###, r###"_1 = [move _2, move _3];"###, r###"_0 = &_1;"###],r###"return;"###)]⟩

def templates : List Template := [complement,clipped,scalarIntervals,asciiConst,asciiPromoted,unicodeConst,unicodePromoted]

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

theorem Image.complement_execution (im : Image rows) (input : Vector) (r : MirBorrow14.Ref)
    (mode : Alphabet) (xs : List WordInterval) (live : MirBorrow14.read input r = some xs) :
    (∀ t ∈ templates, BoundTemplate rows t) ∧
    ∃ result, MirAlphabet14.complement input r mode = some result ∧ result.universeOwner.contents = none ∧
      result.resultOwner.contents = none ∧
      result.value.map project = RustCharsetAlphabet.complement mode (xs.map project) :=
  ⟨im.bound,MirAlphabet14.complement_exact input r mode xs live⟩

theorem Image.clipped_execution (im : Image rows) (input : Vector) (r : MirBorrow14.Ref)
    (mode : Alphabet) (xs : List WordInterval) (live : MirBorrow14.read input r = some xs)
    (width : xs.length < 2^64) :
    (∀ t ∈ templates, BoundTemplate rows t) ∧
    ∃ result, MirAlphabet14.clipped input r mode = some result ∧ result.universeOwner.contents = none ∧
      result.resultOwner.contents = none ∧
      result.value.map project = RustCharsetAlphabet.clipped mode (xs.map project) :=
  ⟨im.bound,MirAlphabet14.clipped_exact input r mode xs live width⟩

end RegexRel.SourceMatch.Trust.MirAlphabetAdmission14
