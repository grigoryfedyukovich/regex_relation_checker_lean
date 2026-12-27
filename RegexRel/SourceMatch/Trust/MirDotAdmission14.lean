module

public import RegexRel.SourceMatch.Trust.MirDot14

/-! Complete any/dot body, bound to the same captured rows as the
typed constant, constructor, and subtraction images. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirDotAdmission14

open MirCursorAdmission14 (Template BoundTemplate check)
open MirIntervalAdmission14 (select blockShape)
open MirNormalization14 (WordInterval Vector project)
def any : Template := ⟨PublicPin.pin29880,[
  ([],r###"_5 = Alphabet::scalar_intervals(copy _1) -> [return: bb1, unwind unreachable];"###),
  ([],r###"_4 = std::slice::<impl [Interval]>::to_vec(copy _5) -> [return: bb2, unwind unreachable];"###),
  ([],r###"_3 = CharSet::from_u32_intervals(move _4) -> [return: bb3, unwind unreachable];"###),
  ([],r###"switchInt(copy _2) -> [0: bb4, otherwise: bb8];"###),
  ([r###"_7 = &_3;"###],r###"_9 = CharSet::singleton(const '\n') -> [return: bb5, unwind unreachable];"###),
  ([r###"_8 = &_9;"###],r###"_6 = CharSet::subtract(move _7, copy _8) -> [return: bb6, unwind unreachable];"###),
  ([],r###"drop(_3) -> [return: bb7, unwind unreachable];"###),
  ([r###"_3 = move _6;"###],r###"drop(_9) -> [return: bb8, unwind unreachable];"###),
  ([r###"_0 = move _3;"###],r###"return;"###)]⟩

def templates : List Template := [any]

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

theorem Image.execution (im : Image rows) (layout : MirBox14.Layout) (owner : Nat)
    (address : MirBox14.Usize) (mode : Alphabet) (matchesNewline : Bool)
    (admitted : MirBox14.admissible layout (MirBox14.pointer (MirBox14.fresh (owner+4) address)) = true) :
    BoundTemplate rows any ∧
    (MirDot14.run layout owner address mode matchesNewline).map (fun result => result.value.map project) =
      some (RustCharsetAlphabet.dotIntervals mode matchesNewline) :=
  ⟨im.bound any (by simp [templates]),MirDot14.exact_value layout owner address mode matchesNewline admitted⟩

theorem transfer (im : CharsetAny13.Image rows) (p : CharsetAdmission12.Program)
    (layout : MirBox14.Layout) (owner : Nat) (address : MirBox14.Usize) (mode : Alphabet) (newline : Bool)
    (k : Nat)
    (admitted : MirBox14.admissible layout (MirBox14.pointer (MirBox14.fresh (owner+4) address)) = true) :
    (MirDot14.run layout owner address mode newline).map (fun result => result.value.map project) =
      CharsetAny13.run (CharsetAny13.linkedCalls p) im.code.val mode newline (9+k) 0 {} := by
  rw [MirDot14.exact_value _ _ _ _ _ admitted,im.linked]

end RegexRel.SourceMatch.Trust.MirDotAdmission14
