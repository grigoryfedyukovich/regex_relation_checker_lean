module

public import RegexRel.SourceMatch.Trust.MirShorthand14

/-! Complete captured digit, word and whitespace constructor methods,
including the array order, pointer checks and conversion arities. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirShorthandAdmission14

open MirCursorAdmission14 (Template BoundTemplate check)
open MirIntervalAdmission14 (select blockShape)
open MirNormalization14 (WordInterval Vector project)
def digits : Template := ⟨PublicPin.pin29704,[
  ([],r###"_0 = CharSet::from_interval(const '0', const '9') -> [return: bb1, unwind unreachable];"###),
  ([],r###"return;"###)]⟩

def word : Template := ⟨PublicPin.pin29716,[
  ([],r###"_2 = Box::<[Interval; 4]>::new_uninit() -> [return: bb1, unwind unreachable];"###),
  ([r###"_4 = const '0' as u32 (IntToInt);"###, r###"_5 = const '9' as u32 (IntToInt);"###],r###"_3 = Interval::new(move _4, move _5) -> [return: bb2, unwind unreachable];"###),
  ([r###"_7 = const 'A' as u32 (IntToInt);"###, r###"_8 = const 'Z' as u32 (IntToInt);"###],r###"_6 = Interval::new(move _7, move _8) -> [return: bb3, unwind unreachable];"###),
  ([r###"_10 = const '_' as u32 (IntToInt);"###, r###"_11 = const '_' as u32 (IntToInt);"###],r###"_9 = Interval::new(move _10, move _11) -> [return: bb4, unwind unreachable];"###),
  ([r###"_13 = const 'a' as u32 (IntToInt);"###, r###"_14 = const 'z' as u32 (IntToInt);"###],r###"_12 = Interval::new(move _13, move _14) -> [return: bb5, unwind unreachable];"###),
  ([r###"_15 = copy (_2.0: std::ptr::Unique<std::mem::MaybeUninit<[charset::Interval; 4]>>) as *const std::mem::MaybeUninit<[charset::Interval; 4]> (BoxDerefTransmute);"###, r###"_16 = copy _15 as *const () (PtrToPtr);"###, r###"_17 = copy _16 as usize (Transmute);"###, r###"_18 = Sub(const <std::mem::MaybeUninit<[charset::Interval; 4]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);"###, r###"_19 = BitAnd(copy _17, copy _18);"###, r###"_20 = Eq(copy _19, const 0_usize);"###],r###"assert(copy _20, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[charset::Interval; 4]> as std::mem::SizedTypeProperties>::ALIGN, copy _17) -> [success: bb8, unwind unreachable];"###),
  ([],r###"_0 = CharSet::from_u32_intervals(move _1) -> [return: bb7, unwind unreachable];"###),
  ([],r###"return;"###),
  ([r###"_21 = copy _15 as *const () (PtrToPtr);"###, r###"_22 = copy _21 as usize (Transmute);"###, r###"_23 = Ne(const <std::mem::MaybeUninit<[charset::Interval; 4]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);"###, r###"_24 = Eq(copy _22, const 0_usize);"###, r###"_25 = BitAnd(copy _24, copy _23);"###, r###"_26 = Not(copy _25);"###],r###"assert(copy _26, "null pointer dereference occurred") -> [success: bb9, unwind unreachable];"###),
  ([r###"(((*_15).1: std::mem::ManuallyDrop<[charset::Interval; 4]>).0: [charset::Interval; 4]) = [move _3, move _6, move _9, move _12];"###],r###"_1 = std::boxed::box_assume_init_into_vec_unsafe::<Interval, 4>(copy _2) -> [return: bb6, unwind unreachable];"###)]⟩

def space : Template := ⟨PublicPin.pin29807,[
  ([],r###"_2 = Box::<[Interval; 2]>::new_uninit() -> [return: bb1, unwind unreachable];"###),
  ([r###"_4 = const '\t' as u32 (IntToInt);"###, r###"_5 = const '\r' as u32 (IntToInt);"###],r###"_3 = Interval::new(move _4, move _5) -> [return: bb2, unwind unreachable];"###),
  ([r###"_7 = const ' ' as u32 (IntToInt);"###, r###"_8 = const ' ' as u32 (IntToInt);"###],r###"_6 = Interval::new(move _7, move _8) -> [return: bb3, unwind unreachable];"###),
  ([r###"_9 = copy (_2.0: std::ptr::Unique<std::mem::MaybeUninit<[charset::Interval; 2]>>) as *const std::mem::MaybeUninit<[charset::Interval; 2]> (BoxDerefTransmute);"###, r###"_10 = copy _9 as *const () (PtrToPtr);"###, r###"_11 = copy _10 as usize (Transmute);"###, r###"_12 = Sub(const <std::mem::MaybeUninit<[charset::Interval; 2]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);"###, r###"_13 = BitAnd(copy _11, copy _12);"###, r###"_14 = Eq(copy _13, const 0_usize);"###],r###"assert(copy _14, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[charset::Interval; 2]> as std::mem::SizedTypeProperties>::ALIGN, copy _11) -> [success: bb6, unwind unreachable];"###),
  ([],r###"_0 = CharSet::from_u32_intervals(move _1) -> [return: bb5, unwind unreachable];"###),
  ([],r###"return;"###),
  ([r###"_15 = copy _9 as *const () (PtrToPtr);"###, r###"_16 = copy _15 as usize (Transmute);"###, r###"_17 = Ne(const <std::mem::MaybeUninit<[charset::Interval; 2]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);"###, r###"_18 = Eq(copy _16, const 0_usize);"###, r###"_19 = BitAnd(copy _18, copy _17);"###, r###"_20 = Not(copy _19);"###],r###"assert(copy _20, "null pointer dereference occurred") -> [success: bb7, unwind unreachable];"###),
  ([r###"(((*_9).1: std::mem::ManuallyDrop<[charset::Interval; 2]>).0: [charset::Interval; 2]) = [move _3, move _6];"###],r###"_1 = std::boxed::box_assume_init_into_vec_unsafe::<Interval, 2>(copy _2) -> [return: bb4, unwind unreachable];"###)]⟩

def templates : List Template := [digits,word,space]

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

theorem Image.digits_execution (im : Image rows) (layout : MirBox14.Layout) (owner : Nat)
    (address : MirBox14.Usize)
    (admitted : MirBox14.admissible layout (MirBox14.pointer (MirBox14.fresh owner address)) = true) :
    BoundTemplate rows digits ∧
    (MirShorthand14.asciiDigits layout owner address).map (fun result => result.normalizer.loop.value.map project) =
      some RustCharsetPrimitives.digits :=
  ⟨im.bound digits (by simp [templates]),MirShorthand14.digits_exact layout owner address admitted⟩

theorem Image.word_execution (im : Image rows) (layout : MirBox14.Layout) (owner : Nat)
    (address : MirBox14.Usize)
    (admitted : MirBox14.admissible layout (MirArrayBox14.pointer (MirArrayBox14.fresh owner address 4)) = true) :
    BoundTemplate rows word ∧
    (MirShorthand14.asciiWord layout owner address).map (fun result => result.normalizer.loop.value.map project) =
      some RustCharsetPrimitives.word :=
  ⟨im.bound word (by simp [templates]),MirShorthand14.word_exact layout owner address admitted⟩

theorem Image.space_execution (im : Image rows) (layout : MirBox14.Layout) (owner : Nat)
    (address : MirBox14.Usize)
    (admitted : MirBox14.admissible layout (MirArrayBox14.pointer (MirArrayBox14.fresh owner address 2)) = true) :
    BoundTemplate rows space ∧
    (MirShorthand14.asciiSpace layout owner address).map (fun result => result.normalizer.loop.value.map project) =
      some RustCharsetPrimitives.space :=
  ⟨im.bound space (by simp [templates]),MirShorthand14.space_exact layout owner address admitted⟩

end RegexRel.SourceMatch.Trust.MirShorthandAdmission14
