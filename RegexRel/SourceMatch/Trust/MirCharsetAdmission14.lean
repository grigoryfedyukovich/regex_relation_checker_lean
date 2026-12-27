module

public import RegexRel.SourceMatch.Trust.MirCharsetConstruct14

/-! Whole selected singleton and range constructor bodies. Admission
also binds the actual Interval::new and normalization callee bodies,
so the local execution cannot substitute a syntactically different
constructor, pointer guard, ownership conversion or call target. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirCharsetAdmission14

open MirCursorAdmission14 (Template BoundTemplate check)
open MirIntervalAdmission14 (select blockShape)
open MirBox14 (Layout Usize)
open MirNormalization14 (project)

def singletonBody : Template := ⟨PublicPin.pin29421,[
  -- bb0
  ([r###"_2 = copy _1 as u32 (IntToInt);"###],r###"_4 = Box::<[Interval; 1]>::new_uninit() -> [return: bb1, unwind unreachable];"###),
  -- bb1
  ([],r###"_5 = Interval::new(copy _2, copy _2) -> [return: bb2, unwind unreachable];"###),
  -- bb2
  ([r###"_6 = copy (_4.0: std::ptr::Unique<std::mem::MaybeUninit<[charset::Interval; 1]>>) as *const std::mem::MaybeUninit<[charset::Interval; 1]> (BoxDerefTransmute);"###, r###"_7 = copy _6 as *const () (PtrToPtr);"###, r###"_8 = copy _7 as usize (Transmute);"###, r###"_9 = Sub(const <std::mem::MaybeUninit<[charset::Interval; 1]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);"###, r###"_10 = BitAnd(copy _8, copy _9);"###, r###"_11 = Eq(copy _10, const 0_usize);"###],r###"assert(copy _11, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[charset::Interval; 1]> as std::mem::SizedTypeProperties>::ALIGN, copy _8) -> [success: bb4, unwind unreachable];"###),
  -- bb3
  ([r###"_0 = CharSet { intervals: move _3 };"###],r###"return;"###),
  -- bb4
  ([r###"_12 = copy _6 as *const () (PtrToPtr);"###, r###"_13 = copy _12 as usize (Transmute);"###, r###"_14 = Ne(const <std::mem::MaybeUninit<[charset::Interval; 1]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);"###, r###"_15 = Eq(copy _13, const 0_usize);"###, r###"_16 = BitAnd(copy _15, copy _14);"###, r###"_17 = Not(copy _16);"###],r###"assert(copy _17, "null pointer dereference occurred") -> [success: bb5, unwind unreachable];"###),
  -- bb5
  ([r###"(((*_6).1: std::mem::ManuallyDrop<[charset::Interval; 1]>).0: [charset::Interval; 1]) = [move _5];"###],r###"_3 = std::boxed::box_assume_init_into_vec_unsafe::<Interval, 1>(copy _4) -> [return: bb3, unwind unreachable];"###)]⟩

def rangeBody : Template := ⟨PublicPin.pin29484,[
  -- bb0
  ([],r###"_4 = Box::<[Interval; 1]>::new_uninit() -> [return: bb1, unwind unreachable];"###),
  -- bb1
  ([r###"_6 = copy _1 as u32 (IntToInt);"###, r###"_7 = copy _2 as u32 (IntToInt);"###],r###"_5 = Interval::new(move _6, move _7) -> [return: bb2, unwind unreachable];"###),
  -- bb2
  ([r###"_8 = copy (_4.0: std::ptr::Unique<std::mem::MaybeUninit<[charset::Interval; 1]>>) as *const std::mem::MaybeUninit<[charset::Interval; 1]> (BoxDerefTransmute);"###, r###"_9 = copy _8 as *const () (PtrToPtr);"###, r###"_10 = copy _9 as usize (Transmute);"###, r###"_11 = Sub(const <std::mem::MaybeUninit<[charset::Interval; 1]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);"###, r###"_12 = BitAnd(copy _10, copy _11);"###, r###"_13 = Eq(copy _12, const 0_usize);"###],r###"assert(copy _13, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[charset::Interval; 1]> as std::mem::SizedTypeProperties>::ALIGN, copy _10) -> [success: bb5, unwind unreachable];"###),
  -- bb3
  ([],r###"_0 = CharSet::from_u32_intervals(move _3) -> [return: bb4, unwind unreachable];"###),
  -- bb4
  ([],r###"return;"###),
  -- bb5
  ([r###"_14 = copy _8 as *const () (PtrToPtr);"###, r###"_15 = copy _14 as usize (Transmute);"###, r###"_16 = Ne(const <std::mem::MaybeUninit<[charset::Interval; 1]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);"###, r###"_17 = Eq(copy _15, const 0_usize);"###, r###"_18 = BitAnd(copy _17, copy _16);"###, r###"_19 = Not(copy _18);"###],r###"assert(copy _19, "null pointer dereference occurred") -> [success: bb6, unwind unreachable];"###),
  -- bb6
  ([r###"(((*_8).1: std::mem::ManuallyDrop<[charset::Interval; 1]>).0: [charset::Interval; 1]) = [move _5];"###],r###"_3 = std::boxed::box_assume_init_into_vec_unsafe::<Interval, 1>(copy _4) -> [return: bb3, unwind unreachable];"###)]⟩

def templates : List Template := [singletonBody,rangeBody]

structure Image (rows : List String) where
  interval : MirIntervalAdmission14.Image rows
  normalizer : MirNormalizationAdmission14.Image rows
  checked : templates.all (check rows) = true

def load (rows : List String) : Option (Image rows) := do
  let interval ← MirIntervalAdmission14.load rows
  let normalizer ← MirNormalizationAdmission14.load rows
  if h : templates.all (check rows) = true then some ⟨interval,normalizer,h⟩ else none

theorem Image.bound (im : Image rows) (t : Template) (member : t ∈ templates) :
    BoundTemplate rows t := by
  have h := List.all_eq_true.mp im.checked t member
  unfold check at h
  cases got : select t.body Fix04.PublicPin.pinBodies with
  | none => simp [got] at h
  | some b =>
    simp only [got,Option.any_some,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨b,got,PublicPin.Body.check_iff.mp h.1,h.2⟩

theorem Image.range_execution (im : Image rows) (layout : Layout) (owner : Nat) (address : Usize)
    (lo hi : Scalar)
    (admitted : MirBox14.admissible layout (MirBox14.pointer (MirBox14.fresh owner address)) = true) :
    BoundTemplate rows rangeBody ∧
      (MirCharsetConstruct14.fromInterval layout owner address lo hi).map
        (fun r => r.normalizer.loop.value.map project) = RustCharsetPrimitives.checkedRange lo hi :=
  ⟨im.bound rangeBody (by simp [templates]),
    MirCharsetConstruct14.range_projection layout owner address lo hi admitted⟩

theorem Image.singleton_execution (im : Image rows) (layout : Layout) (owner : Nat) (address : Usize)
    (letter : Scalar)
    (admitted : MirBox14.admissible layout (MirBox14.pointer (MirBox14.fresh owner address)) = true) :
    BoundTemplate rows singletonBody ∧
      ∃ r, MirCharsetConstruct14.singleton layout owner address letter = some r ∧ r.box.live = false ∧
        r.vector.contents = none ∧ r.value.map project = RustCharsetPrimitives.singleton letter :=
  ⟨im.bound singletonBody (by simp [templates]),
    MirCharsetConstruct14.singleton_exact layout owner address letter admitted⟩

end RegexRel.SourceMatch.Trust.MirCharsetAdmission14
