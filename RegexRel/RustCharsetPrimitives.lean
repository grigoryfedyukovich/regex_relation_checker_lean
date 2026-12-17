module

public import RegexRel.RustCharsetNormalize

@[expose] public section

namespace RegexRel.RustCharsetPrimitives

open RustCharsetNormalize (Bounded NumericMember normalizeIntervals normalize_intervals_contract)

def u32Max : Nat := 2 ^ 32 - 1
def empty : List Interval := []
def singleton (letter : Scalar) : List Interval := [⟨letter.val, letter.val⟩]

def range (lo hi : Scalar) : List Interval := normalizeIntervals u32Max [⟨lo.val, hi.val⟩]

def checkedRange (lo hi : Scalar) : Option (List Interval) :=
  if lo.val ≤ hi.val then some (range lo hi) else none

def alphabetIntervals : Alphabet → List Interval
  | .ascii => [⟨0, 0x7F⟩]
  | .unicode => [⟨0, 0xD7FF⟩, ⟨0xE000, 0x10FFFF⟩]

def digitsRaw : List Interval := [⟨0x30, 0x39⟩]
def wordRaw : List Interval := [⟨0x30, 0x39⟩, ⟨0x41, 0x5A⟩, ⟨0x5F, 0x5F⟩, ⟨0x61, 0x7A⟩]
def spaceRaw : List Interval := [⟨0x09, 0x0D⟩, ⟨0x20, 0x20⟩]

def digits : List Interval := normalizeIntervals u32Max digitsRaw
def word : List Interval := normalizeIntervals u32Max wordRaw
def space : List Interval := normalizeIntervals u32Max spaceRaw

def isEmpty (ranges : List Interval) : Bool := ranges.isEmpty

def asSingleton : List Interval → Option Scalar
  | [i] =>
    if i.lo = i.hi then
      if scalar : IsScalar i.lo then some ⟨i.lo, scalar⟩ else none
    else none
  | _ => none

theorem u32_fits (letter : Scalar) : letter.val ≤ u32Max := by
  have upper := letter.property.1
  unfold u32Max
  omega

theorem empty_and_singleton (letter candidate : Scalar) :
    RustIntervals.Normalized empty ∧ RustIntervals.Normalized (singleton letter) ∧
    RustIntervals.test empty candidate = false ∧
    (RustIntervals.test (singleton letter) candidate = true ↔ candidate = letter) := by
  refine ⟨by simp [empty, RustIntervals.Normalized, RustIntervals.WellFormed],
    by simp [singleton, RustIntervals.Normalized, RustIntervals.WellFormed],
    rfl, ?_⟩
  simp only [singleton, RustIntervals.test_singleton, Interval.contains_iff]
  constructor
  · rintro ⟨lower, upper⟩
    exact Subtype.ext (Nat.le_antisymm upper lower)
  · rintro rfl
    exact ⟨le_rfl, le_rfl⟩

theorem ordered_range (lo hi : Scalar) (ordered : lo.val ≤ hi.val) :
    RustIntervals.Normalized (range lo hi) ∧
    ∀ letter, RustIntervals.test (range lo hi) letter = true ↔ lo.val ≤ letter.val ∧ letter.val ≤ hi.val := by
  have bounds : Bounded u32Max [⟨lo.val, hi.val⟩] := by
    intro i found
    obtain rfl := List.mem_singleton.mp found
    exact ⟨ordered, u32_fits hi⟩
  obtain ⟨_, normal, members⟩ := normalize_intervals_contract u32Max [⟨lo.val, hi.val⟩] bounds
  refine ⟨normal, fun letter => ?_⟩
  have interval := (RustIntervals.containsRaw_iff _ letter.val normal.wellFormed normal.separated).trans
    (members letter.val)
  simpa [range, NumericMember, RustIntervals.test] using interval

theorem range_refuses_reversed (lo hi : Scalar) (reversed : hi.val < lo.val) :
    checkedRange lo hi = none := by
  simp [checkedRange, Nat.not_le_of_gt reversed]

theorem universe_exact (mode : Alphabet) :
    RustIntervals.Normalized (alphabetIntervals mode) ∧
    ∀ letter, RustIntervals.test (alphabetIntervals mode) letter = mode.admits letter := by
  have normal : RustIntervals.Normalized (alphabetIntervals mode) := by
    cases mode <;> simp [alphabetIntervals, RustIntervals.Normalized, RustIntervals.WellFormed]
  refine ⟨normal, fun letter => Bool.eq_iff_iff.mpr ?_⟩
  have meaning := RustIntervals.containsRaw_iff (alphabetIntervals mode) letter.val normal.wellFormed normal.separated
  change RustIntervals.test (alphabetIntervals mode) letter = true ↔ _
  rw [RustIntervals.test, meaning]
  have scalar := letter.property
  cases mode
  · simp [alphabetIntervals, Alphabet.admits]
  · simp [alphabetIntervals, Alphabet.admits]
    unfold IsScalar at scalar
    omega

private theorem shorthands_bounds :
    Bounded u32Max digitsRaw ∧ Bounded u32Max wordRaw ∧ Bounded u32Max spaceRaw := by
  simp [Bounded, u32Max, digitsRaw, wordRaw, spaceRaw]

theorem shorthand_exact (mode : Alphabet) (letter : Scalar) :
    RustIntervals.Normalized digits ∧ RustIntervals.Normalized word ∧ RustIntervals.Normalized space ∧
    RustIntervals.test digits letter = digit.test mode letter ∧
    RustIntervals.test word letter = wordClass.test mode letter ∧
    RustIntervals.test space letter = spaceClass.test mode letter := by
  obtain ⟨_, normD, rangeD⟩ := normalize_intervals_contract u32Max digitsRaw shorthands_bounds.1
  obtain ⟨_, normW, rangeW⟩ := normalize_intervals_contract u32Max wordRaw shorthands_bounds.2.1
  obtain ⟨_, normS, rangeS⟩ := normalize_intervals_contract u32Max spaceRaw shorthands_bounds.2.2
  refine ⟨normD, normW, normS, Bool.eq_iff_iff.mpr ?_, Bool.eq_iff_iff.mpr ?_, Bool.eq_iff_iff.mpr ?_⟩
  · rw [digits, RustIntervals.test, RustIntervals.containsRaw_iff _ _ normD.wellFormed normD.separated]
    change NumericMember _ letter.val ↔ _
    rw [rangeD]
    cases mode <;> simp [NumericMember, digitsRaw, digit, CharClass.test, Alphabet.admits, Interval.contains]
    all_goals omega
  · rw [word, RustIntervals.test, RustIntervals.containsRaw_iff _ _ normW.wellFormed normW.separated]
    change NumericMember _ letter.val ↔ _
    rw [rangeW]
    cases mode <;>
      simp [NumericMember, wordRaw, wordClass, digit, literal, CharClass.test, Alphabet.admits,
        Interval.contains, Bool.and_eq_true] <;> omega
  · rw [space, RustIntervals.test, RustIntervals.containsRaw_iff _ _ normS.wellFormed normS.separated]
    change NumericMember _ letter.val ↔ _
    rw [rangeS]
    cases mode <;>
      simp [NumericMember, spaceRaw, spaceClass, literal, CharClass.test, Alphabet.admits,
        Interval.contains, Bool.and_eq_true]
    all_goals omega

theorem empty_structure (ranges : List Interval) : isEmpty ranges = true ↔ ranges = [] := by
  cases ranges <;> simp [isEmpty]

theorem singleton_structure (ranges : List Interval) (letter : Scalar) :
    asSingleton ranges = some letter ↔ ranges = singleton letter := by
  constructor
  · intro saw
    cases ranges with
    | nil => contradiction
    | cons i rest =>
      cases rest with
      | cons a b => contradiction
      | nil =>
        simp only [asSingleton] at saw
        split at saw
        next same =>
          split at saw
          next scalar =>
            have lower := congrArg Subtype.val (Option.some.inj saw)
            change i.lo = letter.val at lower
            obtain ⟨lo, hi⟩ := i
            simp only at same lower
            simp [singleton, ← lower, same]
          next _ => contradiction
        next _ => contradiction
  · rintro rfl
    simp [singleton, asSingleton, letter.property]

theorem primitive_contracts (mode : Alphabet) (ranges : List Interval) (letter candidate : Scalar)
    (observed : asSingleton ranges = some letter) :
    (isEmpty ranges = true ↔ ranges = []) ∧
    (RustIntervals.test ranges candidate = true ↔ candidate = letter) ∧
    RustIntervals.Normalized (alphabetIntervals mode) ∧
    RustIntervals.test (alphabetIntervals mode) candidate = mode.admits candidate := by
  refine ⟨empty_structure _, ?_, (universe_exact mode).1, (universe_exact mode).2 candidate⟩
  rw [(singleton_structure ranges letter).mp observed]
  exact (empty_and_singleton letter candidate).2.2.2

namespace Controls

theorem surrogate_only_nonempty :
    isEmpty [⟨0xD800, 0xDFFF⟩] = false ∧
      ∀ letter, RustIntervals.test [⟨0xD800, 0xDFFF⟩] letter = false := by
  refine ⟨rfl, fun letter => Bool.eq_false_iff.mpr ?_⟩
  rw [RustIntervals.test_singleton]
  have scalar := letter.property
  unfold IsScalar at scalar
  intro member
  obtain ⟨lo, hi⟩ := (Interval.contains_iff _ _).mp member
  change 0xD800 ≤ letter.val at lo
  change letter.val ≤ 0xDFFF at hi
  omega

theorem one_scalar_without_structural_singleton :
    asSingleton [⟨0xD800, 0xE000⟩] = none ∧
      ∀ letter, RustIntervals.test [⟨0xD800, 0xE000⟩] letter = true ↔ letter.val = 0xE000 := by
  refine ⟨rfl, fun letter => ?_⟩
  rw [RustIntervals.test_singleton, Interval.contains_iff]
  change (0xD800 ≤ letter.val ∧ letter.val ≤ 0xE000) ↔ _
  have scalar := letter.property
  unfold IsScalar at scalar
  omega

end Controls

end RegexRel.RustCharsetPrimitives
