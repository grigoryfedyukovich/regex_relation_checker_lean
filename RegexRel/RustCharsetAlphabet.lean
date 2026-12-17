module

public import RegexRel.RustCharsetPrimitives
public import RegexRel.RustCharsetUnion
public import RegexRel.RustCharsetIntersection
public import RegexRel.RustCharsetSubtract
public import RegexRel.RegexConfig

@[expose] public section

namespace RegexRel.RustCharsetAlphabet

open RustCharsetNormalize (Bounded NumericMember normalizeIntervals normalize_intervals_contract)
open RustCharsetPrimitives (alphabetIntervals u32Max singleton)
open RustIntervals (Normalized test)

def complement (mode : Alphabet) (ranges : List Interval) : List Interval :=
  RustCharsetSubtract.subtract u32Max (alphabetIntervals mode) ranges

def clipped (mode : Alphabet) (ranges : List Interval) : List Interval :=
  RustCharsetIntersection.intersect ranges (alphabetIntervals mode)

def newline : Scalar := ⟨0x0A, by decide⟩

def dotIntervals (mode : Alphabet) (matchesNewline : Bool) : List Interval :=
  if matchesNewline then alphabetIntervals mode else complement mode (singleton newline)

theorem alphabet_headroom (mode : Alphabet) :
    ∀ i ∈ alphabetIntervals mode, i.hi < u32Max := by
  cases mode <;> simp [alphabetIntervals, u32Max]

theorem alphabet_bounded (mode : Alphabet) : Bounded u32Max (alphabetIntervals mode) := by
  intro i member
  exact ⟨(RustCharsetPrimitives.universe_exact mode).1.1 i member, (alphabet_headroom mode i member).le⟩

theorem complement_contract (mode : Alphabet) (ranges : List Interval)
    (bounds : Bounded u32Max ranges) (normal : Normalized ranges) :
    Bounded u32Max (complement mode ranges) ∧ Normalized (complement mode ranges) ∧
    ∀ letter, test (complement mode ranges) letter = (mode.admits letter && !test ranges letter) := by
  obtain ⟨bounded, normalized, _, _⟩ := RustCharsetSubtract.subtract_numeric u32Max
    (alphabetIntervals mode) ranges (alphabet_headroom mode) bounds
    (RustCharsetPrimitives.universe_exact mode).1 normal
  obtain ⟨_, _, membership⟩ := RustCharsetSubtract.subtract_contract u32Max (alphabetIntervals mode) ranges
    (alphabet_headroom mode) bounds (RustCharsetPrimitives.universe_exact mode).1 normal
  refine ⟨bounded, normalized, fun letter => Bool.eq_iff_iff.mpr ?_⟩
  simp only [complement, membership, Bool.and_eq_true, Bool.not_eq_true',
    (RustCharsetPrimitives.universe_exact mode).2 letter]

theorem clipped_contract (mode : Alphabet) (ranges : List Interval)
    (bounds : Bounded u32Max ranges) (normal : Normalized ranges) :
    Bounded u32Max (clipped mode ranges) ∧ Normalized (clipped mode ranges) ∧
    ∀ letter, test (clipped mode ranges) letter = (mode.admits letter && test ranges letter) := by
  obtain ⟨bounded, normalized, _, membership⟩ := RustCharsetIntersection.intersect_contract u32Max ranges
    (alphabetIntervals mode) bounds (alphabet_bounded mode) normal (RustCharsetPrimitives.universe_exact mode).1
  refine ⟨bounded, normalized, fun letter => Bool.eq_iff_iff.mpr ?_⟩
  simp [clipped, membership, and_comm, (RustCharsetPrimitives.universe_exact mode).2 letter]

theorem dot_contract (mode : Alphabet) (matchesNewline : Bool) :
    Bounded u32Max (dotIntervals mode matchesNewline) ∧ Normalized (dotIntervals mode matchesNewline) ∧
    ∀ letter, test (dotIntervals mode matchesNewline) letter = (RegexRel.dot matchesNewline).test mode letter := by
  cases matchesNewline with
  | true =>
    exact ⟨alphabet_bounded mode, (RustCharsetPrimitives.universe_exact mode).1,
      (RustCharsetPrimitives.universe_exact mode).2⟩
  | false =>
    have bounds : Bounded u32Max (singleton newline) := by
      intro i member
      obtain rfl := List.mem_singleton.mp member
      exact ⟨le_rfl, RustCharsetPrimitives.u32_fits newline⟩
    have normal := (RustCharsetPrimitives.empty_and_singleton newline newline).2.1
    obtain ⟨fit, ordered, meaning⟩ := complement_contract mode (singleton newline) bounds normal
    refine ⟨fit, ordered, fun letter => Bool.eq_iff_iff.mpr ?_⟩
    change test (complement mode (singleton newline)) letter = true ↔ _
    rw [meaning, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, dot_correct]
    change (mode.admits letter = true ∧ ¬ (test (singleton newline) letter = true)) ↔ _
    rw [not_congr (RustCharsetPrimitives.empty_and_singleton newline letter).2.2.2]
    constructor
    · rintro ⟨admitted, differs⟩
      exact ⟨admitted, .inr fun eq => differs (Subtype.ext eq)⟩
    · rintro ⟨admitted, no⟩
      exact ⟨admitted, fun eq => no.elim (by decide) (fun differs => differs (congrArg Subtype.val eq))⟩

theorem unicode_surrogate_gap (value : Nat) (start : 0xD800 ≤ value) (finish : value ≤ 0xDFFF) :
    ¬ NumericMember (alphabetIntervals .unicode) value := by
  simp [NumericMember, alphabetIntervals]
  omega

/-- The class language in the independent source specification uses interval
endpoints, set operators, and the configured universe. Machine-word range
preflight concerns the interval endpoints; a reversed logical empty interval
is represented by the empty vector. -/
def Encodable : CharClass → Prop
  | .interval interval => interval.hi ≤ u32Max
  | .union a b | .inter a b => Encodable a ∧ Encodable b
  | .complement a => Encodable a
  | .universal => True

def encodeClass (mode : Alphabet) : CharClass → List Interval
  | .interval i => if i.lo ≤ i.hi then clipped mode (normalizeIntervals u32Max [i]) else []
  | .union a b => RustCharsetUnion.union u32Max (encodeClass mode a) (encodeClass mode b)
  | .inter a b => RustCharsetIntersection.intersect (encodeClass mode a) (encodeClass mode b)
  | .complement a => complement mode (encodeClass mode a)
  | .universal => alphabetIntervals mode

theorem encode_class_correct (mode : Alphabet) (set : CharClass) (room : Encodable set) :
    Bounded u32Max (encodeClass mode set) ∧ Normalized (encodeClass mode set) ∧
    ∀ letter, test (encodeClass mode set) letter = set.test mode letter := by
  induction set with
  | interval i =>
    by_cases ordered : i.lo ≤ i.hi
    · have bounds : Bounded u32Max [i] := by
        intro item member
        obtain rfl := List.mem_singleton.mp member
        exact ⟨ordered, room⟩
      obtain ⟨fit, normal, exactMembers⟩ := normalize_intervals_contract u32Max [i] bounds
      obtain ⟨encodedFit, encodedOrder, exactClip⟩ := clipped_contract mode _ fit normal
      simp only [encodeClass, ite_eq_left ordered]
      refine ⟨encodedFit, encodedOrder, fun letter => ?_⟩
      rw [exactClip, CharClass.test]
      have exactTest : test (normalizeIntervals u32Max [i]) letter = i.contains letter := by
        apply Bool.eq_iff_iff.mpr
        have exactNumeric := (RustIntervals.containsRaw_iff _ _ normal.wellFormed normal.separated).trans
          (exactMembers letter.val)
        simpa [test, NumericMember, Interval.contains_iff] using exactNumeric
      rw [exactTest]
    · simp only [encodeClass, ite_eq_right ordered]
      refine ⟨by simp [Bounded], by simp [Normalized, RustIntervals.WellFormed], fun letter => ?_⟩
      rw [RustIntervals.test_empty, CharClass.test, eq_comm, Bool.eq_false_iff]
      intro hit
      simp only [Bool.and_eq_true] at hit
      have member := (Interval.contains_iff i letter).mp hit.2
      omega
  | union a b ihA ihB =>
    obtain ⟨fitA, normalA, exactA⟩ := ihA room.1
    obtain ⟨fitB, normalB, exactB⟩ := ihB room.2
    obtain ⟨fit, normal, meaning, _, _, _⟩ :=
      RustCharsetUnion.union_contract u32Max _ _ fitA fitB normalA normalB
    exact ⟨fit, normal, fun letter =>
      Bool.eq_iff_iff.mpr (by simp [encodeClass, meaning, exactA, exactB, CharClass.test])⟩
  | inter a b ihA ihB =>
    obtain ⟨fitA, normalA, exactA⟩ := ihA room.1
    obtain ⟨fitB, normalB, exactB⟩ := ihB room.2
    obtain ⟨fit, normal, _, meaning⟩ :=
      RustCharsetIntersection.intersect_contract u32Max _ _ fitA fitB normalA normalB
    exact ⟨fit, normal, fun letter =>
      Bool.eq_iff_iff.mpr (by simp [encodeClass, meaning, exactA, exactB, CharClass.test])⟩
  | complement a ih =>
    obtain ⟨input, sorted, exactA⟩ := ih room
    obtain ⟨fit, normal, meaning⟩ := complement_contract mode _ input sorted
    exact ⟨fit, normal, fun letter => by simp [encodeClass, meaning, exactA, CharClass.test]⟩
  | universal =>
    exact ⟨alphabet_bounded mode, (RustCharsetPrimitives.universe_exact mode).1,
      (RustCharsetPrimitives.universe_exact mode).2⟩

theorem shorthand_mode (letter : Scalar) :
    digit.test .unicode letter = digit.test .ascii letter ∧
    wordClass.test .unicode letter = wordClass.test .ascii letter ∧
    spaceClass.test .unicode letter = spaceClass.test .ascii letter := by
  obtain ⟨_, _, _, du, wu, su⟩ := RustCharsetPrimitives.shorthand_exact .unicode letter
  obtain ⟨_, _, _, da, wa, sa⟩ := RustCharsetPrimitives.shorthand_exact .ascii letter
  exact ⟨du.symm.trans da, wu.symm.trans wa, su.symm.trans sa⟩

theorem configured_set_contracts (wordMax : Nat) (config : RegexConfig.Config) (set : CharClass)
    (room : Encodable set) :
    let policy := RegexConfig.sourceProfile wordMax config
    let mode := policy.alphabet
    Normalized (encodeClass mode set) ∧
    Normalized (dotIntervals mode policy.dotMatchesNewline) ∧
    ∀ letter,
      test (encodeClass mode set) letter = set.test mode letter ∧
      test (dotIntervals mode policy.dotMatchesNewline) letter = (RegexRel.dot policy.dotMatchesNewline).test mode letter ∧
      test (encodeClass mode (.complement digit)) letter = (mode.admits letter && !digit.test mode letter) ∧
      test (encodeClass mode (.complement wordClass)) letter = (mode.admits letter && !wordClass.test mode letter) ∧
      test (encodeClass mode (.complement spaceClass)) letter = (mode.admits letter && !spaceClass.test mode letter) := by
  let mode := config.alphabet
  obtain ⟨_, normal, meaning⟩ := encode_class_correct mode set room
  obtain ⟨_, dotOrder, dotMeaning⟩ := dot_contract mode config.dotMatchesNewline
  have digitsRoom : Encodable digit := by simp [digit, Encodable, u32Max]
  have wordRoom : Encodable wordClass := by simp [wordClass, digit, literal, Encodable, u32Max]
  have spaceRoom : Encodable spaceClass := by simp [spaceClass, literal, Encodable, u32Max]
  exact ⟨normal, dotOrder, fun letter => ⟨meaning letter, dotMeaning letter,
    (encode_class_correct mode (.complement digit) digitsRoom).2.2 letter,
    (encode_class_correct mode (.complement wordClass) wordRoom).2.2 letter,
    (encode_class_correct mode (.complement spaceClass) spaceRoom).2.2 letter⟩⟩

end RegexRel.RustCharsetAlphabet
