module

public import RegexRel.MatchRelA3CharsetImage

@[expose] public section

namespace RegexRel.MatchRelA3Charset

open RustCharsetPrimitives (singleton range)
open RustCharsetNormalize (normalizeIntervals)

def intervalBox : BoxLayout := ⟨4, 8⟩

theorem pinned_interval_exact (first second : UInt32) (ordered : first ≤ second) :
    pinnedInterval.run first second = .ok ⟨first.toNat, second.toNat⟩ := by
  simp [IntervalProgram.run, ordered, pinnedInterval, WordSource.read]

theorem scalar_bounds_cast_exact (low high : Scalar) :
    scalarWord low ≤ scalarWord high ↔ low.val ≤ high.val := by
  change (scalarWord low).toNat ≤ (scalarWord high).toNat ↔ _
  rw [scalar_word_exact, scalar_word_exact]

theorem pinned_singleton_exact (letter : Scalar) (address : UInt64)
    (aligned : address &&& (intervalBox.alignment - 1) = 0) (live : address ≠ 0)
    (normalize : List Interval → List Interval) :
    pinnedSingleton.run pinnedInterval intervalBox normalize (some address) letter letter =
      .ok (singleton letter) := by
  have le : scalarWord letter ≤ scalarWord letter := (scalar_bounds_cast_exact letter letter).mpr (by rfl)
  have constructor := pinned_interval_exact (scalarWord letter) (scalarWord letter) le
  simp [VectorProgram.run, pinnedSingleton, WordSource.read, constructor, box_address_safe _ _ aligned live,
    RustCharsetPrimitives.singleton, scalar_word_exact, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem pinned_range_exact (low high : Scalar) (address : UInt64)
    (aligned : address &&& (intervalBox.alignment - 1) = 0) (live : address ≠ 0)
    (normalize : List Interval → List Interval) (ordered : low.val ≤ high.val) :
    pinnedRange.run pinnedInterval intervalBox normalize (some address) low high =
      .ok (normalize [⟨low.val, high.val⟩]) := by
  have constructor := pinned_interval_exact (scalarWord low) (scalarWord high)
    ((scalar_bounds_cast_exact low high).mpr ordered)
  simp [VectorProgram.run, pinnedRange, WordSource.read, constructor, box_address_safe _ _ aligned live,
    scalar_word_exact, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem pinned_range_reversed (low high : Scalar) (address : UInt64)
    (normalize : List Interval → List Interval) (bad : high.val < low.val) :
    pinnedRange.run pinnedInterval intervalBox normalize (some address) low high = .error .reversed := by
  have badWord : scalarWord high < scalarWord low := by
    change (scalarWord high).toNat < (scalarWord low).toNat
    simpa only [scalar_word_exact] using bad
  simp [VectorProgram.run, pinnedRange, WordSource.read, interval_assert_fails _ _ _ badWord,
    Bind.bind, Except.bind]

/-- Exact call result at the literal path of Builder::build. -/
theorem graph_literal_call (letter : Scalar) (address : UInt64)
    (aligned : address &&& (intervalBox.alignment - 1) = 0) (live : address ≠ 0) :
    pinnedSingleton.run pinnedInterval intervalBox id (some address) letter letter =
      .ok (RustNfaBuilderAtoms.literalLabel letter).val :=
  pinned_singleton_exact letter address aligned live id

theorem singleton_membership (letter candidate : Scalar) (address : UInt64)
    (aligned : address &&& (intervalBox.alignment - 1) = 0) (live : address ≠ 0) :
    ∃ ranges, pinnedSingleton.run pinnedInterval intervalBox id (some address) letter letter = .ok ranges ∧
      RustIntervals.Normalized ranges ∧ (RustIntervals.test ranges candidate = true ↔ candidate = letter) := by
  obtain ⟨_, shape, _, test⟩ := RustCharsetPrimitives.empty_and_singleton letter candidate
  exact ⟨singleton letter, pinned_singleton_exact letter address aligned live id, shape, test⟩

theorem widened_singleton_control :
    let a := RustDebugChar.ofChar 'a'
    let b := RustDebugChar.ofChar 'b'
    let test := fun p : VectorProgram =>
      (p.run pinnedInterval intervalBox id (some 8) a a).toOption.map (fun out =>
        (out.map (fun row => (row.lo, row.hi)), RustIntervals.test out b))
    test pinnedSingleton = some ([(97, 97)], false) ∧
    test widenedSingleton = some ([(97, 1114111)], true) := by
  dsimp only
  refine ⟨?_, ?_⟩ <;> decide +kernel

theorem pointer_guard_controls :
    let a := RustDebugChar.ofChar 'a'
    (pinnedSingleton.run pinnedInterval intervalBox id (some 1) a a).toOption = none ∧
    (pinnedSingleton.run pinnedInterval intervalBox id (some 0) a a).toOption = none ∧
    (pinnedSingleton.run pinnedInterval intervalBox id none a a).toOption = none := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel


end RegexRel.MatchRelA3Charset
