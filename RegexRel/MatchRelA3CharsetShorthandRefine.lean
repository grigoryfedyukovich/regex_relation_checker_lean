module

public import RegexRel.MatchRelA3CharsetShorthandImage

@[expose] public section

namespace RegexRel.MatchRelA3Charset

open RustCharsetPrimitives (digits word space digitsRaw wordRaw spaceRaw u32Max)

theorem pinned_digits_exact (address : UInt64)
    (aligned : address &&& (intervalBox.alignment - 1) = 0) (live : address ≠ 0) :
    pinnedDigits.execute (some address) = .ok digits := by
  rw [DigitProgram.execute, normalized_range_call _ _ _ aligned live (by decide)]
  rfl

theorem pinned_word_exact (address : UInt64)
    (aligned : address &&& (intervalBox.alignment - 1) = 0) (live : address ≠ 0) :
    pinnedWord.execute (some address) = .ok word := by
  have packed : pinnedWord.endpoints.mapM (fun (lo, hi) => pinnedInterval.run lo hi) = .ok wordRaw := rfl
  have safe := box_address_safe pinnedWord.layout address
    (show address &&& (pinnedWord.layout.alignment - 1) = 0 from aligned) live
  simp only [ShorthandArray.execute, Bind.bind, Except.bind, packed, safe,
    Pure.pure, Except.pure, pinned_normalize_exact]
  rfl

theorem pinned_space_exact (address : UInt64)
    (aligned : address &&& (intervalBox.alignment - 1) = 0) (live : address ≠ 0) :
    pinnedSpace.execute (some address) = .ok space := by
  have packed : pinnedSpace.endpoints.mapM (fun (lo, hi) => pinnedInterval.run lo hi) = .ok spaceRaw := rfl
  have safe := box_address_safe pinnedSpace.layout address
    (show address &&& (pinnedSpace.layout.alignment - 1) = 0 from aligned) live
  simp only [ShorthandArray.execute, Bind.bind, Except.bind, packed, safe,
    Pure.pure, Except.pure, pinned_normalize_exact]
  rfl

theorem shifted_digit_control :
    let zero := RustDebugChar.ofChar '0'
    let test := fun program : DigitProgram =>
      (program.execute (some 8)).toOption.map (fun ranges =>
        (ranges.map (fun row => (row.lo, row.hi)), RustIntervals.test ranges zero))
    test pinnedDigits = some ([(48, 57)], true) ∧ test shiftedDigits = some ([(49, 57)], false) := by
  have left : pinnedDigits.execute (some 8) = .ok [⟨48, 57⟩] := by
    rw [pinned_digits_exact 8 (by decide) (by decide)]
    simp [RustCharsetPrimitives.digits, RustCharsetPrimitives.digitsRaw,
      RustCharsetNormalize.normalizeIntervals, RustCharsetNormalize.sortIntervals,
      RustCharsetNormalize.pushMerged]
  have right : shiftedDigits.execute (some 8) = .ok [⟨49, 57⟩] := by
    rw [DigitProgram.execute, normalized_range_call _ _ _ (by decide) (by decide) (by decide)]
    simp [RustCharsetPrimitives.range, shiftedDigits, RustCharsetNormalize.normalizeIntervals,
      RustCharsetNormalize.sortIntervals, RustCharsetNormalize.pushMerged]
  dsimp only
  rw [left, right]
  refine ⟨?_, ?_⟩ <;> decide +kernel


end RegexRel.MatchRelA3Charset
