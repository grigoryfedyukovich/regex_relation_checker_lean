module

public import RegexRel.MatchRelG3MeterWidths

@[expose] public section
namespace RegexRel.MatchRelG3MeterWidths

open MatchSource (asNanos millis)

/-- The configured cap uses the target's native word width. These are the
last representable value and first wrapping value on that same target. -/
theorem cap_word_boundary :
    (USize.ofNat (USize.size - 1)).toNat = USize.size - 1 ∧
      (USize.ofNat USize.size).toNat = 0 := by
  have positive : 0 < USize.size := by
    unfold USize.size
    exact Nat.two_pow_pos System.Platform.numBits
  exact ⟨USize.toNat_ofNat_of_lt' (by omega),by simp [USize.size]⟩

/-- A deadline of the largest u64 exactly reconstructs its nanoseconds.
The first larger millisecond value cannot round-trip through u64. -/
theorem deadline_word_boundary :
    let maxMs : Nat := 2^64 - 1
    let parts := MatchRelB1.durationParts (UInt64.ofNat maxMs)
    (UInt64.ofNat maxMs).toNat = maxMs ∧
      parts.1.toNat * 1000000000 + parts.2.toNat = asNanos maxMs ∧
      (UInt64.ofNat (2^64)).toNat = 0 := by
  have exact := MatchRelB1.deadline_duration (2^64 - 1) (by decide) (by decide)
  exact ⟨exact.1,exact.2.2.2.2.1,by decide⟩

/-- Independently maximal Duration-shaped observations still fit when
summed as report milliseconds. This bound accounts for all six fields. -/
theorem maximal_duration_sum :
    let reading := 2^64 * 1000000000 - 1
    let ms := millis reading
    let phases : MatchJSON.Phases := ⟨ms,ms,ms,ms,ms⟩
    MatchJSON.sum phases ms < 2^128 ∧
      (MatchRelE3.reportTime128 phases ms).toNat = MatchJSON.sum phases ms := by
  have room : DurationReading (2^64 * 1000000000 - 1) := by unfold DurationReading; decide
  have fit := millis_fits74 room
  have sum := phase_sum_fits ⟨_,_,_,_,_⟩ _ fit fit fit fit fit fit
  exact ⟨sum,(MatchRelE3.report_time_exact ..).mpr sum⟩

end RegexRel.MatchRelG3MeterWidths
