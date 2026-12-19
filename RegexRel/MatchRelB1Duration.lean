module

public import RegexRel.MatchSource

@[expose] public section
namespace RegexRel.MatchRelB1

open MatchSource (asNanos duration_bound)

-- The standard-library duration constructor takes u64 milliseconds and
-- represents that time by whole seconds and a subsecond nanosecond field.
def durationParts (ms : UInt64) : UInt64 × UInt32 :=
  (UInt64.ofNat (ms.toNat / 1000), UInt32.ofNat ((ms.toNat % 1000) * 1000000))

theorem deadline_duration (ms : Nat) (positive : 0 < ms) (width : ms < 2^64) :
    let input := UInt64.ofNat ms
    let parts := durationParts input
    input.toNat = ms ∧ parts.1.toNat = ms / 1000 ∧ parts.2.toNat = (ms % 1000) * 1000000 ∧
      parts.2.toNat < 1000000000 ∧
      parts.1.toNat * 1000000000 + parts.2.toNat = asNanos ms ∧
      0 < asNanos ms ∧ asNanos ms < 2^84 := by
  have msExact := UInt64.toNat_ofNat_of_lt' width
  have secExact : (UInt64.ofNat (ms / 1000)).toNat = ms / 1000 :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.div_le_self ms 1000) width)
  have modBound := Nat.mod_lt ms (by decide : 0 < 1000)
  have subExact : (UInt32.ofNat ((ms % 1000) * 1000000)).toNat = (ms % 1000) * 1000000 :=
    UInt32.toNat_ofNat_of_lt' (by change (ms % 1000) * 1000000 < 2^32; omega)
  simp only [durationParts, msExact, secExact, subExact, true_and]
  have quotient := Nat.div_add_mod ms 1000
  refine ⟨by omega, ?_, by unfold asNanos; omega, duration_bound ms width⟩
  unfold asNanos
  omega

end RegexRel.MatchRelB1
