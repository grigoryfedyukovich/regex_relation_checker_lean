module
public import RegexRel.MatchRelG3RawApiCompletion

/-! The worker receives the unspent whole milliseconds. The reporting
configuration stays with the caller. Rust converts a u128 millisecond
reading to u64 with saturation before comparing and subtracting. -/
@[expose] public section

namespace RegexRel.SourceMatch

open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (wordMax unsigned_bound)

structure Scope.Canonical (cfg : NativeConfig) (texts : List String) : Prop where
  bytes : ∀ t ∈ texts, t.utf8ByteSize ≤ 2^20
  cap : 0 < cfg.cap.toNat ∧ cfg.cap.toNat ≤ 2^20
  deadline : 0 < cfg.deadline.toNat ∧ cfg.deadline.toNat ≤ 2^32

namespace Guarded

def usedMillis (ms : Nat) : UInt64 := UInt64.ofNat (min ms wordMax)

theorem usedMillis_exact (ms : Nat) : (usedMillis ms).toNat = min ms wordMax := by
  unfold usedMillis
  apply UInt64.toNat_ofNat_of_lt'
  exact Nat.lt_of_le_of_lt (Nat.min_le_right ..) (by decide)

def remaining (cfg : NativeConfig) (ms : Nat) : Option NativeConfig :=
  let used := usedMillis ms
  if cfg.deadline ≤ used then none else some {cfg with deadline := cfg.deadline - used}

theorem remaining_exact (cfg : NativeConfig) (ms : Nat) :
    remaining cfg ms = if cfg.deadline.toNat ≤ ms then none
      else some {cfg with deadline := cfg.deadline - UInt64.ofNat ms} := by
  have width := unsigned_bound cfg.deadline
  unfold remaining
  have comp : cfg.deadline ≤ usedMillis ms ↔ cfg.deadline.toNat ≤ ms := by
    rw [UInt64.le_iff_toNat_le, usedMillis_exact]
    omega
  simp only [comp]
  split
  · rfl
  · have enough : ms ≤ wordMax := by omega
    simp only [usedMillis, Nat.min_eq_left enough]

theorem remaining_none (cfg : NativeConfig) (ms : Nat) :
    remaining cfg ms = none ↔ cfg.deadline.toNat ≤ ms := by
  rw [remaining_exact]
  split <;> simp_all

theorem remaining_some {cfg worker : NativeConfig} {ms : Nat}
    (h : remaining cfg ms = some worker) :
    ms < cfg.deadline.toNat ∧ worker.deadline.toNat = cfg.deadline.toNat - ms ∧
    worker.cap = cfg.cap ∧ worker.policy = cfg.policy ∧ worker.ciExit = cfg.ciExit := by
  rw [remaining_exact] at h
  split at h
  · contradiction
  · rename_i ok
    have lt := Nat.lt_of_not_ge ok
    have m : (UInt64.ofNat ms).toNat = ms :=
      UInt64.toNat_ofNat_of_lt' (Nat.lt_trans lt cfg.deadline.toNat_lt_size)
    have le : UInt64.ofNat ms ≤ cfg.deadline := UInt64.le_iff_toNat_le.mpr (by omega)
    cases h
    refine ⟨lt, ?_, rfl, rfl, rfl⟩
    exact (UInt64.toNat_sub_of_le _ _ le).trans (by rw [m])

theorem worker_polls {cfg worker : NativeConfig} {ms : Nat}
    (h : remaining cfg ms = some worker) (elapsed : Nat) :
    0 < worker.deadline.toNat ∧
    (elapsed < worker.deadline.toNat ↔ ms + elapsed < cfg.deadline.toNat) ∧
    (worker.deadline.toNat ≤ elapsed ↔ cfg.deadline.toNat ≤ ms + elapsed) := by
  obtain ⟨a,b,_⟩ := remaining_some h
  omega

theorem submillisecond (cfg : NativeConfig) (ns : Nat)
    (partialMs : ns < 1000000) (positive : 0 < cfg.deadline.toNat) :
    remaining cfg (ns / 1000000) = some cfg := by
  rw [Nat.div_eq_of_lt partialMs, remaining_exact, ite_eq_right (by omega)]
  simp

end Guarded
end RegexRel.SourceMatch
