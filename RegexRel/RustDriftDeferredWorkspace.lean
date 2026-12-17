module

public import RegexRel.RustStableEntryWorkspace

@[expose] public section

/-!
# Workspace for newly created unsorted driftsort runs

The exact source approximation used after 4096 elements is bounded by
the ceiling-half allocation. A newly created unsorted run can only be a
non-eager fallback, so the whole run fits in scratch.
-/

namespace RegexRel.RustDriftDeferredWorkspace

open RustDriftDriver RustDriftCreateRun RustDriftOuter RustStableSmallSort

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

theorem sqrtApprox_le_half (length : Nat) (large : 8 ≤ length) :
    sqrtApprox length ≤ length - length / 2 := by
  let odd := length ||| 1
  let ilog := Nat.log2 odd
  let shift := (ilog + 1) / 2
  have hlower : length ≤ odd := Nat.left_le_or
  have hdiv : odd / 2 = length / 2 := by simp [odd, Nat.or_div_two]
  have hlog : 3 ≤ ilog := (Nat.le_log2 (by omega : odd ≠ 0)).mpr (by omega)
  have hs : 1 ≤ shift := by dsimp [shift]; omega
  have hs' : shift + 1 ≤ ilog := by dsimp [shift]; omega
  have hpowLower : 2 ≤ 2 ^ shift := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hs
  have hpowUpper : 2 ^ shift * 2 ≤ 2 ^ ilog := by
    rw [← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) hs'
  have hlogBound : 2 ^ ilog ≤ odd := Nat.log2_self_le (by omega)
  have hquotient : length / 2 ^ shift ≤ length / 2 :=
    Nat.div_le_div_left hpowLower (by decide)
  change (2 ^ shift + length / 2 ^ shift) / 2 ≤ length - length / 2
  omega

theorem minGoodRunLen_le_half (length : Nat) :
    minGoodRunLen length ≤ length - length / 2 := by
  by_cases short : length ≤ minSqrtRunLen * minSqrtRunLen
  · rw [minGoodRunLen_small length short]
    exact Nat.min_le_left _ _
  · rw [minGoodRunLen_large length short]
    exact sqrtApprox_le_half length (by simp [minSqrtRunLen] at short; omega)

private theorem fallback_unsorted_length (smallSort : List T → List T) (minimum threshold : Nat)
    (eager : Bool) (entries : List T) (events : List (RustRunDetection.Event T))
    (unsorted : (fallback smallSort minimum threshold eager entries events).sorted = false) :
    (fallback smallSort minimum threshold eager entries events).length ≤ minimum := by
  cases eager <;> simp_all [fallback]

theorem create_unsorted_length (less : T → T → Bool) (smallSort : List T → List T)
    (minimum threshold : Nat) (eager : Bool) (entries : List T)
    (unsorted : (create less smallSort minimum threshold eager entries).sorted = false) :
    (create less smallSort minimum threshold eager entries).length ≤ minimum := by
  by_cases scan : minimum ≤ entries.length
  · by_cases kept : minimum ≤ (RustRunDetection.detect less entries).length
    · rw [create_existing less smallSort minimum threshold eager entries scan kept] at unsorted
      contradiction
    · rw [create_scan_rejected less smallSort minimum threshold eager entries scan
        (Nat.lt_of_not_ge kept)] at unsorted ⊢
      exact fallback_unsorted_length smallSort minimum threshold eager entries _ unsorted
  · rw [create_scan_skipped less smallSort minimum threshold eager entries
      (Nat.lt_of_not_ge scan)] at unsorted ⊢
    exact fallback_unsorted_length smallSort minimum threshold eager entries _ unsorted

theorem created_tree_unsorted_fits (key : T → K) (smallElement eager : Bool)
    (wholeLength scratchLength : Nat) (remaining : List T)
    (space : wholeLength - wholeLength / 2 ≤ scratchLength)
    (unsorted : ((createRunTree key smallElement wholeLength eager remaining).eval key scratchLength).sorted = false) :
    (createRunTree key smallElement wholeLength eager remaining).source.length ≤ scratchLength := by
  let result := create (RustInsertionSort.keyLess key)
    (generalModel (RustInsertionSort.keyLess key) smallElement)
    (minGoodRunLen wholeLength) generalThreshold eager remaining
  change result.sorted = false at unsorted
  change (remaining.take result.length).length ≤ scratchLength
  have hsize := create_unsorted_length _ _ _ _ _ _ unsorted
  rw [List.length_take]
  exact le_trans (Nat.min_le_left _ _)
    (le_trans hsize (le_trans (minGoodRunLen_le_half wholeLength) space))

end RegexRel.RustDriftDeferredWorkspace
