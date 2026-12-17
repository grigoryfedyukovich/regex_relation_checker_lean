module

public import RegexRel.RustQuickSortBranchOrder
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
# Recursive quicksort sortedness under successful scratch fit

Stage77 defined the source-shaped default quicksort evaluator and proved that it
preserves every input occurrence. Stage78 isolated the local branch-order
argument in `partitionStepOutput_sorted`. This stage instantiates that interface
with the concrete evaluator induction.

The sortedness theorem is intentionally conditional on `entries.length <=
scratchLength`. This is the source-success condition for the partition path. The
short-scratch branch in `fallbackEvalAux` represents an abort as identity, so an
unconditional sortedness theorem would be false. Strict child progress from the
Stage78 callback premise preserves scratch fit for every recursive call.
-/

namespace RegexRel.RustQuickSortRecursiveSorted

open RustQuickSortAncestorInvariant
open RustQuickSortRecursiveEval
open RustQuickSortBranchOrder

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

/-- Under the source scratch-fit condition and the propagated ancestor lower
bound, every fuel-indexed default quicksort evaluation is pairwise sorted by
key. -/
theorem fallbackEvalAux_sorted (key : T -> K) (policy : PivotRefPolicy T)
    (minimum scratchLength fuel : Nat) :
    forall ancestor entries,
      AncestorLowerBound key ancestor entries ->
      entries.length <= scratchLength ->
      (fallbackEvalAux key policy minimum scratchLength fuel ancestor entries).Pairwise
        (fun a b => key a <= key b) := by
  induction fuel with
  | zero =>
      intro ancestor entries lower hfit
      rw [fallbackEvalAux]
      by_cases hsmall : entries.length <= RustStableSmallSort.fallbackThreshold
      · simp only [if_pos hsmall]
        exact (RustStableSmallSort.fallbackModel_contract key entries).sorted
      · simp only [if_neg hsmall]
        exact (RustQuickSortFallback.fallbackFallbackModel_contract key minimum entries).sorted
  | succ fuel ih =>
      intro ancestor entries lower hfit
      by_cases hsmall : entries.length <= RustStableSmallSort.fallbackThreshold
      · rw [fallbackEvalAux]
        simp only [dif_pos hsmall]
        exact (RustStableSmallSort.fallbackModel_contract key entries).sorted
      · have hlarge : RustStableSmallSort.fallbackThreshold < entries.length := by
          omega
        let certificate := fallbackPartitionCertificate key scratchLength (Nat.succ fuel)
          ancestor entries hlarge (Nat.succ_pos fuel) hfit
        have hparentLength :
            certificate.front.length + 1 + certificate.back.length = entries.length := by
          have h := RustQuickSortControl.represented_length
            certificate.front certificate.pivot certificate.back
          rw [certificate.represented] at h
          exact h.symm
        have hcertificateLower : AncestorLowerBound key ancestor
            (RustQuickSortControl.represented
              certificate.front certificate.pivot certificate.back) := by
          rw [certificate.represented]
          exact lower
        have hstep := partitionStepOutput_sorted key policy
          (fun childAncestor childEntries =>
            fallbackEvalAux key policy minimum scratchLength fuel childAncestor childEntries)
          ancestor certificate.pivot certificate.front certificate.back
          (fun childAncestor childEntries =>
            fallbackEvalAux_perm key policy minimum scratchLength fuel
              childAncestor childEntries)
          (fun childAncestor childEntries childLower childLt => by
            have hchildFit : childEntries.length <= scratchLength := by
              omega
            exact ih childAncestor childEntries childLower hchildFit)
          hcertificateLower
        rw [fallbackEvalAux]
        simp only [dif_neg hsmall, dif_pos hfit]
        change (partitionStepOutput key policy
          (fun childAncestor childEntries =>
            fallbackEvalAux key policy minimum scratchLength fuel childAncestor childEntries)
          ancestor certificate.pivot certificate.front certificate.back).Pairwise
            (fun a b => key a <= key b)
        exact hstep

/-- The Stage49 top-level budget therefore produces a sorted output whenever
its stable-entry caller supplies enough scratch for the active slice. -/
theorem fallbackEval_sorted (key : T -> K) (policy : PivotRefPolicy T)
    (minimum scratchLength : Nat) (entries : List T)
    (hfit : entries.length <= scratchLength) :
    (fallbackEval key policy minimum scratchLength entries).Pairwise
      (fun a b => key a <= key b) := by
  unfold fallbackEval
  exact fallbackEvalAux_sorted key policy minimum scratchLength
    (RustQuickSortFallback.sourceLimit entries.length) none entries
    (ancestorLowerBound_none key entries) hfit

end RegexRel.RustQuickSortRecursiveSorted
