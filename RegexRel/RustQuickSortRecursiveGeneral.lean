module

public import RegexRel.RustQuickSortRecursiveCanonical
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
# Recursive quicksort general/Freeze specialization

Stage81 identifies the default recursive evaluator with the canonical Stage50
stable-sort specification.  The stable entry, however, uses the `Freeze`
general small-sort specialization: threshold 32, a 48-slot shared small-sort
minimum, and the corresponding eager fallback model.

This stage defines the matching source-shaped recursive evaluator.  The
partition recursion is exactly the Stage77 evaluator and therefore reuses the
same pivot certificates, ancestor invariant, strict child progress, branch
ordering and equal-key stability theorems.  Only the two leaf implementations
change:

* small states use `generalModel (keyLess key) smallElement`;
* exhausted-budget states use `generalFallbackModel key smallElement`.

The full contract is stated with both successful-call resource premises used by
the source path: the active slice fits scratch and the shared scratch has at
least `generalScratchLength = 48` slots.  The latter discharges the source
`len + 16` guard for every small recursive child.  Finally, Stage81 stable
output uniqueness identifies the general recursive result with `wholeModel`,
so both stable quicksort specializations now refine the same canonical output.
-/

namespace RegexRel.RustQuickSortRecursiveGeneral

open RustInsertionSort (keyLess)
open RustQuickSortAncestorInvariant
open RustQuickSortRecursiveEval
open RustQuickSortBranchOrder
open RustQuickSortRecursiveStable
open RustQuickSortRecursiveCanonical
open RustQuickSortWhole

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

/-- Concrete Stage50 partition certificate for a large positive-budget
`Freeze` state.  The only difference from the Stage77 certificate is the
source threshold 32. -/
noncomputable def generalPartitionCertificate (key : T -> K)
    (scratchLength limit : Nat) (ancestor : Option T) (entries : List T)
    (hlarge : RustStableSmallSort.generalThreshold < entries.length)
    (hlimit : 0 < limit) (hfit : entries.length <= scratchLength) :
    RustQuickSortWhole.PartitionCertificate key RustStableSmallSort.generalThreshold
      scratchLength limit ancestor entries :=
  Classical.choice (RustQuickSortWhole.partition_certificate key
    RustStableSmallSort.generalThreshold scratchLength limit ancestor entries
    (by simp [RustStableSmallSort.generalThreshold]) hlarge hlimit hfit)

/-- Source-shaped `Freeze` recursive evaluator.  As in Stage77, the short-
scratch branch is totalized as identity; the source-success theorems below
require full scratch fit and the 48-slot general-small-sort minimum. -/
noncomputable def generalEvalAux (key : T -> K) (smallElement : Bool)
    (policy : PivotRefPolicy T) (minimum scratchLength : Nat) :
    Nat -> Option T -> List T -> List T
  | 0, _ancestor, entries =>
      if entries.length <= RustStableSmallSort.generalThreshold then
        RustStableSmallSort.generalModel (keyLess key) smallElement entries
      else
        RustQuickSortFallback.generalFallbackModel key smallElement minimum entries
  | Nat.succ limit, ancestor, entries =>
      if hsmall : entries.length <= RustStableSmallSort.generalThreshold then
        RustStableSmallSort.generalModel (keyLess key) smallElement entries
      else if hfit : entries.length <= scratchLength then
        let certificate := generalPartitionCertificate key scratchLength (Nat.succ limit)
          ancestor entries (by omega) (Nat.succ_pos limit) hfit
        partitionStepOutput key policy
          (fun childAncestor childEntries =>
            generalEvalAux key smallElement policy minimum scratchLength limit
              childAncestor childEntries)
          ancestor certificate.pivot certificate.front certificate.back
      else
        entries

/-- The top-level general evaluator uses the exact Stage49 source budget and
starts without an ancestor pivot. -/
noncomputable def generalEval (key : T -> K) (smallElement : Bool)
    (policy : PivotRefPolicy T) (minimum scratchLength : Nat)
    (entries : List T) : List T :=
  generalEvalAux key smallElement policy minimum scratchLength
    (RustQuickSortFallback.sourceLimit entries.length) none entries

/-- The 48-slot general minimum discharges the source `len + 16` scratch guard
for every state admitted by the threshold-32 small-sort branch. -/
theorem general_small_source_safe (length scratchLength : Nat)
    (hsmall : length <= RustStableSmallSort.generalThreshold)
    (hscratch : RustStableSmallSort.generalScratchLength <= scratchLength) :
    length + 16 <= scratchLength :=
  RustStableSmallSort.quicksort_general_scratch_sufficient
    length scratchLength hsmall hscratch

/-- Every fuel-indexed general recursive evaluation preserves all input
occurrences, including the totalized short-scratch identity branch. -/
theorem generalEvalAux_perm (key : T -> K) (smallElement : Bool)
    (policy : PivotRefPolicy T) (minimum scratchLength fuel : Nat) :
    forall ancestor entries,
      (generalEvalAux key smallElement policy minimum scratchLength fuel
        ancestor entries).Perm entries := by
  induction fuel with
  | zero =>
      intro ancestor entries
      rw [generalEvalAux]
      by_cases hsmall : entries.length <= RustStableSmallSort.generalThreshold
      · simp only [if_pos hsmall]
        exact (RustStableSmallSort.generalModel_contract key smallElement entries).perm
      · simp only [if_neg hsmall]
        exact (RustQuickSortFallback.generalFallbackModel_contract
          key smallElement minimum entries).perm
  | succ fuel ih =>
      intro ancestor entries
      by_cases hsmall : entries.length <= RustStableSmallSort.generalThreshold
      · rw [generalEvalAux]
        simp only [dif_pos hsmall]
        exact (RustStableSmallSort.generalModel_contract key smallElement entries).perm
      · by_cases hfit : entries.length <= scratchLength
        · have hlarge : RustStableSmallSort.generalThreshold < entries.length := by
            omega
          let certificate := generalPartitionCertificate key scratchLength (Nat.succ fuel)
            ancestor entries hlarge (Nat.succ_pos fuel) hfit
          have hstep := partitionStepOutput_perm key policy
            (fun childAncestor childEntries =>
              generalEvalAux key smallElement policy minimum scratchLength fuel
                childAncestor childEntries)
            (fun childAncestor childEntries => ih childAncestor childEntries)
            ancestor certificate.pivot certificate.front certificate.back
          rw [certificate.represented] at hstep
          rw [generalEvalAux]
          simp only [dif_neg hsmall, dif_pos hfit]
          change (partitionStepOutput key policy
            (fun childAncestor childEntries =>
              generalEvalAux key smallElement policy minimum scratchLength fuel
                childAncestor childEntries)
            ancestor certificate.pivot certificate.front certificate.back).Perm entries
          exact hstep
        · rw [generalEvalAux]
          simp only [dif_neg hsmall, dif_neg hfit]
          exact List.Perm.refl entries

/-- Top-level occurrence preservation. -/
theorem generalEval_perm (key : T -> K) (smallElement : Bool)
    (policy : PivotRefPolicy T) (minimum scratchLength : Nat)
    (entries : List T) :
    (generalEval key smallElement policy minimum scratchLength entries).Perm entries := by
  unfold generalEval
  exact generalEvalAux_perm key smallElement policy minimum scratchLength
    (RustQuickSortFallback.sourceLimit entries.length) none entries

@[simp] theorem generalEval_length (key : T -> K) (smallElement : Bool)
    (policy : PivotRefPolicy T) (minimum scratchLength : Nat)
    (entries : List T) :
    (generalEval key smallElement policy minimum scratchLength entries).length = entries.length :=
  (generalEval_perm key smallElement policy minimum scratchLength entries).length_eq

/-- Under the propagated ancestor lower bound and successful scratch fit, the
general recursive evaluator is pairwise key-sorted.  The 48-slot premise is
carried explicitly because it is part of source success for every threshold-32
small-sort child. -/
theorem generalEvalAux_sorted (key : T -> K) (smallElement : Bool)
    (policy : PivotRefPolicy T) (minimum scratchLength fuel : Nat)
    (hscratch : RustStableSmallSort.generalScratchLength <= scratchLength) :
    forall ancestor entries,
      AncestorLowerBound key ancestor entries ->
      entries.length <= scratchLength ->
      (generalEvalAux key smallElement policy minimum scratchLength fuel
        ancestor entries).Pairwise (fun a b => key a <= key b) := by
  induction fuel with
  | zero =>
      intro ancestor entries lower hfit
      rw [generalEvalAux]
      by_cases hsmall : entries.length <= RustStableSmallSort.generalThreshold
      · have _hspace := general_small_source_safe entries.length scratchLength hsmall hscratch
        simp only [if_pos hsmall]
        exact (RustStableSmallSort.generalModel_contract key smallElement entries).sorted
      · simp only [if_neg hsmall]
        exact (RustQuickSortFallback.generalFallbackModel_contract
          key smallElement minimum entries).sorted
  | succ fuel ih =>
      intro ancestor entries lower hfit
      by_cases hsmall : entries.length <= RustStableSmallSort.generalThreshold
      · have _hspace := general_small_source_safe entries.length scratchLength hsmall hscratch
        rw [generalEvalAux]
        simp only [dif_pos hsmall]
        exact (RustStableSmallSort.generalModel_contract key smallElement entries).sorted
      · have hlarge : RustStableSmallSort.generalThreshold < entries.length := by
          omega
        let certificate := generalPartitionCertificate key scratchLength (Nat.succ fuel)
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
            generalEvalAux key smallElement policy minimum scratchLength fuel
              childAncestor childEntries)
          ancestor certificate.pivot certificate.front certificate.back
          (fun childAncestor childEntries =>
            generalEvalAux_perm key smallElement policy minimum scratchLength fuel
              childAncestor childEntries)
          (fun childAncestor childEntries childLower childLt => by
            have hchildFit : childEntries.length <= scratchLength := by
              omega
            exact ih childAncestor childEntries childLower hchildFit)
          hcertificateLower
        rw [generalEvalAux]
        simp only [dif_neg hsmall, dif_pos hfit]
        change (partitionStepOutput key policy
          (fun childAncestor childEntries =>
            generalEvalAux key smallElement policy minimum scratchLength fuel
              childAncestor childEntries)
          ancestor certificate.pivot certificate.front certificate.back).Pairwise
            (fun a b => key a <= key b)
        exact hstep

/-- Top-level sortedness under the complete successful general-call workspace
premises. -/
theorem generalEval_sorted (key : T -> K) (smallElement : Bool)
    (policy : PivotRefPolicy T) (minimum scratchLength : Nat)
    (entries : List T)
    (hscratch : RustStableSmallSort.generalScratchLength <= scratchLength)
    (hfit : entries.length <= scratchLength) :
    (generalEval key smallElement policy minimum scratchLength entries).Pairwise
      (fun a b => key a <= key b) := by
  unfold generalEval
  exact generalEvalAux_sorted key smallElement policy minimum scratchLength
    (RustQuickSortFallback.sourceLimit entries.length) hscratch none entries
    (ancestorLowerBound_none key entries) hfit

/-- Equal-key occurrence order is preserved for every fuel value.  As in
Stage80, this theorem is unconditional because the totalized abort branch is
identity. -/
theorem generalEvalAux_filter_key (key : T -> K) (smallElement : Bool)
    (policy : PivotRefPolicy T) (minimum scratchLength fuel : Nat) :
    forall ancestor entries wanted,
      (generalEvalAux key smallElement policy minimum scratchLength fuel
        ancestor entries).filter (fun x => decide (key x = wanted)) =
      entries.filter (fun x => decide (key x = wanted)) := by
  induction fuel with
  | zero =>
      intro ancestor entries wanted
      rw [generalEvalAux]
      by_cases hsmall : entries.length <= RustStableSmallSort.generalThreshold
      · simp only [if_pos hsmall]
        exact (RustStableSmallSort.generalModel_contract key smallElement entries).stable wanted
      · simp only [if_neg hsmall]
        exact (RustQuickSortFallback.generalFallbackModel_contract
          key smallElement minimum entries).stable wanted
  | succ fuel ih =>
      intro ancestor entries wanted
      by_cases hsmall : entries.length <= RustStableSmallSort.generalThreshold
      · rw [generalEvalAux]
        simp only [dif_pos hsmall]
        exact (RustStableSmallSort.generalModel_contract key smallElement entries).stable wanted
      · by_cases hfit : entries.length <= scratchLength
        · have hlarge : RustStableSmallSort.generalThreshold < entries.length := by
            omega
          let certificate := generalPartitionCertificate key scratchLength (Nat.succ fuel)
            ancestor entries hlarge (Nat.succ_pos fuel) hfit
          have hstep := partitionStepOutput_filter_key key policy
            (fun childAncestor childEntries =>
              generalEvalAux key smallElement policy minimum scratchLength fuel
                childAncestor childEntries)
            (fun childAncestor childEntries childWanted =>
              ih childAncestor childEntries childWanted)
            ancestor certificate.pivot certificate.front certificate.back wanted
          rw [certificate.represented] at hstep
          rw [generalEvalAux]
          simp only [dif_neg hsmall, dif_pos hfit]
          change (partitionStepOutput key policy
            (fun childAncestor childEntries =>
              generalEvalAux key smallElement policy minimum scratchLength fuel
                childAncestor childEntries)
            ancestor certificate.pivot certificate.front certificate.back).filter
              (fun x => decide (key x = wanted)) =
            entries.filter (fun x => decide (key x = wanted))
          exact hstep
        · rw [generalEvalAux]
          simp only [dif_neg hsmall, dif_neg hfit]

/-- Top-level equal-key subsequence preservation. -/
theorem generalEval_filter_key (key : T -> K) (smallElement : Bool)
    (policy : PivotRefPolicy T) (minimum scratchLength : Nat)
    (entries : List T) (wanted : K) :
    (generalEval key smallElement policy minimum scratchLength entries).filter
        (fun x => decide (key x = wanted)) =
      entries.filter (fun x => decide (key x = wanted)) := by
  unfold generalEval
  exact generalEvalAux_filter_key key smallElement policy minimum scratchLength
    (RustQuickSortFallback.sourceLimit entries.length) none entries wanted

/-- Complete stable sorting contract for a successful auxiliary `Freeze`
quicksort state. -/
theorem generalEvalAux_contract (key : T -> K) (smallElement : Bool)
    (policy : PivotRefPolicy T) (minimum scratchLength fuel : Nat)
    (ancestor : Option T) (entries : List T)
    (hscratch : RustStableSmallSort.generalScratchLength <= scratchLength)
    (lower : AncestorLowerBound key ancestor entries)
    (hfit : entries.length <= scratchLength) :
    RustStableSmallSort.StableContract key entries
      (generalEvalAux key smallElement policy minimum scratchLength fuel
        ancestor entries) := by
  refine ⟨generalEvalAux_perm key smallElement policy minimum scratchLength fuel
      ancestor entries,
    generalEvalAux_sorted key smallElement policy minimum scratchLength fuel hscratch
      ancestor entries lower hfit,
    ?_⟩
  intro wanted
  exact generalEvalAux_filter_key key smallElement policy minimum scratchLength fuel
    ancestor entries wanted

/-- Complete top-level `Freeze` contract under the entry path's 48-slot minimum
and active-slice scratch fit. -/
theorem generalEval_contract (key : T -> K) (smallElement : Bool)
    (policy : PivotRefPolicy T) (minimum scratchLength : Nat)
    (entries : List T)
    (hscratch : RustStableSmallSort.generalScratchLength <= scratchLength)
    (hfit : entries.length <= scratchLength) :
    RustStableSmallSort.StableContract key entries
      (generalEval key smallElement policy minimum scratchLength entries) := by
  refine ⟨generalEval_perm key smallElement policy minimum scratchLength entries,
    generalEval_sorted key smallElement policy minimum scratchLength entries hscratch hfit,
    ?_⟩
  intro wanted
  exact generalEval_filter_key key smallElement policy minimum scratchLength entries wanted

/-- Every successful auxiliary `Freeze` recursive state computes the canonical
Stage50 stable result. -/
theorem generalEvalAux_eq_wholeModel (key : T -> K) (smallElement : Bool)
    (policy : PivotRefPolicy T) (minimum scratchLength fuel : Nat)
    (ancestor : Option T) (entries : List T)
    (hscratch : RustStableSmallSort.generalScratchLength <= scratchLength)
    (lower : AncestorLowerBound key ancestor entries)
    (hfit : entries.length <= scratchLength) :
    generalEvalAux key smallElement policy minimum scratchLength fuel ancestor entries =
      wholeModel key entries := by
  exact stableContract_output_unique key entries
    (generalEvalAux key smallElement policy minimum scratchLength fuel ancestor entries)
    (wholeModel key entries)
    (generalEvalAux_contract key smallElement policy minimum scratchLength fuel
      ancestor entries hscratch lower hfit)
    (wholeModel_contract key entries)

/-- The top-level general/`Freeze` evaluator therefore refines the same
canonical output as the default recursive specialization. -/
theorem generalEval_eq_wholeModel (key : T -> K) (smallElement : Bool)
    (policy : PivotRefPolicy T) (minimum scratchLength : Nat)
    (entries : List T)
    (hscratch : RustStableSmallSort.generalScratchLength <= scratchLength)
    (hfit : entries.length <= scratchLength) :
    generalEval key smallElement policy minimum scratchLength entries =
      wholeModel key entries := by
  exact stableContract_output_unique key entries
    (generalEval key smallElement policy minimum scratchLength entries)
    (wholeModel key entries)
    (generalEval_contract key smallElement policy minimum scratchLength entries
      hscratch hfit)
    (wholeModel_contract key entries)

/-- On successful calls, the two recursive stable-quicksort specializations are
extensionally identical even though their leaf implementations and thresholds
differ. -/
theorem generalEval_eq_fallbackEval (key : T -> K) (smallElement : Bool)
    (policy : PivotRefPolicy T) (minimum scratchLength : Nat)
    (entries : List T)
    (hscratch : RustStableSmallSort.generalScratchLength <= scratchLength)
    (hfit : entries.length <= scratchLength) :
    generalEval key smallElement policy minimum scratchLength entries =
      fallbackEval key policy minimum scratchLength entries := by
  rw [generalEval_eq_wholeModel key smallElement policy minimum scratchLength entries
      hscratch hfit,
    fallbackEval_eq_wholeModel key policy minimum scratchLength entries hfit]

end RegexRel.RustQuickSortRecursiveGeneral
