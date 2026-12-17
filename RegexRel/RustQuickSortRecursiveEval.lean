module

public import RegexRel.RustQuickSortChildProgress

@[expose] public section

/-!
# Source-shaped recursive quicksort evaluator

Stage76 proved that every concrete quicksort child is strictly smaller in the
source state measure.  This stage uses the source's own one-unit partition
budget as a structural recursion argument and constructs the first recursively
computed whole-slice output.

The evaluator preserves the source branch layout:

* an ancestor hit, or an ordinary partition with empty left class, performs the
  equal partition, leaves its completed left/equal prefix in place, and recurses
  only on the suffix;
* an ordinary split recursively sorts the right class first (source execution
  order), then the left class, and returns the left result followed by the right
  result;
* small states use the proved stable small-sort model and exhausted-budget
  states use the proved eager fallback model.

The source has two logical forms of `pivot_ref` for the recursive right call.
`PivotRefPolicy` keeps that choice explicit while requiring exactly the
compatibility invariant proved in Stage75.  Both concrete policies are exposed.

This stage proves the first whole-output contract: the recursive evaluator is a
permutation of its input.  Sortedness and equal-key stability are the next
obligations before replacing Stage50's canonical `wholeModel` bridge.
-/

namespace RegexRel.RustQuickSortRecursiveEval

open RustInsertionSort (keyLess)
open RustStableSmallSort (StableContract)
open RustQuickSortChildInvariant

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

/-- Reordering four list blocks around a pivot when the pivot belongs to the
left class. -/
theorem leftPivotBlocks_perm (a b c d : List T) (pivot : T) :
    (a ++ [pivot] ++ c ++ b ++ d).Perm ((a ++ b) ++ pivot :: (c ++ d)) := by
  have hleft :
      a ++ [pivot] ++ c ++ b ++ d =
        a ++ ((pivot :: c) ++ (b ++ d)) := by
    simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
  have hright :
      (a ++ b) ++ pivot :: (c ++ d) =
        a ++ (b ++ ((pivot :: c) ++ d)) := by
    simp only [List.append_assoc, List.cons_append]
  rw [hleft, hright]
  exact (List.perm_append_comm_assoc (pivot :: c) b d).append_left a

/-- Reordering four list blocks around a pivot when the pivot belongs to the
right class. -/
theorem rightPivotBlocks_perm (a b c d : List T) (pivot : T) :
    (a ++ c ++ b ++ [pivot] ++ d).Perm ((a ++ b) ++ pivot :: (c ++ d)) := by
  have h1 := (List.perm_append_comm_assoc c b ([pivot] ++ d)).append_left a
  have h2 := (List.perm_append_comm_assoc c [pivot] d).append_left (a ++ b)
  have h1' :
      (a ++ c ++ b ++ [pivot] ++ d).Perm
        (a ++ b ++ c ++ [pivot] ++ d) := by
    simpa only [List.append_assoc] using h1
  have h2' :
      (a ++ b ++ c ++ [pivot] ++ d).Perm
        ((a ++ b) ++ pivot :: (c ++ d)) := by
    simpa only [List.append_assoc, List.singleton_append] using h2
  exact h1'.trans h2'

/-- A successful stable partition contains exactly the represented source
occurrences.  This is the permutation fact needed to replace each recursively
sorted child back into its partition class. -/
theorem partition_output_perm_represented (less : T → T → Bool) (pivot : T)
    (pivotGoesLeft : Bool) (front back : List T) :
    (RustStablePartition.partition less pivot pivotGoesLeft front back).output.Perm
      (RustQuickSortControl.represented front pivot back) := by
  have hfront := List.filter_append_perm (fun value => less value pivot) front
  have hback := List.filter_append_perm (fun value => less value pivot) back
  have hfilters :
      ((front.filter (fun value => less value pivot) ++
          front.filter (fun value => !less value pivot)) ++
        pivot ::
          (back.filter (fun value => less value pivot) ++
            back.filter (fun value => !less value pivot))).Perm
        (front ++ pivot :: back) :=
    hfront.append_cons pivot hback
  cases pivotGoesLeft with
  | false =>
      have hblocks := rightPivotBlocks_perm
        (front.filter (fun value => less value pivot))
        (front.filter (fun value => !less value pivot))
        (back.filter (fun value => less value pivot))
        (back.filter (fun value => !less value pivot)) pivot
      simpa [RustStablePartition.partition_output,
        RustStablePartition.partition_left, RustStablePartition.partition_right,
        RustQuickSortControl.represented, List.append_assoc] using hblocks.trans hfilters
  | true =>
      have hblocks := leftPivotBlocks_perm
        (front.filter (fun value => less value pivot))
        (front.filter (fun value => !less value pivot))
        (back.filter (fun value => less value pivot))
        (back.filter (fun value => !less value pivot)) pivot
      simpa [RustStablePartition.partition_output,
        RustStablePartition.partition_left, RustStablePartition.partition_right,
        RustQuickSortControl.represented, List.append_assoc] using hblocks.trans hfilters

/-- The two source-compatible choices for the recursive right child's reusable
pivot reference. -/
structure PivotRefPolicy (T : Type u) where
  rightAncestor : T → Option T
  compatible : ∀ pivot, PivotRefCompatible pivot (rightAncestor pivot)

/-- Direct interior-mutability source case: no reusable pivot reference. -/
def directPivotRefPolicy : PivotRefPolicy T where
  rightAncestor := fun _ => none
  compatible := fun _ => Or.inl rfl

/-- Temporary copied-pivot source case: the current pivot is reusable by the
right recursive call. -/
def copiedPivotRefPolicy : PivotRefPolicy T where
  rightAncestor := some
  compatible := fun _ => Or.inr rfl

/-- One source-shaped partition continuation, parameterized by the recursive
call used for smaller states.  In the split case the right recursive result is
bound first, matching source execution order, even though the returned memory
layout is left followed by right. -/
def partitionStepOutput (key : T → K) (policy : PivotRefPolicy T)
    (recurse : Option T → List T → List T) (ancestor : Option T)
    (pivot : T) (front back : List T) : List T :=
  if RustQuickSortControl.ancestorRequestsEqual (keyLess key) ancestor pivot = true then
    let equalPart := RustStablePartition.partition
      (RustQuickSortControl.equalLess (keyLess key)) pivot true front back
    equalPart.left ++ recurse none equalPart.right
  else
    let ordinary := RustStablePartition.partition (keyLess key) pivot false front back
    if ordinary.numLeft = 0 then
      let equalPart := RustStablePartition.partition
        (RustQuickSortControl.equalLess (keyLess key)) pivot true front back
      equalPart.left ++ recurse none equalPart.right
    else
      let sortedRight := recurse (policy.rightAncestor pivot) ordinary.right
      let sortedLeft := recurse ancestor ordinary.left
      sortedLeft ++ sortedRight

/-- If every recursive child call preserves occurrences, then one complete
source partition continuation also preserves all parent occurrences. -/
theorem partitionStepOutput_perm (key : T → K) (policy : PivotRefPolicy T)
    (recurse : Option T → List T → List T)
    (hrecurse : ∀ childAncestor childEntries,
      (recurse childAncestor childEntries).Perm childEntries)
    (ancestor : Option T) (pivot : T) (front back : List T) :
    (partitionStepOutput key policy recurse ancestor pivot front back).Perm
      (RustQuickSortControl.represented front pivot back) := by
  by_cases ha : RustQuickSortControl.ancestorRequestsEqual (keyLess key)
      ancestor pivot = true
  · simp only [partitionStepOutput, ha, ite_true]
    have hrec := hrecurse none
      (RustStablePartition.partition
        (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).right
    have hpart := partition_output_perm_represented
      (RustQuickSortControl.equalLess (keyLess key)) pivot true front back
    exact ((List.Perm.refl _).append hrec).trans (by
      simpa only [RustStablePartition.partition_output] using hpart)
  · have haf : RustQuickSortControl.ancestorRequestsEqual (keyLess key)
        ancestor pivot = false := by
      cases h : RustQuickSortControl.ancestorRequestsEqual (keyLess key) ancestor pivot <;>
        simp_all
    by_cases hz : (RustStablePartition.partition
        (keyLess key) pivot false front back).numLeft = 0
    · simp only [partitionStepOutput, haf, ite_false, hz, ite_true]
      have hrec := hrecurse none
        (RustStablePartition.partition
          (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).right
      have hpart := partition_output_perm_represented
        (RustQuickSortControl.equalLess (keyLess key)) pivot true front back
      exact ((List.Perm.refl _).append hrec).trans (by
        simpa only [RustStablePartition.partition_output] using hpart)
    · simp only [partitionStepOutput, haf, ite_false, hz]
      have hright := hrecurse (policy.rightAncestor pivot)
        (RustStablePartition.partition (keyLess key) pivot false front back).right
      have hleft := hrecurse ancestor
        (RustStablePartition.partition (keyLess key) pivot false front back).left
      have hpart := partition_output_perm_represented
        (keyLess key) pivot false front back
      exact (hleft.append hright).trans (by
        simpa only [RustStablePartition.partition_output] using hpart)

/-- A concrete Stage50 certificate chosen for a large positive-budget default
specialization state.  The choice is proof-irrelevant and its represented-slice
field binds the selected pivot decomposition back to the exact input list. -/
noncomputable def fallbackPartitionCertificate (key : T → K)
    (scratchLength limit : Nat) (ancestor : Option T) (entries : List T)
    (hlarge : RustStableSmallSort.fallbackThreshold < entries.length)
    (hlimit : 0 < limit) (hfit : entries.length ≤ scratchLength) :
    RustQuickSortWhole.PartitionCertificate key RustStableSmallSort.fallbackThreshold
      scratchLength limit ancestor entries :=
  Classical.choice (RustQuickSortWhole.partition_certificate key
    RustStableSmallSort.fallbackThreshold scratchLength limit ancestor entries
    (by simp [RustStableSmallSort.fallbackThreshold]) hlarge hlimit hfit)

/-- Source-shaped default-specialization evaluator.  Structural recursion is on
exactly the budget that the source decrements once on every partition step.
The short-scratch branch is represented as identity because it is an abort path;
successful stable-entry callers establish scratch fit before using this result. -/
noncomputable def fallbackEvalAux (key : T → K) (policy : PivotRefPolicy T)
    (minimum scratchLength : Nat) : Nat → Option T → List T → List T
  | 0, _ancestor, entries =>
      if entries.length ≤ RustStableSmallSort.fallbackThreshold then
        RustStableSmallSort.fallbackModel key entries
      else
        RustQuickSortFallback.fallbackFallbackModel key minimum entries
  | Nat.succ limit, ancestor, entries =>
      if hsmall : entries.length ≤ RustStableSmallSort.fallbackThreshold then
        RustStableSmallSort.fallbackModel key entries
      else if hfit : entries.length ≤ scratchLength then
        let certificate := fallbackPartitionCertificate key scratchLength (Nat.succ limit)
          ancestor entries (by omega) (Nat.succ_pos limit) hfit
        partitionStepOutput key policy
          (fun childAncestor childEntries =>
            fallbackEvalAux key policy minimum scratchLength limit childAncestor childEntries)
          ancestor certificate.pivot certificate.front certificate.back
      else
        entries

/-- The recursively computed source-shaped output preserves every input
occurrence.  This is the first whole-evaluator correctness contract. -/
theorem fallbackEvalAux_perm (key : T → K) (policy : PivotRefPolicy T)
    (minimum scratchLength fuel : Nat) :
    ∀ ancestor entries,
      (fallbackEvalAux key policy minimum scratchLength fuel ancestor entries).Perm entries := by
  induction fuel with
  | zero =>
      intro ancestor entries
      rw [fallbackEvalAux]
      by_cases hsmall : entries.length ≤ RustStableSmallSort.fallbackThreshold
      · simp only [if_pos hsmall]
        exact (RustStableSmallSort.fallbackModel_contract key entries).perm
      · simp only [if_neg hsmall]
        exact (RustQuickSortFallback.fallbackFallbackModel_contract key minimum entries).perm
  | succ fuel ih =>
      intro ancestor entries
      by_cases hsmall : entries.length ≤ RustStableSmallSort.fallbackThreshold
      · rw [fallbackEvalAux]
        simp only [dif_pos hsmall]
        exact (RustStableSmallSort.fallbackModel_contract key entries).perm
      · by_cases hfit : entries.length ≤ scratchLength
        · have hlarge : RustStableSmallSort.fallbackThreshold < entries.length := by
            omega
          let certificate := fallbackPartitionCertificate key scratchLength (Nat.succ fuel)
            ancestor entries hlarge (Nat.succ_pos fuel) hfit
          have hstep := partitionStepOutput_perm key policy
            (fun childAncestor childEntries =>
              fallbackEvalAux key policy minimum scratchLength fuel childAncestor childEntries)
            (fun childAncestor childEntries => ih childAncestor childEntries)
            ancestor certificate.pivot certificate.front certificate.back
          rw [certificate.represented] at hstep
          rw [fallbackEvalAux]
          simp only [dif_neg hsmall, dif_pos hfit]
          change (partitionStepOutput key policy
            (fun childAncestor childEntries =>
              fallbackEvalAux key policy minimum scratchLength fuel childAncestor childEntries)
            ancestor certificate.pivot certificate.front certificate.back).Perm entries
          exact hstep
        · rw [fallbackEvalAux]
          simp only [dif_neg hsmall, dif_neg hfit]
          exact List.Perm.refl entries

/-- Top-level source budget from Stage49, with the source's initial absent
ancestor. -/
noncomputable def fallbackEval (key : T → K) (policy : PivotRefPolicy T)
    (minimum scratchLength : Nat) (entries : List T) : List T :=
  fallbackEvalAux key policy minimum scratchLength
    (RustQuickSortFallback.sourceLimit entries.length) none entries

/-- The top-level recursively computed output is a permutation of the input. -/
theorem fallbackEval_perm (key : T → K) (policy : PivotRefPolicy T)
    (minimum scratchLength : Nat) (entries : List T) :
    (fallbackEval key policy minimum scratchLength entries).Perm entries := by
  exact fallbackEvalAux_perm key policy minimum scratchLength
    (RustQuickSortFallback.sourceLimit entries.length) none entries

@[simp] theorem fallbackEval_length (key : T → K) (policy : PivotRefPolicy T)
    (minimum scratchLength : Nat) (entries : List T) :
    (fallbackEval key policy minimum scratchLength entries).length = entries.length :=
  (fallbackEval_perm key policy minimum scratchLength entries).length_eq

end RegexRel.RustQuickSortRecursiveEval
