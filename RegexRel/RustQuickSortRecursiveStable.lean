module

public import RegexRel.RustQuickSortRecursiveSorted

@[expose] public section

/-!
# Recursive quicksort equal-key stability and full stable contract

Stage77 proved that the source-shaped recursive evaluator preserves every input
occurrence. Stage79 proved pairwise key sortedness on successful scratch-fit
calls. This stage proves the remaining stable-sort obligation: for every key,
the recursively computed output preserves the exact subsequence of occurrences
with that key.

The stability theorem itself is unconditional. The short-scratch source abort is
modeled by identity in `fallbackEvalAux`, and identity preserves every equal-key
subsequence. The scratch-fit premise appears only when the three established
properties are assembled into `StableContract`, because sortedness is the only
field that requires successful scratch fit.
-/

namespace RegexRel.RustQuickSortRecursiveStable

open RustInsertionSort (keyLess)
open RustQuickSortAncestorInvariant
open RustQuickSortRecursiveEval
open RustQuickSortRecursiveSorted

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

/-- Filtering by a key-dependent Boolean predicate and then selecting one exact
key either keeps the complete equal-key subsequence or removes it entirely,
depending only on the predicate value at that key. -/
theorem filter_key_after_key_filter (key : T -> K) (wanted : K)
    (pred : K -> Bool) (entries : List T) :
    (entries.filter (fun x => pred (key x))).filter
        (fun x => decide (key x = wanted)) =
      if pred wanted then
        entries.filter (fun x => decide (key x = wanted))
      else
        [] := by
  rw [List.filter_filter]
  cases hp : pred wanted with
  | false =>
      have hfun :
          (fun x => decide (key x = wanted) && pred (key x)) =
            (fun _ : T => false) := by
        funext x
        by_cases hx : key x = wanted
        · simp [hx, hp]
        · simp [hx]
      rw [hfun]
      simp [hp]
  | true =>
      have hfun :
          (fun x => decide (key x = wanted) && pred (key x)) =
            (fun x => decide (key x = wanted)) := by
        funext x
        by_cases hx : key x = wanted
        · simp [hx, hp]
        · simp [hx]
      rw [hfun]
      simp [hp]

/-- The ordinary `< pivot` stable partition preserves the exact occurrence
subsequence of every key when its two output classes are concatenated. -/
theorem ordinary_partition_output_filter_key (key : T -> K) (wanted : K)
    (pivot : T) (front back : List T) :
    (RustStablePartition.partition (keyLess key) pivot false front back).output.filter
        (fun x => decide (key x = wanted)) =
      (RustQuickSortControl.represented front pivot back).filter
        (fun x => decide (key x = wanted)) := by
  have hleftFront :
      (front.filter (fun value => keyLess key value pivot)).filter
          (fun x => decide (key x = wanted)) =
        if decide (wanted < key pivot) then
          front.filter (fun x => decide (key x = wanted))
        else
          [] := by
    simpa [keyLess] using
      (filter_key_after_key_filter key wanted
        (fun k => decide (k < key pivot)) front)
  have hleftBack :
      (back.filter (fun value => keyLess key value pivot)).filter
          (fun x => decide (key x = wanted)) =
        if decide (wanted < key pivot) then
          back.filter (fun x => decide (key x = wanted))
        else
          [] := by
    simpa [keyLess] using
      (filter_key_after_key_filter key wanted
        (fun k => decide (k < key pivot)) back)
  have hrightFront :
      (front.filter (fun value => !(keyLess key value pivot))).filter
          (fun x => decide (key x = wanted)) =
        if !(decide (wanted < key pivot)) then
          front.filter (fun x => decide (key x = wanted))
        else
          [] := by
    simpa [keyLess] using
      (filter_key_after_key_filter key wanted
        (fun k => !(decide (k < key pivot))) front)
  have hrightBack :
      (back.filter (fun value => !(keyLess key value pivot))).filter
          (fun x => decide (key x = wanted)) =
        if !(decide (wanted < key pivot)) then
          back.filter (fun x => decide (key x = wanted))
        else
          [] := by
    simpa [keyLess] using
      (filter_key_after_key_filter key wanted
        (fun k => !(decide (k < key pivot))) back)
  rw [RustStablePartition.partition_output,
    RustStablePartition.partition_left,
    RustStablePartition.partition_right]
  simp only [List.filter_append]
  rw [hleftFront, hleftBack, hrightFront, hrightBack]
  by_cases hlt : wanted < key pivot
  · have hne : key pivot ≠ wanted := by
      intro heq
      rw [heq] at hlt
      exact (lt_irrefl wanted hlt)
    simp [hlt, hne, RustQuickSortControl.represented, List.filter_append,
      List.append_assoc]
  · by_cases heq : key pivot = wanted
    · simp [hlt, heq, RustQuickSortControl.represented, List.filter_append,
        List.append_assoc]
    · simp [hlt, heq, RustQuickSortControl.represented, List.filter_append,
        List.append_assoc]

/-- The source equal-class partition likewise preserves every exact equal-key
subsequence when its completed prefix and continuing suffix are concatenated. -/
theorem equal_partition_output_filter_key (key : T -> K) (wanted : K)
    (pivot : T) (front back : List T) :
    (RustStablePartition.partition
        (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).output.filter
        (fun x => decide (key x = wanted)) =
      (RustQuickSortControl.represented front pivot back).filter
        (fun x => decide (key x = wanted)) := by
  have hleftFront :
      (front.filter (fun value =>
        RustQuickSortControl.equalLess (keyLess key) value pivot)).filter
          (fun x => decide (key x = wanted)) =
        if !(decide (key pivot < wanted)) then
          front.filter (fun x => decide (key x = wanted))
        else
          [] := by
    simpa [RustQuickSortControl.equalLess, keyLess] using
      (filter_key_after_key_filter key wanted
        (fun k => !(decide (key pivot < k))) front)
  have hleftBack :
      (back.filter (fun value =>
        RustQuickSortControl.equalLess (keyLess key) value pivot)).filter
          (fun x => decide (key x = wanted)) =
        if !(decide (key pivot < wanted)) then
          back.filter (fun x => decide (key x = wanted))
        else
          [] := by
    simpa [RustQuickSortControl.equalLess, keyLess] using
      (filter_key_after_key_filter key wanted
        (fun k => !(decide (key pivot < k))) back)
  have hrightFront :
      (front.filter (fun value =>
        !(RustQuickSortControl.equalLess (keyLess key) value pivot))).filter
          (fun x => decide (key x = wanted)) =
        if decide (key pivot < wanted) then
          front.filter (fun x => decide (key x = wanted))
        else
          [] := by
    simpa [RustQuickSortControl.equalLess, keyLess] using
      (filter_key_after_key_filter key wanted
        (fun k => decide (key pivot < k)) front)
  have hrightBack :
      (back.filter (fun value =>
        !(RustQuickSortControl.equalLess (keyLess key) value pivot))).filter
          (fun x => decide (key x = wanted)) =
        if decide (key pivot < wanted) then
          back.filter (fun x => decide (key x = wanted))
        else
          [] := by
    simpa [RustQuickSortControl.equalLess, keyLess] using
      (filter_key_after_key_filter key wanted
        (fun k => decide (key pivot < k)) back)
  rw [RustStablePartition.partition_output,
    RustStablePartition.partition_left,
    RustStablePartition.partition_right]
  simp only [List.filter_append]
  rw [hleftFront, hleftBack, hrightFront, hrightBack]
  by_cases hlt : key pivot < wanted
  · have hne : key pivot ≠ wanted := by
      intro heq
      rw [heq] at hlt
      exact (lt_irrefl wanted hlt)
    simp [hlt, hne, RustQuickSortControl.represented, List.filter_append,
      List.append_assoc]
  · by_cases heq : key pivot = wanted
    · simp [hlt, heq, RustQuickSortControl.represented, List.filter_append,
        List.append_assoc]
    · simp [hlt, heq, RustQuickSortControl.represented, List.filter_append,
        List.append_assoc]

/-- One complete source-shaped partition continuation preserves the exact
subsequence of every key whenever each recursive child call does so. -/
theorem partitionStepOutput_filter_key (key : T -> K) (policy : PivotRefPolicy T)
    (recurse : Option T -> List T -> List T)
    (hrecurse : forall childAncestor childEntries wanted,
      (recurse childAncestor childEntries).filter
          (fun x => decide (key x = wanted)) =
        childEntries.filter (fun x => decide (key x = wanted)))
    (ancestor : Option T) (pivot : T) (front back : List T) (wanted : K) :
    (partitionStepOutput key policy recurse ancestor pivot front back).filter
        (fun x => decide (key x = wanted)) =
      (RustQuickSortControl.represented front pivot back).filter
        (fun x => decide (key x = wanted)) := by
  by_cases ha : RustQuickSortControl.ancestorRequestsEqual (keyLess key)
      ancestor pivot = true
  · simp only [partitionStepOutput, ha, ite_true, List.filter_append]
    rw [hrecurse none
      (RustStablePartition.partition
        (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).right wanted]
    have hpart := equal_partition_output_filter_key key wanted pivot front back
    rw [RustStablePartition.partition_output, List.filter_append] at hpart
    exact hpart
  · have haf : RustQuickSortControl.ancestorRequestsEqual (keyLess key)
        ancestor pivot = false := by
      cases h : RustQuickSortControl.ancestorRequestsEqual (keyLess key) ancestor pivot <;>
        simp_all
    by_cases hz : (RustStablePartition.partition
        (keyLess key) pivot false front back).numLeft = 0
    · have hbranch :
          partitionStepOutput key policy recurse ancestor pivot front back =
            (RustStablePartition.partition
              (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).left ++
              recurse none
                (RustStablePartition.partition
                  (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).right := by
        unfold partitionStepOutput
        simp [haf, hz]
      rw [hbranch, List.filter_append]
      rw [hrecurse none
        (RustStablePartition.partition
          (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).right wanted]
      have hpart := equal_partition_output_filter_key key wanted pivot front back
      rw [RustStablePartition.partition_output, List.filter_append] at hpart
      exact hpart
    · have hbranch :
          partitionStepOutput key policy recurse ancestor pivot front back =
            recurse ancestor
                (RustStablePartition.partition (keyLess key) pivot false front back).left ++
              recurse (policy.rightAncestor pivot)
                (RustStablePartition.partition (keyLess key) pivot false front back).right := by
        unfold partitionStepOutput
        simp [haf, hz]
      rw [hbranch, List.filter_append]
      rw [hrecurse ancestor
          (RustStablePartition.partition (keyLess key) pivot false front back).left wanted,
        hrecurse (policy.rightAncestor pivot)
          (RustStablePartition.partition (keyLess key) pivot false front back).right wanted]
      have hpart := ordinary_partition_output_filter_key key wanted pivot front back
      rw [RustStablePartition.partition_output, List.filter_append] at hpart
      exact hpart

/-- Every fuel-indexed recursive evaluator preserves the exact occurrence
subsequence of each key. This is unconditional, including the short-scratch
identity abort branch. -/
theorem fallbackEvalAux_filter_key (key : T -> K) (policy : PivotRefPolicy T)
    (minimum scratchLength fuel : Nat) :
    forall ancestor entries wanted,
      (fallbackEvalAux key policy minimum scratchLength fuel ancestor entries).filter
          (fun x => decide (key x = wanted)) =
        entries.filter (fun x => decide (key x = wanted)) := by
  induction fuel with
  | zero =>
      intro ancestor entries wanted
      rw [fallbackEvalAux]
      by_cases hsmall : entries.length <= RustStableSmallSort.fallbackThreshold
      · simp only [if_pos hsmall]
        exact (RustStableSmallSort.fallbackModel_contract key entries).stable wanted
      · simp only [if_neg hsmall]
        exact (RustQuickSortFallback.fallbackFallbackModel_contract key minimum entries).stable wanted
  | succ fuel ih =>
      intro ancestor entries wanted
      by_cases hsmall : entries.length <= RustStableSmallSort.fallbackThreshold
      · rw [fallbackEvalAux]
        simp only [dif_pos hsmall]
        exact (RustStableSmallSort.fallbackModel_contract key entries).stable wanted
      · by_cases hfit : entries.length <= scratchLength
        · have hlarge : RustStableSmallSort.fallbackThreshold < entries.length := by
            omega
          let certificate := fallbackPartitionCertificate key scratchLength (Nat.succ fuel)
            ancestor entries hlarge (Nat.succ_pos fuel) hfit
          have hstep := partitionStepOutput_filter_key key policy
            (fun childAncestor childEntries =>
              fallbackEvalAux key policy minimum scratchLength fuel childAncestor childEntries)
            (fun childAncestor childEntries childWanted =>
              ih childAncestor childEntries childWanted)
            ancestor certificate.pivot certificate.front certificate.back wanted
          rw [certificate.represented] at hstep
          rw [fallbackEvalAux]
          simp only [dif_neg hsmall, dif_pos hfit]
          change (partitionStepOutput key policy
            (fun childAncestor childEntries =>
              fallbackEvalAux key policy minimum scratchLength fuel childAncestor childEntries)
            ancestor certificate.pivot certificate.front certificate.back).filter
              (fun x => decide (key x = wanted)) =
            entries.filter (fun x => decide (key x = wanted))
          exact hstep
        · rw [fallbackEvalAux]
          simp only [dif_neg hsmall, dif_neg hfit]

/-- Top-level source-budget evaluation preserves every equal-key subsequence. -/
theorem fallbackEval_filter_key (key : T -> K) (policy : PivotRefPolicy T)
    (minimum scratchLength : Nat) (entries : List T) (wanted : K) :
    (fallbackEval key policy minimum scratchLength entries).filter
        (fun x => decide (key x = wanted)) =
      entries.filter (fun x => decide (key x = wanted)) := by
  unfold fallbackEval
  exact fallbackEvalAux_filter_key key policy minimum scratchLength
    (RustQuickSortFallback.sourceLimit entries.length) none entries wanted

/-- The recursive evaluator now satisfies the complete stable sorting contract
on successful scratch-fit calls carrying the propagated ancestor lower bound. -/
theorem fallbackEvalAux_contract (key : T -> K) (policy : PivotRefPolicy T)
    (minimum scratchLength fuel : Nat) (ancestor : Option T) (entries : List T)
    (lower : AncestorLowerBound key ancestor entries)
    (hfit : entries.length <= scratchLength) :
    RustStableSmallSort.StableContract key entries
      (fallbackEvalAux key policy minimum scratchLength fuel ancestor entries) := by
  refine ⟨fallbackEvalAux_perm key policy minimum scratchLength fuel ancestor entries,
    fallbackEvalAux_sorted key policy minimum scratchLength fuel ancestor entries lower hfit,
    ?_⟩
  intro wanted
  exact fallbackEvalAux_filter_key key policy minimum scratchLength fuel
    ancestor entries wanted

/-- At the source's initial absent ancestor, successful scratch fit gives the
complete top-level `StableContract`. -/
theorem fallbackEval_contract (key : T -> K) (policy : PivotRefPolicy T)
    (minimum scratchLength : Nat) (entries : List T)
    (hfit : entries.length <= scratchLength) :
    RustStableSmallSort.StableContract key entries
      (fallbackEval key policy minimum scratchLength entries) := by
  refine ⟨fallbackEval_perm key policy minimum scratchLength entries,
    fallbackEval_sorted key policy minimum scratchLength entries hfit,
    ?_⟩
  intro wanted
  exact fallbackEval_filter_key key policy minimum scratchLength entries wanted

end RegexRel.RustQuickSortRecursiveStable
