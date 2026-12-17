module

public import RegexRel.RustQuickSortRecursiveEval
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
# Quicksort branch-order interface

Stage77 constructed the source-shaped recursive evaluator and proved occurrence
preservation.  This stage proves the ordering interface needed to turn that
evaluator into a sorted stable sort.

For an ordinary partition, every left occurrence is strictly below the pivot
and every right occurrence is at least the pivot.  For an equal partition, the
completed left prefix has pivot key (under the Stage73/74 reachable-state lower
bound), while every continuing right occurrence is strictly above the pivot.
These facts are lifted through occurrence-preserving recursive child outputs.

The main theorem, `partitionStepOutput_sorted`, is deliberately parameterized by
an abstract recursive callback.  It requires sortedness only for smaller
children carrying the inherited ancestor lower bound.  Stage79 can therefore
instantiate it directly with the concrete evaluator induction and the
Stage76 child-length decrease.
-/

namespace RegexRel.RustQuickSortBranchOrder

open RustInsertionSort (keyLess)
open RustQuickSortAncestorInvariant
open RustQuickSortChildInvariant
open RustQuickSortRecursiveEval

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

/-- Every occurrence in the ordinary left partition is strictly below the
selected pivot. -/
theorem ordinary_left_lt_pivot (key : T → K) (pivot : T)
    (front back : List T) :
    ∀ x ∈ (RustStablePartition.partition (keyLess key) pivot false front back).left,
      key x < key pivot := by
  intro x hx
  rw [RustStablePartition.partition_left] at hx
  change x ∈
    (front.filter (fun value => keyLess key value pivot) ++ []) ++
      back.filter (fun value => keyLess key value pivot) at hx
  rcases List.mem_append.mp hx with hhead | hback
  · rcases List.mem_append.mp hhead with hfront | hempty
    · have hcmp := (List.mem_filter.mp hfront).2
      simpa [keyLess] using hcmp
    · simp at hempty
  · have hcmp := (List.mem_filter.mp hback).2
    simpa [keyLess] using hcmp

/-- Every occurrence in the ordinary right partition is at least the selected
pivot. -/
theorem ordinary_right_pivot_le (key : T → K) (pivot : T)
    (front back : List T) :
    ∀ x ∈ (RustStablePartition.partition (keyLess key) pivot false front back).right,
      key pivot ≤ key x := by
  exact RustQuickSortPartitionBounds.ordinary_right_pivot_lowerBound
    key pivot front back

/-- Every continuing occurrence after an equal partition is strictly above the
selected pivot.  The pivot itself is forced into the completed left prefix. -/
theorem equal_right_pivot_lt (key : T → K) (pivot : T)
    (front back : List T) :
    ∀ x ∈ (RustStablePartition.partition
      (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).right,
      key pivot < key x := by
  intro x hx
  rw [RustStablePartition.partition_right] at hx
  change x ∈
    (front.filter (fun value =>
        !(RustQuickSortControl.equalLess (keyLess key) value pivot)) ++ []) ++
      back.filter (fun value =>
        !(RustQuickSortControl.equalLess (keyLess key) value pivot)) at hx
  rcases List.mem_append.mp hx with hhead | hback
  · rcases List.mem_append.mp hhead with hfront | hempty
    · have hcmp := (List.mem_filter.mp hfront).2
      simpa [RustQuickSortControl.equalLess, keyLess] using hcmp
    · simp at hempty
  · have hcmp := (List.mem_filter.mp hback).2
    simpa [RustQuickSortControl.equalLess, keyLess] using hcmp

/-- A firing ancestor request supplies the reachable-state premise needed to
identify the completed equal prefix with the pivot key.  The `none` case is
impossible because the source request is then false. -/
theorem request_equal_partition_left_key_eq (key : T → K)
    (ancestor : Option T) (pivot : T) (front back : List T)
    (lower : AncestorLowerBound key ancestor
      (RustQuickSortControl.represented front pivot back))
    (request : RustQuickSortControl.ancestorRequestsEqual (keyLess key)
      ancestor pivot = true) :
    ∀ x ∈ (RustStablePartition.partition
      (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).left,
      key x = key pivot := by
  cases ancestor with
  | none =>
      simp [RustQuickSortControl.ancestorRequestsEqual] at request
  | some bound =>
      exact RustQuickSortPartitionBounds.ancestor_equal_partition_left_key_eq
        key bound pivot front back lower request

/-- If every occurrence has the pivot key, the list is pairwise nondecreasing. -/
theorem pairwise_of_key_eq (key : T → K) (pivot : T) (entries : List T)
    (allEq : ∀ x ∈ entries, key x = key pivot) :
    entries.Pairwise (fun a b => key a ≤ key b) := by
  rw [List.Pairwise.imp_mem]
  apply List.pairwise_of_forall
  intro x y hx hy
  rw [allEq x hx, allEq y hy]

/-- The ordinary partition classes are separated by the pivot key. -/
theorem ordinary_partition_cross_order (key : T → K) (pivot : T)
    (front back : List T) :
    ∀ x ∈ (RustStablePartition.partition (keyLess key) pivot false front back).left,
      ∀ y ∈ (RustStablePartition.partition (keyLess key) pivot false front back).right,
        key x ≤ key y := by
  intro x hx y hy
  exact le_trans (le_of_lt (ordinary_left_lt_pivot key pivot front back x hx))
    (ordinary_right_pivot_le key pivot front back y hy)

/-- An equal prefix and its continuing suffix are likewise separated by the
pivot key. -/
theorem equal_partition_cross_order (key : T → K) (pivot : T)
    (front back : List T)
    (leftEq : ∀ x ∈ (RustStablePartition.partition
      (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).left,
      key x = key pivot) :
    ∀ x ∈ (RustStablePartition.partition
        (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).left,
      ∀ y ∈ (RustStablePartition.partition
        (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).right,
        key x ≤ key y := by
  intro x hx y hy
  rw [leftEq x hx]
  exact le_of_lt (equal_right_pivot_lt key pivot front back y hy)

/-- One source-shaped partition continuation is sorted whenever its recursive
children are sorted.  The recursive callback is required only on actual
strictly-smaller child lists and only under the ancestor lower-bound invariant
that Stages73--76 already propagate. -/
theorem partitionStepOutput_sorted (key : T → K) (policy : PivotRefPolicy T)
    (recurse : Option T → List T → List T)
    (ancestor : Option T) (pivot : T) (front back : List T)
    (hrecursePerm : ∀ childAncestor childEntries,
      (recurse childAncestor childEntries).Perm childEntries)
    (hrecurseSorted : ∀ childAncestor childEntries,
      AncestorLowerBound key childAncestor childEntries →
      childEntries.length < front.length + 1 + back.length →
      (recurse childAncestor childEntries).Pairwise (fun a b => key a ≤ key b))
    (lower : AncestorLowerBound key ancestor
      (RustQuickSortControl.represented front pivot back)) :
    (partitionStepOutput key policy recurse ancestor pivot front back).Pairwise
      (fun a b => key a ≤ key b) := by
  by_cases ha : RustQuickSortControl.ancestorRequestsEqual (keyLess key)
      ancestor pivot = true
  · simp only [partitionStepOutput, ha, ite_true]
    have hleftEq := request_equal_partition_left_key_eq
      key ancestor pivot front back lower ha
    have hleftSorted := pairwise_of_key_eq key pivot _ hleftEq
    have hrightLength :
        (RustStablePartition.partition
          (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).right.length <
          front.length + 1 + back.length := by
      rw [RustQuickSortChildProgress.partition_right_length]
      exact RustStablePartition.partition_true_suffix_lt
        (RustQuickSortControl.equalLess (keyLess key)) pivot front back
    have hrightSorted := hrecurseSorted none
      (RustStablePartition.partition
        (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).right
      (ancestorLowerBound_none key _) hrightLength
    apply List.pairwise_append.mpr
    refine ⟨hleftSorted, hrightSorted, ?_⟩
    intro x hx y hy
    have hyInput : y ∈ (RustStablePartition.partition
        (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).right :=
      (hrecursePerm none
        (RustStablePartition.partition
          (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).right).mem_iff.mp hy
    exact equal_partition_cross_order key pivot front back hleftEq x hx y hyInput
  · have haf : RustQuickSortControl.ancestorRequestsEqual (keyLess key)
        ancestor pivot = false := by
      cases h : RustQuickSortControl.ancestorRequestsEqual (keyLess key) ancestor pivot <;>
        simp_all
    by_cases hz : (RustStablePartition.partition
        (keyLess key) pivot false front back).numLeft = 0
    · simp only [partitionStepOutput, haf, ite_false, hz, ite_true]
      have hleftEq := RustQuickSortPartitionBounds.ordinary_zero_equal_partition_left_key_eq
        key pivot front back hz
      have hleftSorted := pairwise_of_key_eq key pivot _ hleftEq
      have hrightLength :
          (RustStablePartition.partition
            (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).right.length <
            front.length + 1 + back.length := by
        rw [RustQuickSortChildProgress.partition_right_length]
        exact RustStablePartition.partition_true_suffix_lt
          (RustQuickSortControl.equalLess (keyLess key)) pivot front back
      have hrightSorted := hrecurseSorted none
        (RustStablePartition.partition
          (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).right
        (ancestorLowerBound_none key _) hrightLength
      apply List.pairwise_append.mpr
      refine ⟨hleftSorted, hrightSorted, ?_⟩
      intro x hx y hy
      have hyInput : y ∈ (RustStablePartition.partition
          (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).right :=
        (hrecursePerm none
          (RustStablePartition.partition
            (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).right).mem_iff.mp hy
      exact equal_partition_cross_order key pivot front back hleftEq x hx y hyInput
    · have hpos : 0 < (RustStablePartition.partition
          (keyLess key) pivot false front back).numLeft := by
        omega
      have hbounds := RustStablePartition.partition_false_recursive_bounds
        (keyLess key) pivot front back hpos
      have hleftLength :
          (RustStablePartition.partition (keyLess key) pivot false front back).left.length <
            front.length + 1 + back.length := by
        rw [RustQuickSortChildProgress.partition_left_length]
        exact hbounds.1
      have hrightLength :
          (RustStablePartition.partition (keyLess key) pivot false front back).right.length <
            front.length + 1 + back.length := by
        rw [RustQuickSortChildProgress.partition_right_length]
        exact hbounds.2
      have hleftLower := RustQuickSortPartitionBounds.ordinary_left_preserves_ancestor
        key ancestor pivot front back lower
      have hrightLower := compatible_right_ancestor_lowerBound key pivot front back
        (policy.rightAncestor pivot) (policy.compatible pivot)
      have hleftSorted := hrecurseSorted ancestor
        (RustStablePartition.partition (keyLess key) pivot false front back).left
        hleftLower hleftLength
      have hrightSorted := hrecurseSorted (policy.rightAncestor pivot)
        (RustStablePartition.partition (keyLess key) pivot false front back).right
        hrightLower hrightLength
      simp only [partitionStepOutput, haf, ite_false, hz]
      apply List.pairwise_append.mpr
      refine ⟨hleftSorted, hrightSorted, ?_⟩
      intro x hx y hy
      have hxInput : x ∈ (RustStablePartition.partition
          (keyLess key) pivot false front back).left :=
        (hrecursePerm ancestor
          (RustStablePartition.partition (keyLess key) pivot false front back).left).mem_iff.mp hx
      have hyInput : y ∈ (RustStablePartition.partition
          (keyLess key) pivot false front back).right :=
        (hrecursePerm (policy.rightAncestor pivot)
          (RustStablePartition.partition (keyLess key) pivot false front back).right).mem_iff.mp hy
      exact ordinary_partition_cross_order key pivot front back x hxInput y hyInput

end RegexRel.RustQuickSortBranchOrder
