module

public import RegexRel.RustQuickSortAncestorInvariant

@[expose] public section

/-!
# Quicksort partition lower bounds and equal-prefix semantics

This stage proves the preservation/establishment facts needed by the ancestor
invariant.  Ordinary partitioning preserves an older ancestor lower bound on
its left class and establishes the current pivot as a lower bound for the right
class.  If the ordinary left class is empty, the pivot is a lower bound for the
whole active slice.  Under either that fact or a firing ancestor test, the
source equal-class partition's completed left prefix consists only of values
with the pivot key.
-/

namespace RegexRel.RustQuickSortPartitionBounds

open RustInsertionSort (keyLess)
open RustQuickSortAncestorInvariant

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

/-- Both partition classes contain only occurrences from the represented source
slice. -/
theorem partition_left_subset_represented (less : T -> T -> Bool) (pivot : T)
    (pivotGoesLeft : Bool) (front back : List T) :
    (RustStablePartition.partition less pivot pivotGoesLeft front back).left ⊆
      RustQuickSortControl.represented front pivot back := by
  intro x hx
  rw [RustStablePartition.partition_left] at hx
  rw [RustQuickSortControl.represented]
  rcases List.mem_append.mp hx with hfrontPivot | hback
  · rcases List.mem_append.mp hfrontPivot with hfront | hpivot
    · exact List.mem_append.mpr (Or.inl (List.mem_filter.mp hfront).1)
    · cases pivotGoesLeft with
      | false => simp at hpivot
      | true =>
          have hxp : x = pivot := by simpa using hpivot
          subst x
          exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
  · have hbackMem : x ∈ back := (List.mem_filter.mp hback).1
    exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr hbackMem)))

/-- Restricting to the ordinary left child preserves any older ancestor lower
bound. -/
theorem ordinary_left_preserves_ancestor (key : T -> K) (ancestor : Option T)
    (pivot : T) (front back : List T)
    (lower : AncestorLowerBound key ancestor
      (RustQuickSortControl.represented front pivot back)) :
    AncestorLowerBound key ancestor
      (RustStablePartition.partition (keyLess key) pivot false front back).left := by
  exact ancestorLowerBound_mono key ancestor lower
    (partition_left_subset_represented (keyLess key) pivot false front back)

/-- Every value in the ordinary right child is not smaller than the pivot, so
the current pivot is a valid ancestor lower bound for that recursive child. -/
theorem ordinary_right_pivot_lowerBound (key : T -> K) (pivot : T)
    (front back : List T) :
    AncestorLowerBound key (some pivot)
      (RustStablePartition.partition (keyLess key) pivot false front back).right := by
  rw [ancestorLowerBound_some]
  intro x hx
  rw [RustStablePartition.partition_right] at hx
  change x ∈
    (front.filter (fun value => !(keyLess key value pivot)) ++ [pivot]) ++
      back.filter (fun value => !(keyLess key value pivot)) at hx
  rcases List.mem_append.mp hx with hhead | hback
  · rcases List.mem_append.mp hhead with hfront | hpivot
    · have hcmp := (List.mem_filter.mp hfront).2
      have hnot : ¬ key x < key pivot := by
        simpa [keyLess] using hcmp
      exact not_lt.mp hnot
    · have hxp : x = pivot := List.mem_singleton.mp hpivot
      simpa [hxp]
  · have hcmp := (List.mem_filter.mp hback).2
    have hnot : ¬ key x < key pivot := by
      simpa [keyLess] using hcmp
    exact not_lt.mp hnot

/-- If the ordinary partition has no left occurrence, no non-pivot occurrence
in the active slice compares smaller than the pivot. -/
theorem ordinary_zero_no_less (key : T -> K) (pivot : T) (front back : List T)
    (zero : (RustStablePartition.partition (keyLess key) pivot false front back).numLeft = 0) :
    ∀ x ∈ RustQuickSortControl.represented front pivot back,
      keyLess key x pivot = false := by
  have count :
      (front.filter (fun value => keyLess key value pivot)).length +
        (back.filter (fun value => keyLess key value pivot)).length = 0 := by
    have h := zero
    rw [RustStablePartition.partition_numLeft] at h
    simpa using h
  have frontLength :
      (front.filter (fun value => keyLess key value pivot)).length = 0 := by
    omega
  have backLength :
      (back.filter (fun value => keyLess key value pivot)).length = 0 := by
    omega
  have frontNil : front.filter (fun value => keyLess key value pivot) = [] :=
    List.eq_nil_of_length_eq_zero frontLength
  have backNil : back.filter (fun value => keyLess key value pivot) = [] :=
    List.eq_nil_of_length_eq_zero backLength
  intro x hx
  have sourceCases : x ∈ front ∨ x = pivot ∨ x ∈ back := by
    simpa [RustQuickSortControl.represented] using hx
  rcases sourceCases with hfront | hpivot | hback
  · cases hcmp : keyLess key x pivot with
    | false => rfl
    | true =>
        have hm : x ∈ front.filter (fun value => keyLess key value pivot) := by
          simp [hfront, hcmp]
        rw [frontNil] at hm
        simp at hm
  · subst x
    simp [keyLess]
  · cases hcmp : keyLess key x pivot with
    | false => rfl
    | true =>
        have hm : x ∈ back.filter (fun value => keyLess key value pivot) := by
          simp [hback, hcmp]
        rw [backNil] at hm
        simp at hm

/-- The ordinary zero-left retry therefore establishes the pivot as a lower
bound for the complete active slice. -/
theorem ordinary_zero_pivot_lowerBound (key : T -> K) (pivot : T)
    (front back : List T)
    (zero : (RustStablePartition.partition (keyLess key) pivot false front back).numLeft = 0) :
    AncestorLowerBound key (some pivot)
      (RustQuickSortControl.represented front pivot back) := by
  rw [ancestorLowerBound_some]
  intro x hx
  have hfalse := ordinary_zero_no_less key pivot front back zero x hx
  have hnot : ¬ key x < key pivot := by
    simpa [keyLess] using hfalse
  exact not_lt.mp hnot

/-- Whenever the pivot is a lower bound for the active slice, the source's
reverse-comparator partition can put only pivot-key values in its completed
left/equal prefix. -/
theorem equal_partition_left_key_eq (key : T -> K) (pivot : T)
    (front back : List T)
    (lower : AncestorLowerBound key (some pivot)
      (RustQuickSortControl.represented front pivot back)) :
    ∀ x ∈ (RustStablePartition.partition
      (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).left,
      key x = key pivot := by
  intro x hx
  have sourceMem : x ∈ RustQuickSortControl.represented front pivot back :=
    partition_left_subset_represented
      (RustQuickSortControl.equalLess (keyLess key)) pivot true front back hx
  have pivotLe : key pivot <= key x := lower x sourceMem
  rw [RustStablePartition.partition_left] at hx
  change x ∈
    (front.filter (fun value =>
        RustQuickSortControl.equalLess (keyLess key) value pivot) ++ [pivot]) ++
      back.filter (fun value =>
        RustQuickSortControl.equalLess (keyLess key) value pivot) at hx
  rcases List.mem_append.mp hx with hhead | hback
  · rcases List.mem_append.mp hhead with hfront | hpivot
    · have hcmp := (List.mem_filter.mp hfront).2
      have xLe : key x <= key pivot := by
        have hnot : ¬ key pivot < key x := by
          simpa [RustQuickSortControl.equalLess, keyLess] using hcmp
        exact not_lt.mp hnot
      exact le_antisymm xLe pivotLe
    · have hxp : x = pivot := List.mem_singleton.mp hpivot
      simpa [hxp]
  · have hcmp := (List.mem_filter.mp hback).2
    have xLe : key x <= key pivot := by
      have hnot : ¬ key pivot < key x := by
        simpa [RustQuickSortControl.equalLess, keyLess] using hcmp
      exact not_lt.mp hnot
    exact le_antisymm xLe pivotLe

/-- A firing ancestor test supplies exactly the pivot lower bound required by
the equal-prefix theorem. -/
theorem ancestor_equal_partition_left_key_eq (key : T -> K)
    (ancestor pivot : T) (front back : List T)
    (lower : AncestorLowerBound key (some ancestor)
      (RustQuickSortControl.represented front pivot back))
    (request : RustQuickSortControl.ancestorRequestsEqual (keyLess key)
      (some ancestor) pivot = true) :
    ∀ x ∈ (RustStablePartition.partition
      (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).left,
      key x = key pivot := by
  have equalKeys := ancestor_request_key_eq key ancestor pivot _ lower
    (pivot_mem_represented front pivot back) request
  have pivotLower : AncestorLowerBound key (some pivot)
      (RustQuickSortControl.represented front pivot back) := by
    rw [ancestorLowerBound_some] at lower ⊢
    intro x hx
    have h := lower x hx
    simpa [equalKeys] using h
  exact equal_partition_left_key_eq key pivot front back pivotLower

/-- The zero-left retry has the same completed-prefix semantics, now without an
ancestor hypothesis. -/
theorem ordinary_zero_equal_partition_left_key_eq (key : T -> K)
    (pivot : T) (front back : List T)
    (zero : (RustStablePartition.partition (keyLess key) pivot false front back).numLeft = 0) :
    ∀ x ∈ (RustStablePartition.partition
      (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).left,
      key x = key pivot := by
  exact equal_partition_left_key_eq key pivot front back
    (ordinary_zero_pivot_lowerBound key pivot front back zero)

end RegexRel.RustQuickSortPartitionBounds
