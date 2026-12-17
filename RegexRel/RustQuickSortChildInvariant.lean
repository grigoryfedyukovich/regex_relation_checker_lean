module

public import RegexRel.RustQuickSortPartitionBounds

@[expose] public section

/-!
# Recursive quicksort child-state invariant

Stage74 established the value facts needed by the source branches.  This stage
threads those facts through the actual child states created by the quicksort
loop:

* an equal-class branch completes the left/equal prefix, continues only on the
  right suffix, and resets the left-ancestor pivot to `none`;
* an ordinary split recursively processes the right class with the source
  `pivot_ref`, then continues the loop on the left class with the old ancestor;
* `pivot_ref` is either absent (the direct-interior-mutability case) or the
  current pivot (the reusable temporary-copy case).

Every concrete child is a sublist-by-membership of the represented parent
slice, and every child's optional ancestor is a semantic lower bound for that
child.  The final theorems lift these facts to Stage50's concrete
`PartitionCertificate`, preparing a well-founded recursive output evaluator.
-/

namespace RegexRel.RustQuickSortChildInvariant

open RustInsertionSort (keyLess)
open RustQuickSortAncestorInvariant

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

/-- Logical state passed to one continuing quicksort child. -/
structure ChildState (T : Type u) where
  ancestor : Option T
  entries : List T

/-- The source recursive right call receives either no reusable pivot reference
or a reference to the current pivot.  These are exactly the two logical cases
of `pivot_ref` relevant to the pure value proof. -/
def PivotRefCompatible (pivot : T) (rightAncestor : Option T) : Prop :=
  rightAncestor = none ∨ rightAncestor = some pivot

/-- Concrete source-shaped continuing children after the selected pivot.

The split case lists the recursive right call first and the subsequent left
loop continuation second, matching source execution order. -/
def sourceChildren (key : T → K) (ancestor rightAncestor : Option T)
    (pivot : T) (front back : List T) : List (ChildState T) :=
  if RustQuickSortControl.ancestorRequestsEqual (keyLess key) ancestor pivot = true then
    [⟨none, (RustStablePartition.partition
      (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).right⟩]
  else
    let ordinary := RustStablePartition.partition (keyLess key) pivot false front back
    if ordinary.numLeft = 0 then
      [⟨none, (RustStablePartition.partition
        (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).right⟩]
    else
      [⟨rightAncestor, ordinary.right⟩, ⟨ancestor, ordinary.left⟩]

/-- A firing ancestor test takes exactly the equal branch and resets the
ancestor for its sole continuing suffix. -/
theorem sourceChildren_ancestor (key : T → K) (ancestor rightAncestor : Option T)
    (pivot : T) (front back : List T)
    (request : RustQuickSortControl.ancestorRequestsEqual (keyLess key)
      ancestor pivot = true) :
    sourceChildren key ancestor rightAncestor pivot front back =
      [⟨none, (RustStablePartition.partition
        (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).right⟩] := by
  simp [sourceChildren, request]

/-- With no ancestor hit, a zero ordinary-left class takes the same equal branch
and resets the ancestor. -/
theorem sourceChildren_ordinary_zero (key : T → K) (ancestor rightAncestor : Option T)
    (pivot : T) (front back : List T)
    (request : RustQuickSortControl.ancestorRequestsEqual (keyLess key)
      ancestor pivot = false)
    (zero : (RustStablePartition.partition (keyLess key) pivot false front back).numLeft = 0) :
    sourceChildren key ancestor rightAncestor pivot front back =
      [⟨none, (RustStablePartition.partition
        (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).right⟩] := by
  simp [sourceChildren, request, zero]

/-- Otherwise the source recursively processes the ordinary right class with
`pivot_ref`, then continues the loop on the ordinary left class with its old
ancestor. -/
theorem sourceChildren_ordinary_split (key : T → K)
    (ancestor rightAncestor : Option T) (pivot : T) (front back : List T)
    (request : RustQuickSortControl.ancestorRequestsEqual (keyLess key)
      ancestor pivot = false)
    (nonzero : (RustStablePartition.partition (keyLess key) pivot false front back).numLeft ≠ 0) :
    sourceChildren key ancestor rightAncestor pivot front back =
      [⟨rightAncestor,
          (RustStablePartition.partition (keyLess key) pivot false front back).right⟩,
        ⟨ancestor,
          (RustStablePartition.partition (keyLess key) pivot false front back).left⟩] := by
  simp [sourceChildren, request, nonzero]

/-- The right partition class, like the left class proved in Stage74, contains
only occurrences from the represented source slice. -/
theorem partition_right_subset_represented (less : T → T → Bool) (pivot : T)
    (pivotGoesLeft : Bool) (front back : List T) :
    (RustStablePartition.partition less pivot pivotGoesLeft front back).right ⊆
      RustQuickSortControl.represented front pivot back := by
  intro x hx
  rw [RustStablePartition.partition_right] at hx
  rw [RustQuickSortControl.represented]
  rcases List.mem_append.mp hx with hfrontPivot | hback
  · rcases List.mem_append.mp hfrontPivot with hfront | hpivot
    · exact List.mem_append.mpr (Or.inl (List.mem_filter.mp hfront).1)
    · cases pivotGoesLeft with
      | false =>
          have hxp : x = pivot := by simpa using hpivot
          subst x
          exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
      | true => simp at hpivot
  · have hbackMem : x ∈ back := (List.mem_filter.mp hback).1
    exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr hbackMem)))

/-- Every concrete source child stays within the represented parent slice. -/
theorem sourceChildren_entries_subset (key : T → K)
    (ancestor rightAncestor : Option T) (pivot : T) (front back : List T) :
    ∀ child ∈ sourceChildren key ancestor rightAncestor pivot front back,
      child.entries ⊆ RustQuickSortControl.represented front pivot back := by
  intro child hchild
  by_cases ha : RustQuickSortControl.ancestorRequestsEqual (keyLess key)
      ancestor pivot = true
  · rw [sourceChildren_ancestor key ancestor rightAncestor pivot front back ha] at hchild
    have hstate := List.mem_singleton.mp hchild
    subst child
    exact partition_right_subset_represented
      (RustQuickSortControl.equalLess (keyLess key)) pivot true front back
  · have haf : RustQuickSortControl.ancestorRequestsEqual (keyLess key)
        ancestor pivot = false := by
      cases h : RustQuickSortControl.ancestorRequestsEqual (keyLess key) ancestor pivot <;>
        simp_all
    by_cases hz : (RustStablePartition.partition
        (keyLess key) pivot false front back).numLeft = 0
    · rw [sourceChildren_ordinary_zero key ancestor rightAncestor pivot front back haf hz] at hchild
      have hstate := List.mem_singleton.mp hchild
      subst child
      exact partition_right_subset_represented
        (RustQuickSortControl.equalLess (keyLess key)) pivot true front back
    · rw [sourceChildren_ordinary_split key ancestor rightAncestor pivot front back haf hz] at hchild
      rcases List.mem_cons.mp hchild with hright | hleft
      · subst child
        exact partition_right_subset_represented (keyLess key) pivot false front back
      · have hstate := List.mem_singleton.mp hleft
        subst child
        exact RustQuickSortPartitionBounds.partition_left_subset_represented
          (keyLess key) pivot false front back

/-- Either source form of `pivot_ref` gives the recursive right child a valid
ancestor lower bound. -/
theorem compatible_right_ancestor_lowerBound (key : T → K) (pivot : T)
    (front back : List T) (rightAncestor : Option T)
    (compatible : PivotRefCompatible pivot rightAncestor) :
    AncestorLowerBound key rightAncestor
      (RustStablePartition.partition (keyLess key) pivot false front back).right := by
  rcases compatible with hnone | hpivot
  · subst rightAncestor
    exact ancestorLowerBound_none key _
  · subst rightAncestor
    exact RustQuickSortPartitionBounds.ordinary_right_pivot_lowerBound
      key pivot front back

/-- The ancestor lower-bound invariant is closed under every source child:

* equal branches reset to `none`;
* split-right receives a compatible current-pivot reference;
* split-left preserves the parent ancestor bound. -/
theorem sourceChildren_lowerBounds (key : T → K)
    (ancestor rightAncestor : Option T) (pivot : T) (front back : List T)
    (compatible : PivotRefCompatible pivot rightAncestor)
    (lower : AncestorLowerBound key ancestor
      (RustQuickSortControl.represented front pivot back)) :
    ∀ child ∈ sourceChildren key ancestor rightAncestor pivot front back,
      AncestorLowerBound key child.ancestor child.entries := by
  intro child hchild
  by_cases ha : RustQuickSortControl.ancestorRequestsEqual (keyLess key)
      ancestor pivot = true
  · rw [sourceChildren_ancestor key ancestor rightAncestor pivot front back ha] at hchild
    have hstate := List.mem_singleton.mp hchild
    subst child
    exact ancestorLowerBound_none key _
  · have haf : RustQuickSortControl.ancestorRequestsEqual (keyLess key)
        ancestor pivot = false := by
      cases h : RustQuickSortControl.ancestorRequestsEqual (keyLess key) ancestor pivot <;>
        simp_all
    by_cases hz : (RustStablePartition.partition
        (keyLess key) pivot false front back).numLeft = 0
    · rw [sourceChildren_ordinary_zero key ancestor rightAncestor pivot front back haf hz] at hchild
      have hstate := List.mem_singleton.mp hchild
      subst child
      exact ancestorLowerBound_none key _
    · rw [sourceChildren_ordinary_split key ancestor rightAncestor pivot front back haf hz] at hchild
      rcases List.mem_cons.mp hchild with hright | hleft
      · subst child
        exact compatible_right_ancestor_lowerBound key pivot front back rightAncestor compatible
      · have hstate := List.mem_singleton.mp hleft
        subst child
        exact RustQuickSortPartitionBounds.ordinary_left_preserves_ancestor
          key ancestor pivot front back lower

/-- Concrete recursive children of a Stage50 partition certificate. -/
def certificateChildren (key : T → K) (smallThreshold scratchLength limit : Nat)
    (ancestor rightAncestor : Option T) (entries : List T)
    (certificate : RustQuickSortWhole.PartitionCertificate key smallThreshold
      scratchLength limit ancestor entries) : List (ChildState T) :=
  sourceChildren key ancestor rightAncestor certificate.pivot
    certificate.front certificate.back

/-- Certificate children are still occurrences from the certified active slice. -/
theorem certificate_children_entries_subset (key : T → K)
    (smallThreshold scratchLength limit : Nat) (ancestor rightAncestor : Option T)
    (entries : List T)
    (certificate : RustQuickSortWhole.PartitionCertificate key smallThreshold
      scratchLength limit ancestor entries) :
    ∀ child ∈ certificateChildren key smallThreshold scratchLength limit ancestor
        rightAncestor entries certificate,
      child.entries ⊆ entries := by
  intro child hchild
  have hsubset := sourceChildren_entries_subset key ancestor rightAncestor
    certificate.pivot certificate.front certificate.back child hchild
  rw [certificate.represented] at hsubset
  exact hsubset

/-- The lower-bound invariant is therefore ready to recurse directly from every
concrete Stage50 partition certificate. -/
theorem certificate_children_lowerBounds (key : T → K)
    (smallThreshold scratchLength limit : Nat) (ancestor rightAncestor : Option T)
    (entries : List T)
    (certificate : RustQuickSortWhole.PartitionCertificate key smallThreshold
      scratchLength limit ancestor entries)
    (compatible : PivotRefCompatible certificate.pivot rightAncestor)
    (lower : AncestorLowerBound key ancestor entries) :
    ∀ child ∈ certificateChildren key smallThreshold scratchLength limit ancestor
        rightAncestor entries certificate,
      AncestorLowerBound key child.ancestor child.entries := by
  have lowerRepresented : AncestorLowerBound key ancestor
      (RustQuickSortControl.represented certificate.front certificate.pivot
        certificate.back) := by
    rw [certificate.represented]
    exact lower
  simpa [certificateChildren] using
    (sourceChildren_lowerBounds key ancestor rightAncestor certificate.pivot
      certificate.front certificate.back compatible lowerRepresented)

/-- Combined recursive-state invariant exposed to the next whole-output stage. -/
theorem certificate_children_invariant (key : T → K)
    (smallThreshold scratchLength limit : Nat) (ancestor rightAncestor : Option T)
    (entries : List T)
    (certificate : RustQuickSortWhole.PartitionCertificate key smallThreshold
      scratchLength limit ancestor entries)
    (compatible : PivotRefCompatible certificate.pivot rightAncestor)
    (lower : AncestorLowerBound key ancestor entries) :
    ∀ child ∈ certificateChildren key smallThreshold scratchLength limit ancestor
        rightAncestor entries certificate,
      child.entries ⊆ entries ∧ AncestorLowerBound key child.ancestor child.entries := by
  intro child hchild
  exact ⟨
    certificate_children_entries_subset key smallThreshold scratchLength limit ancestor
      rightAncestor entries certificate child hchild,
    certificate_children_lowerBounds key smallThreshold scratchLength limit ancestor
      rightAncestor entries certificate compatible lower child hchild
  ⟩

end RegexRel.RustQuickSortChildInvariant
