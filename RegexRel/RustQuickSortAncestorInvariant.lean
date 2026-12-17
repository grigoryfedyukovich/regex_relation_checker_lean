module

public import RegexRel.RustQuickSortWhole

@[expose] public section

/-!
# Stable-quicksort ancestor lower-bound invariant

Stage46 records the source Boolean `!less(ancestor, pivot)` but deliberately did
not interpret it as equality.  This module introduces the missing semantic
invariant: whenever an ancestor exists, its key is a lower bound for the active
slice.  Because the selected pivot is an actual member of that slice, the
source ancestor test then forces equality of ancestor and pivot keys.

This is the first value-level invariant for recursive quicksort.  Subsequent
stages should prove that ordinary partitioning establishes the current pivot as
the right child's ancestor lower bound and preserves an older lower bound on
the left continuation, then use the equality result to characterize the
completed equal-key prefix.
-/

namespace RegexRel.RustQuickSortAncestorInvariant

open RustInsertionSort (keyLess)

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

/-- The semantic invariant carried by the optional source ancestor pivot. -/
def AncestorLowerBound (key : T -> K) : Option T -> List T -> Prop
  | none, _ => True
  | some ancestor, entries => ∀ x ∈ entries, key ancestor <= key x

@[simp] theorem ancestorLowerBound_none (key : T -> K) (entries : List T) :
    AncestorLowerBound key none entries := by
  trivial

@[simp] theorem ancestorLowerBound_some (key : T -> K) (ancestor : T)
    (entries : List T) :
    AncestorLowerBound key (some ancestor) entries ↔
      ∀ x ∈ entries, key ancestor <= key x := by
  rfl

/-- Restricting the active slice preserves any existing ancestor lower bound. -/
theorem ancestorLowerBound_mono (key : T -> K) (ancestor : Option T)
    {entries child : List T} (lower : AncestorLowerBound key ancestor entries)
    (subset : child ⊆ entries) : AncestorLowerBound key ancestor child := by
  cases ancestor with
  | none => trivial
  | some bound =>
      intro x hx
      exact lower x (subset hx)

/-- The selected pivot occurrence belongs to its represented active slice. -/
theorem pivot_mem_represented (front : List T) (pivot : T) (back : List T) :
    pivot ∈ RustQuickSortControl.represented front pivot back := by
  simp [RustQuickSortControl.represented]

/-- The missing interpretation of the source ancestor test.  A lower-bound
ancestor plus `!less(ancestor,pivot)` can only mean equal keys. -/
theorem ancestor_request_key_eq (key : T -> K) (ancestor pivot : T)
    (entries : List T)
    (lower : AncestorLowerBound key (some ancestor) entries)
    (pivotMem : pivot ∈ entries)
    (request : RustQuickSortControl.ancestorRequestsEqual (keyLess key)
      (some ancestor) pivot = true) :
    key ancestor = key pivot := by
  have ancestorLe : key ancestor <= key pivot := lower pivot pivotMem
  have notLt : ¬ key ancestor < key pivot := by
    simpa [RustQuickSortControl.ancestorRequestsEqual, keyLess] using request
  exact le_antisymm ancestorLe (not_lt.mp notLt)

/-- On a represented source state, the ancestor branch is now semantically
identified as an equal-key branch, not just a Boolean control choice. -/
theorem chooseBranch_ancestor_semantics (key : T -> K) (ancestor pivot : T)
    (front back : List T)
    (lower : AncestorLowerBound key (some ancestor)
      (RustQuickSortControl.represented front pivot back))
    (request : RustQuickSortControl.ancestorRequestsEqual (keyLess key)
      (some ancestor) pivot = true) :
    key ancestor = key pivot ∧
      RustQuickSortControl.chooseBranch (keyLess key) (some ancestor) pivot front back =
        .equal (RustStablePartition.partition
          (RustQuickSortControl.equalLess (keyLess key)) pivot true front back).numLeft := by
  constructor
  · exact ancestor_request_key_eq key ancestor pivot _ lower
      (pivot_mem_represented front pivot back) request
  · exact RustQuickSortControl.chooseBranch_ancestor (keyLess key) (some ancestor)
      pivot front back request

/-- A Stage50 partition certificate exposes an actual selected pivot occurrence,
so the lower-bound invariant applies directly to that concrete pivot. -/
theorem certificate_pivot_mem (key : T -> K) (smallThreshold scratchLength limit : Nat)
    (ancestor : Option T) (entries : List T)
    (certificate : RustQuickSortWhole.PartitionCertificate key smallThreshold
      scratchLength limit ancestor entries) :
    certificate.pivot ∈ entries :=
  List.mem_of_getElem? certificate.pivotAt

/-- The equality interpretation is therefore available on every concrete
partition certificate whenever its source ancestor test fires. -/
theorem certificate_ancestor_request_key_eq (key : T -> K) (ancestor : T)
    (smallThreshold scratchLength limit : Nat) (entries : List T)
    (certificate : RustQuickSortWhole.PartitionCertificate key smallThreshold
      scratchLength limit (some ancestor) entries)
    (lower : AncestorLowerBound key (some ancestor) entries)
    (request : RustQuickSortControl.ancestorRequestsEqual (keyLess key)
      (some ancestor) certificate.pivot = true) :
    key ancestor = key certificate.pivot := by
  exact ancestor_request_key_eq key ancestor certificate.pivot entries lower
    (certificate_pivot_mem key smallThreshold scratchLength limit (some ancestor)
      entries certificate) request

end RegexRel.RustQuickSortAncestorInvariant
