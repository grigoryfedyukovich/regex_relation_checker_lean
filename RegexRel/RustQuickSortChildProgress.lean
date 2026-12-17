module

public import RegexRel.RustQuickSortChildInvariant
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
# Concrete quicksort child progress

Stage75 identified the actual continuing child lists and carried the ancestor
lower-bound invariant through them.  This stage connects those concrete lists
to the numeric branch sizes used by Stage50's source-recursion certificate.

The key point is exact rather than merely bounding: for every stable partition,
`numLeft` is the concrete left-list length and the concrete right-list length is
`parentLength - numLeft`.  Therefore the child list(s) produced by
`sourceChildren` have exactly the sizes described by `Branch.equal` or
`Branch.split`.  Stage46's `Branch.Progress` then becomes a strict decrease fact
for every concrete child, and Stage50's one-unit budget decrease lifts this to
the explicit `stateMeasure` used for well-founded recursion.
-/

namespace RegexRel.RustQuickSortChildProgress

open RustInsertionSort (keyLess)
open RustQuickSortChildInvariant

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

/-- A Boolean filter and its Boolean complement account for every list
occurrence exactly once. -/
theorem filter_complement_lengths (decide : T → Bool) (entries : List T) :
    (entries.filter decide).length +
        (entries.filter (fun value => !decide value)).length = entries.length := by
  induction entries with
  | nil => simp
  | cons head tail ih =>
      cases h : decide head <;>
        simp [List.filter_cons, h] at * <;>
        omega

/-- The concrete left partition length is exactly the source `numLeft`. -/
theorem partition_left_length (less : T → T → Bool) (pivot : T)
    (pivotGoesLeft : Bool) (front back : List T) :
    (RustStablePartition.partition less pivot pivotGoesLeft front back).left.length =
      (RustStablePartition.partition less pivot pivotGoesLeft front back).numLeft := by
  exact (RustStablePartition.partition_numLeft_eq_left_length
    less pivot pivotGoesLeft front back).symm

/-- The concrete right partition length is exactly the parent length minus the
source `numLeft`. -/
theorem partition_right_length (less : T → T → Bool) (pivot : T)
    (pivotGoesLeft : Bool) (front back : List T) :
    (RustStablePartition.partition less pivot pivotGoesLeft front back).right.length =
      front.length + 1 + back.length -
        (RustStablePartition.partition less pivot pivotGoesLeft front back).numLeft := by
  have hfront := filter_complement_lengths (fun value => less value pivot) front
  have hback := filter_complement_lengths (fun value => less value pivot) back
  rw [RustStablePartition.partition_right, RustStablePartition.partition_numLeft]
  cases pivotGoesLeft <;> simp at * <;> omega

/-- Exact correspondence between the source-shaped child list and the numeric
branch size recorded by quicksort control.  Split children are listed in source
execution order: recursive right call first, left loop continuation second. -/
def ChildrenMatchBranch (parentLength : Nat) (branch : RustQuickSortControl.Branch)
    (children : List (ChildState T)) : Prop :=
  match branch with
  | .equal midEq =>
      ∃ child, children = [child] ∧ child.entries.length = parentLength - midEq
  | .split mid =>
      ∃ right left,
        children = [right, left] ∧
          right.entries.length = parentLength - mid ∧
          left.entries.length = mid

/-- The concrete source children have exactly the lengths described by
`chooseBranch`. -/
theorem sourceChildren_match_branch (key : T → K)
    (ancestor rightAncestor : Option T) (pivot : T) (front back : List T) :
    ChildrenMatchBranch (front.length + 1 + back.length)
      (RustQuickSortControl.chooseBranch (keyLess key) ancestor pivot front back)
      (sourceChildren key ancestor rightAncestor pivot front back) := by
  by_cases ha : RustQuickSortControl.ancestorRequestsEqual (keyLess key)
      ancestor pivot = true
  · rw [sourceChildren_ancestor key ancestor rightAncestor pivot front back ha,
      RustQuickSortControl.chooseBranch_ancestor (keyLess key) ancestor pivot front back ha]
    refine ⟨_, rfl, ?_⟩
    exact partition_right_length
      (RustQuickSortControl.equalLess (keyLess key)) pivot true front back
  · have haf : RustQuickSortControl.ancestorRequestsEqual (keyLess key)
        ancestor pivot = false := by
      cases h : RustQuickSortControl.ancestorRequestsEqual (keyLess key) ancestor pivot <;>
        simp_all
    by_cases hz : (RustStablePartition.partition
        (keyLess key) pivot false front back).numLeft = 0
    · rw [sourceChildren_ordinary_zero key ancestor rightAncestor pivot front back haf hz,
        RustQuickSortControl.chooseBranch_ordinary_zero
          (keyLess key) ancestor pivot front back haf hz]
      refine ⟨_, rfl, ?_⟩
      exact partition_right_length
        (RustQuickSortControl.equalLess (keyLess key)) pivot true front back
    · rw [sourceChildren_ordinary_split key ancestor rightAncestor pivot front back haf hz,
        RustQuickSortControl.chooseBranch_ordinary_split
          (keyLess key) ancestor pivot front back haf hz]
      refine ⟨_, _, rfl, ?_, ?_⟩
      · exact partition_right_length (keyLess key) pivot false front back
      · exact partition_left_length (keyLess key) pivot false front back

/-- Exact branch matching turns abstract `Branch.Progress` into strict concrete
child-length decrease. -/
theorem childrenMatchBranch_length_lt (parentLength : Nat)
    (branch : RustQuickSortControl.Branch) (children : List (ChildState T))
    (hmatch : ChildrenMatchBranch parentLength branch children)
    (progress : branch.Progress parentLength) :
    ∀ child ∈ children, child.entries.length < parentLength := by
  cases branch with
  | equal midEq =>
      rcases hmatch with ⟨only, rfl, hlength⟩
      change parentLength - midEq < parentLength at progress
      intro child hchild
      have hchildEq : child = only := List.mem_singleton.mp hchild
      subst child
      rw [hlength]
      exact progress
  | split mid =>
      rcases hmatch with ⟨right, left, rfl, hright, hleft⟩
      change mid < parentLength ∧ parentLength - mid < parentLength at progress
      intro child hchild
      rcases List.mem_cons.mp hchild with hchildEq | htail
      · subst child
        rw [hright]
        exact progress.2
      · have hchildEq : child = left := List.mem_singleton.mp htail
        subst child
        rw [hleft]
        exact progress.1

/-- Every concrete source child is strictly shorter than its parent slice. -/
theorem sourceChildren_length_lt (key : T → K)
    (ancestor rightAncestor : Option T) (pivot : T) (front back : List T) :
    ∀ child ∈ sourceChildren key ancestor rightAncestor pivot front back,
      child.entries.length < front.length + 1 + back.length := by
  exact childrenMatchBranch_length_lt
    (front.length + 1 + back.length)
    (RustQuickSortControl.chooseBranch (keyLess key) ancestor pivot front back)
    (sourceChildren key ancestor rightAncestor pivot front back)
    (sourceChildren_match_branch key ancestor rightAncestor pivot front back)
    (RustQuickSortControl.chooseBranch_progress
      (keyLess key) ancestor pivot front back)

/-- Certificate children therefore decrease the actual certified active-slice
length, not merely Stage50's numeric proxy. -/
theorem certificate_children_length_lt (key : T → K)
    (smallThreshold scratchLength limit : Nat) (ancestor rightAncestor : Option T)
    (entries : List T)
    (certificate : RustQuickSortWhole.PartitionCertificate key smallThreshold
      scratchLength limit ancestor entries) :
    ∀ child ∈ certificateChildren key smallThreshold scratchLength limit ancestor
        rightAncestor entries certificate,
      child.entries.length < entries.length := by
  intro child hchild
  have hsource := sourceChildren_length_lt key ancestor rightAncestor
    certificate.pivot certificate.front certificate.back child (by
      simpa [certificateChildren] using hchild)
  have hlength := RustQuickSortControl.represented_length
    certificate.front certificate.pivot certificate.back
  rw [certificate.represented] at hlength
  rw [hlength]
  exact hsource

/-- Logical recursive state used by the upcoming source-shaped evaluator. -/
structure RecursiveState (T : Type u) where
  limit : Nat
  ancestor : Option T
  entries : List T

/-- Stage50's existing recursion measure, now attached to the concrete state. -/
def RecursiveState.measure (state : RecursiveState T) : Nat :=
  RustQuickSortWhole.stateMeasure state.entries.length state.limit

/-- Turn a Stage75 child into the next concrete recursive state after the
source consumes one unit of partition budget. -/
def nextState (limit : Nat) (child : ChildState T) : RecursiveState T :=
  ⟨limit - 1, child.ancestor, child.entries⟩

/-- Every concrete certificate child strictly decreases Stage50's explicit
well-founded state measure. -/
theorem certificate_children_measure_lt (key : T → K)
    (smallThreshold scratchLength limit : Nat) (ancestor rightAncestor : Option T)
    (entries : List T)
    (certificate : RustQuickSortWhole.PartitionCertificate key smallThreshold
      scratchLength limit ancestor entries) :
    ∀ child ∈ certificateChildren key smallThreshold scratchLength limit ancestor
        rightAncestor entries certificate,
      (nextState limit child).measure <
        (RecursiveState.mk limit ancestor entries).measure := by
  intro child hchild
  have hlength := certificate_children_length_lt key smallThreshold scratchLength
    limit ancestor rightAncestor entries certificate child hchild
  have hbudget := certificate.budgetDecrease
  simp only [nextState, RecursiveState.measure, RustQuickSortWhole.stateMeasure]
  omega

end RegexRel.RustQuickSortChildProgress
