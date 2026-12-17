module

public import RegexRel.RustQuickSortRecursiveGeneral
public import RegexRel.RustDriftQuicksortWorkspace
public import RegexRel.RustDriftFinalSlice

@[expose] public section

/-!
# Recursive quicksort at the driftsort callers

Stage82 proves the general/`Freeze` recursive quicksort specialization and
identifies every successful recursive state with the Stage50 canonical
`wholeModel`.  This stage consumes that refinement at the two concrete caller
boundaries used by the outer stable-sort proof.

`recursiveQuickSortFn` has the exact Stage44 residual signature: scratch
capacity, source recursion budget, optional ancestor pivot and active slice.
It uses the copied-pivot policy of the `Freeze` source path.  Under the already
proved 48-slot general scratch minimum, ancestor lower-bound invariant and
active-slice fit, one call is extensionally equal to Stage50 `quickSortFn`.
For Stage44 `stableSort` calls the ancestor is absent and the source budget is
`quickLimit`, so only scratch fit remains.

The equality is then lifted through `prepare`, `prepared`, the physical/lazy
logical-merge dispatch, semantic merge segments and every node of an outer
merge tree whose Stage64 `CallsFit` invariant holds.  A parallel final-dispatch
function replaces the Stage52/60 unsorted-root `wholeModel` call by the
Stage82 recursive evaluator.  These theorems establish caller-level semantic
replacement without redefining the earlier specification functions or
creating an import cycle.
-/

namespace RegexRel.RustQuickSortRecursiveCallers

open RustInsertionSort (keyLess)
open RustQuickSortAncestorInvariant
open RustQuickSortRecursiveEval
open RustQuickSortRecursiveGeneral
open RustQuickSortWhole
open RustDriftOuter
open RustDriftQuicksortWorkspace
open RustStableSmallSort

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

/-- Source-shaped Stage44 sorter for the general/`Freeze` path.  The minimum
run length remains an explicit caller parameter because it is consumed only by
the limit-zero eager fallback. -/
noncomputable def recursiveQuickSortFn (key : T → K) (smallElement : Bool)
    (minimum : Nat) : RustLogicalMerge.QuickSortFn T :=
  fun scratchLength limit ancestor entries =>
    generalEvalAux key smallElement (copiedPivotRefPolicy (T := T)) minimum
      scratchLength limit ancestor entries

/-- An arbitrary successful recursive caller state is extensionally the Stage50
canonical sorter used by the old residual interface. -/
theorem recursiveQuickSortFn_eq_quickSortFn (key : T → K) (smallElement : Bool)
    (minimum scratchLength limit : Nat) (ancestor : Option T) (entries : List T)
    (hscratch : generalScratchLength ≤ scratchLength)
    (lower : AncestorLowerBound key ancestor entries)
    (hfit : entries.length ≤ scratchLength) :
    recursiveQuickSortFn key smallElement minimum scratchLength limit ancestor entries =
      RustQuickSortWhole.quickSortFn key scratchLength limit ancestor entries := by
  change generalEvalAux key smallElement (copiedPivotRefPolicy (T := T)) minimum
      scratchLength limit ancestor entries = wholeModel key entries
  exact generalEvalAux_eq_wholeModel key smallElement
    (copiedPivotRefPolicy (T := T)) minimum scratchLength limit ancestor entries
    hscratch lower hfit

/-- The actual Stage44 stable-sort call uses the source budget and absent
ancestor, so the general recursive caller is exactly the previous canonical
caller whenever the active half fits scratch. -/
theorem stableSort_recursive_eq (key : T → K) (smallElement : Bool)
    (minimum scratchLength : Nat) (entries : List T)
    (hscratch : generalScratchLength ≤ scratchLength)
    (hfit : entries.length ≤ scratchLength) :
    RustLogicalMerge.stableSort (recursiveQuickSortFn key smallElement minimum)
        scratchLength entries =
      RustLogicalMerge.stableSort (RustQuickSortWhole.quickSortFn key)
        scratchLength entries := by
  rw [RustQuickSortWhole.stableSort_quickSortFn]
  change generalEvalAux key smallElement (copiedPivotRefPolicy (T := T)) minimum
      scratchLength (RustLogicalMerge.quickLimit entries.length) none entries =
    wholeModel key entries
  exact generalEvalAux_eq_wholeModel key smallElement
    (copiedPivotRefPolicy (T := T)) minimum scratchLength
    (RustLogicalMerge.quickLimit entries.length) none entries hscratch
    (ancestorLowerBound_none key entries) hfit

/-- Conditional preparation is unchanged when the only possible quicksort call
fits in scratch. -/
theorem prepare_recursive_eq (key : T → K) (smallElement : Bool)
    (minimum scratchLength : Nat) (isSorted : Bool) (entries : List T)
    (hscratch : generalScratchLength ≤ scratchLength)
    (hfit : isSorted = false → entries.length ≤ scratchLength) :
    RustLogicalMerge.prepare (recursiveQuickSortFn key smallElement minimum)
        scratchLength isSorted entries =
      RustLogicalMerge.prepare (RustQuickSortWhole.quickSortFn key)
        scratchLength isSorted entries := by
  cases isSorted with
  | false =>
      simp only [RustLogicalMerge.prepare_false]
      exact stableSort_recursive_eq key smallElement minimum scratchLength entries
        hscratch (hfit rfl)
  | true => rfl

/-- Both halves prepared by Stage44 are unchanged by replacing the residual
canonical sorter with the recursive implementation. -/
theorem prepared_recursive_eq (key : T → K) (smallElement : Bool)
    (minimum scratchLength mid : Nat) (leftSorted rightSorted : Bool)
    (entries : List T) (hscratch : generalScratchLength ≤ scratchLength)
    (hleft : leftSorted = false → (entries.take mid).length ≤ scratchLength)
    (hright : rightSorted = false → (entries.drop mid).length ≤ scratchLength) :
    RustLogicalMerge.prepared (recursiveQuickSortFn key smallElement minimum)
        scratchLength mid leftSorted rightSorted entries =
      RustLogicalMerge.prepared (RustQuickSortWhole.quickSortFn key)
        scratchLength mid leftSorted rightSorted entries := by
  unfold RustLogicalMerge.prepared
  rw [prepare_recursive_eq key smallElement minimum scratchLength leftSorted
      (entries.take mid) hscratch hleft,
    prepare_recursive_eq key smallElement minimum scratchLength rightSorted
      (entries.drop mid) hscratch hright]

/-- The complete Stage44 logical-merge result is unchanged when every requested
half-sort fits scratch.  The physical/lazy branch itself does not depend on the
sorter function. -/
theorem run_recursive_eq (key : T → K) (smallElement : Bool)
    (minimum scratchLength mid : Nat) (leftSorted rightSorted : Bool)
    (entries : List T) (hscratch : generalScratchLength ≤ scratchLength)
    (hleft : leftSorted = false → (entries.take mid).length ≤ scratchLength)
    (hright : rightSorted = false → (entries.drop mid).length ≤ scratchLength) :
    RustLogicalMerge.run (keyLess key) (recursiveQuickSortFn key smallElement minimum)
        scratchLength mid leftSorted rightSorted entries =
      RustLogicalMerge.run (keyLess key) (RustQuickSortWhole.quickSortFn key)
        scratchLength mid leftSorted rightSorted entries := by
  cases hp : RustLogicalMerge.physical scratchLength entries.length leftSorted rightSorted with
  | false =>
      rw [RustLogicalMerge.run_lazy (keyLess key)
          (recursiveQuickSortFn key smallElement minimum) scratchLength mid
          leftSorted rightSorted entries hp,
        RustLogicalMerge.run_lazy (keyLess key) (RustQuickSortWhole.quickSortFn key)
          scratchLength mid leftSorted rightSorted entries hp]
  | true =>
      rw [RustLogicalMerge.run_physical (keyLess key)
          (recursiveQuickSortFn key smallElement minimum) scratchLength mid
          leftSorted rightSorted entries hp,
        RustLogicalMerge.run_physical (keyLess key) (RustQuickSortWhole.quickSortFn key)
          scratchLength mid leftSorted rightSorted entries hp,
        prepared_recursive_eq key smallElement minimum scratchLength mid
          leftSorted rightSorted entries hscratch hleft hright]

/-- Stage52 merge result with the recursive Stage44 quicksort implementation. -/
noncomputable def recursiveMergeResult (key : T → K) (smallElement : Bool)
    (minimum scratchLength : Nat) (left right : Segment T) : RustLogicalMerge.Result T :=
  RustLogicalMerge.run (keyLess key) (recursiveQuickSortFn key smallElement minimum)
    scratchLength left.output.length left.sorted right.sorted (left.output ++ right.output)

/-- The recursive and canonical Stage52 merge results coincide under the exact
per-child capacity invariant later named `CallsFit`. -/
theorem recursiveMergeResult_eq (key : T → K) (smallElement : Bool)
    (minimum scratchLength : Nat) (left right : Segment T)
    (hscratch : generalScratchLength ≤ scratchLength)
    (hleft : left.sorted = false → left.output.length ≤ scratchLength)
    (hright : right.sorted = false → right.output.length ≤ scratchLength) :
    recursiveMergeResult key smallElement minimum scratchLength left right =
      RustDriftOuter.mergeResult key scratchLength left right := by
  unfold recursiveMergeResult RustDriftOuter.mergeResult
  apply run_recursive_eq key smallElement minimum scratchLength left.output.length
    left.sorted right.sorted (left.output ++ right.output) hscratch
  · intro hflag
    simpa using hleft hflag
  · intro hflag
    simpa using hright hflag

/-- Stage52 semantic segment using the recursive quicksort caller. -/
noncomputable def recursiveMergeSegment (key : T → K) (smallElement : Bool)
    (minimum scratchLength : Nat) (left right : Segment T) : Segment T :=
  ⟨left.source ++ right.source,
    (recursiveMergeResult key smallElement minimum scratchLength left right).output,
    (recursiveMergeResult key smallElement minimum scratchLength left right).sorted⟩

/-- One semantic merge node is unchanged by the recursive caller replacement. -/
theorem recursiveMergeSegment_eq (key : T → K) (smallElement : Bool)
    (minimum scratchLength : Nat) (left right : Segment T)
    (hscratch : generalScratchLength ≤ scratchLength)
    (hleft : left.sorted = false → left.output.length ≤ scratchLength)
    (hright : right.sorted = false → right.output.length ≤ scratchLength) :
    recursiveMergeSegment key smallElement minimum scratchLength left right =
      RustDriftOuter.mergeSegment key scratchLength left right := by
  unfold recursiveMergeSegment RustDriftOuter.mergeSegment
  rw [recursiveMergeResult_eq key smallElement minimum scratchLength left right
    hscratch hleft hright]

/-- Evaluate the powersort merge tree using the recursive Stage44 caller at
all internal nodes. -/
noncomputable def evalRecursive (key : T → K) (smallElement : Bool)
    (minimum scratchLength : Nat) : MergeTree T → Segment T
  | .leaf segment => segment
  | .node left right =>
      recursiveMergeSegment key smallElement minimum scratchLength
        (evalRecursive key smallElement minimum scratchLength left)
        (evalRecursive key smallElement minimum scratchLength right)

/-- Stage64 `CallsFit` is precisely the capacity invariant needed to replace
all Stage44 quicksort calls in an arbitrary outer merge tree. -/
theorem evalRecursive_eq (key : T → K) (smallElement : Bool)
    (minimum scratchLength : Nat)
    (hscratch : generalScratchLength ≤ scratchLength) :
    ∀ tree : MergeTree T, CallsFit key scratchLength tree →
      evalRecursive key smallElement minimum scratchLength tree =
        tree.eval key scratchLength := by
  intro tree
  induction tree with
  | leaf segment =>
      intro _
      rfl
  | node left right ihLeft ihRight =>
      intro hcalls
      change ((left.eval key scratchLength).sorted = false →
          (left.eval key scratchLength).output.length ≤ scratchLength) ∧
        ((right.eval key scratchLength).sorted = false →
          (right.eval key scratchLength).output.length ≤ scratchLength) ∧
        CallsFit key scratchLength left ∧ CallsFit key scratchLength right at hcalls
      rcases hcalls with ⟨hleft, hright, hcallsLeft, hcallsRight⟩
      have hl := ihLeft hcallsLeft
      have hr := ihRight hcallsRight
      simp only [evalRecursive, MergeTree.eval]
      rw [hl, hr]
      exact recursiveMergeSegment_eq key smallElement minimum scratchLength
        (left.eval key scratchLength) (right.eval key scratchLength)
        hscratch hleft hright

/-- Source final branch with the Stage82 recursive evaluator rather than the
Stage50 canonical result. -/
noncomputable def recursiveFinalizeSegment (key : T → K) (smallElement : Bool)
    (minimum scratchLength : Nat) (segment : Segment T) : Segment T :=
  if segment.sorted then segment
  else ⟨segment.source,
    generalEval key smallElement (copiedPivotRefPolicy (T := T)) minimum
      scratchLength segment.output,
    true⟩

/-- The final unsorted-root recursive call computes the same segment as the old
Stage52 finalizer whenever that whole run fits scratch. -/
theorem recursiveFinalizeSegment_eq (key : T → K) (smallElement : Bool)
    (minimum scratchLength : Nat) (segment : Segment T)
    (hscratch : generalScratchLength ≤ scratchLength)
    (hfit : segment.sorted = false → segment.output.length ≤ scratchLength) :
    recursiveFinalizeSegment key smallElement minimum scratchLength segment =
      RustDriftOuter.finalizeSegment key segment := by
  cases hflag : segment.sorted with
  | true => simp [recursiveFinalizeSegment, RustDriftOuter.finalizeSegment, hflag]
  | false =>
      simp only [recursiveFinalizeSegment, RustDriftOuter.finalizeSegment, hflag,
        Bool.false_eq_true, ite_false]
      rw [generalEval_eq_wholeModel key smallElement (copiedPivotRefPolicy (T := T))
        minimum scratchLength segment.output hscratch (hfit hflag)]

/-- Complete outer stable-sort value model using recursive quicksort at every
conditional logical-merge call and at the final unsorted root. -/
noncomputable def recursiveDriftTreeModel (key : T → K) (smallElement : Bool)
    (minimum scratchLength : Nat) (tree : MergeTree T) : List T :=
  (recursiveFinalizeSegment key smallElement minimum scratchLength
    (evalRecursive key smallElement minimum scratchLength tree)).output

/-- Replacing all successful quicksort calls in the outer tree is semantically
exact: the entire recursive-caller model equals the accepted Stage52 model. -/
theorem recursiveDriftTreeModel_eq (key : T → K) (smallElement : Bool)
    (minimum scratchLength : Nat) (tree : MergeTree T)
    (hscratch : generalScratchLength ≤ scratchLength)
    (hcalls : CallsFit key scratchLength tree)
    (hfinal : (tree.eval key scratchLength).sorted = false →
      (tree.eval key scratchLength).output.length ≤ scratchLength) :
    recursiveDriftTreeModel key smallElement minimum scratchLength tree =
      RustDriftOuter.driftTreeModel key scratchLength tree := by
  have heval := evalRecursive_eq key smallElement minimum scratchLength hscratch tree hcalls
  unfold recursiveDriftTreeModel RustDriftOuter.driftTreeModel
  rw [heval]
  rw [recursiveFinalizeSegment_eq key smallElement minimum scratchLength
    (tree.eval key scratchLength) hscratch hfinal]

/-- Consequently the already proved outer stable contract transfers unchanged
to the recursively implemented callers. -/
theorem recursiveDriftTreeModel_contract (key : T → K) (smallElement : Bool)
    (minimum scratchLength : Nat) (tree : MergeTree T)
    (hleaves : tree.LeavesValid key)
    (hspace : tree.Workspace key scratchLength)
    (hscratch : generalScratchLength ≤ scratchLength)
    (hcalls : CallsFit key scratchLength tree)
    (hfinal : (tree.eval key scratchLength).sorted = false →
      (tree.eval key scratchLength).output.length ≤ scratchLength) :
    StableContract key tree.source
      (recursiveDriftTreeModel key smallElement minimum scratchLength tree) := by
  rw [recursiveDriftTreeModel_eq key smallElement minimum scratchLength tree
    hscratch hcalls hfinal]
  exact RustDriftOuter.driftTreeModel_contract key scratchLength tree hleaves hspace

/-- Stage60's final slice dispatch with the recursive general evaluator. -/
noncomputable def recursiveFinalDispatch (key : T → K) (smallElement : Bool)
    (minimum scratchLength : Nat) (sorted : Bool) (slice : List T) : List T :=
  if sorted then slice
  else generalEval key smallElement (copiedPivotRefPolicy (T := T)) minimum
    scratchLength slice

/-- Direct final-dispatch replacement theorem used by the next stable-entry
integration stage. -/
theorem recursiveFinalDispatch_eq (key : T → K) (smallElement : Bool)
    (minimum scratchLength : Nat) (sorted : Bool) (slice : List T)
    (hscratch : generalScratchLength ≤ scratchLength)
    (hfit : sorted = false → slice.length ≤ scratchLength) :
    recursiveFinalDispatch key smallElement minimum scratchLength sorted slice =
      RustDriftFinalSlice.finalDispatch key sorted slice := by
  cases hflag : sorted with
  | true => simp [recursiveFinalDispatch, RustDriftFinalSlice.finalDispatch, hflag]
  | false =>
      simp only [recursiveFinalDispatch, RustDriftFinalSlice.finalDispatch, hflag,
        Bool.false_eq_true, ite_false]
      exact generalEval_eq_wholeModel key smallElement (copiedPivotRefPolicy (T := T))
        minimum scratchLength slice hscratch (hfit hflag)

end RegexRel.RustQuickSortRecursiveCallers
