module

public import RegexRel.RustDriftDeferredWorkspace

@[expose] public section

/-!
# Whole-run scratch space at each deferred quicksort call

An unsorted leaf comes from a bounded deferred creation. An unsorted
internal node can only come from the logical-merge branch that checks
the complete run against scratch. Every subsequent whole-run
quicksort therefore receives sufficient capacity.
-/

namespace RegexRel.RustDriftQuicksortWorkspace

open RustDriftDriver RustDriftOuter RustDriftDeferredWorkspace

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

def LeavesFit (scratchLength : Nat) : MergeTree T → Prop
  | .leaf segment => segment.sorted = false → segment.output.length ≤ scratchLength
  | .node left right => LeavesFit scratchLength left ∧ LeavesFit scratchLength right

theorem created_leaf_fits (key : T → K) (smallElement eager : Bool)
    (wholeLength scratchLength : Nat) (remaining : List T)
    (space : wholeLength - wholeLength / 2 ≤ scratchLength) :
    LeavesFit scratchLength (createRunTree key smallElement wholeLength eager remaining) := by
  change ((createRunTree key smallElement wholeLength eager remaining).eval key scratchLength).sorted = false →
    ((createRunTree key smallElement wholeLength eager remaining).eval key scratchLength).output.length ≤
      scratchLength
  intro unsorted
  let tree := createRunTree key smallElement wholeLength eager remaining
  have valid := MergeTree.eval_valid key scratchLength tree
    (createRunTree_valid key smallElement wholeLength eager remaining) (by trivial)
  have hlen := valid.length_eq
  rw [MergeTree.eval_source] at hlen
  exact hlen.trans_le (created_tree_unsorted_fits key smallElement eager wholeLength scratchLength remaining
    space unsorted)

theorem unsorted_tree_fits (key : T → K) (scratchLength : Nat) (tree : MergeTree T)
    (leaves : LeavesFit scratchLength tree)
    (unsorted : (tree.eval key scratchLength).sorted = false) :
    (tree.eval key scratchLength).output.length ≤ scratchLength := by
  cases tree with
  | leaf segment => exact leaves unsorted
  | node left right =>
      let l := left.eval key scratchLength
      let r := right.eval key scratchLength
      change (mergeResult key scratchLength l r).sorted = false at unsorted
      exact (RustLogicalMergeCorrect.run_deferred (RustInsertionSort.keyLess key)
        (RustQuickSortWhole.quickSortFn key) scratchLength l.output.length
        l.sorted r.sorted (l.output ++ r.output) unsorted).2

def CallsFit (key : T → K) (scratchLength : Nat) : MergeTree T → Prop
  | .leaf _ => True
  | .node left right =>
      let l := left.eval key scratchLength
      let r := right.eval key scratchLength
      (l.sorted = false → l.output.length ≤ scratchLength) ∧
        (r.sorted = false → r.output.length ≤ scratchLength) ∧
        CallsFit key scratchLength left ∧ CallsFit key scratchLength right

/-- Covers the conditional left/right calls during every merge and the
whole-run final call, using the same resulting tree and actual input lengths. -/
theorem all_calls_fit (key : T → K) (scratchLength : Nat) (tree : MergeTree T)
    (leaves : LeavesFit scratchLength tree) :
    CallsFit key scratchLength tree ∧
      ((tree.eval key scratchLength).sorted = false →
        (tree.eval key scratchLength).output.length ≤ scratchLength) := by
  refine ⟨?_, unsorted_tree_fits key scratchLength tree leaves⟩
  induction tree with
  | leaf => trivial
  | node left right ihLeft ihRight =>
      exact ⟨unsorted_tree_fits key scratchLength left leaves.1,
        unsorted_tree_fits key scratchLength right leaves.2, ihLeft leaves.1, ihRight leaves.2⟩

end RegexRel.RustDriftQuicksortWorkspace
