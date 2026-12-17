module

public import RegexRel.RustDriftRunWindow

@[expose] public section

/-!
# The finished driftsort slice and final dispatch

After discovery consumes the full input, root collapse leaves the empty
sentinel and the single materialized previous run. When that run's flag
is clear, the source's final whole-slice quicksort consumes that same list.
-/

namespace RegexRel.RustDriftFinalSlice

open RustDriftDriver RustDriftDiscovery RustDriftRoot RustDriftOuter
open RustDriftMutableSlice RustDriftRunWindow RustStableSmallSort

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

theorem collapsedRoot_output (key : T → K) (scratchLength : Nat)
    (state : TreeState T) (sentinel : HasSentinel state) :
    collapsedOutput key scratchLength state RustDriftScheduler.rootDepth =
      treeOutput key scratchLength (finalTree scratchLength state) := by
  obtain ⟨rest, depth, hbottom⟩ := sentinel
  have hstack : (collapseTrees scratchLength RustDriftScheduler.rootDepth state.stack state.prev).1 =
      [⟨dummyTree, depth⟩] := by
    rw [hbottom, collapseTrees_root_bottom]
  simp [collapsedOutput, hstack, scannedOutput, stackOutput, treeOutput, dummyTree, dummySegment,
    MergeTree.eval, finalTree]

def finalDispatch (key : T → K) (sorted : Bool) (slice : List T) : List T :=
  if sorted then slice else RustQuickSortWhole.wholeModel key slice

/-- The stable result is the value-list slice produced by the actual root
collapse followed by the corresponding final dispatch on that same slice. -/
theorem discoveredFinalSlice_contract {key : T → K} {entries : List T} {scratchLength : Nat}
    {start : TreeState T}
    (discovery : Discovery key entries scratchLength start)
    (positive : 0 < entries.length)
    (space : entries.length - entries.length / 2 ≤ scratchLength) :
    let tree := finalTree scratchLength discovery.finish
    let slice := collapsedOutput key scratchLength discovery.finish RustDriftScheduler.rootDepth
    slice.length = entries.length ∧
      StableContract key entries
        (finalDispatch key (tree.eval key scratchLength).sorted slice) := by
  dsimp only
  have sentinel := discovery.final_sentinel positive
  constructor
  · rw [collapsedOutput_length discovery.closed space]
    simpa using discovery.closed.scan_add_remaining
  · rw [collapsedRoot_output key scratchLength discovery.finish sentinel]
    obtain ⟨rest, depth, hbottom⟩ := sentinel
    have contract := final_contract key scratchLength discovery.finish entries rest depth
      hbottom discovery.closed.leaves discovery.complete_source space
    cases flag : ((finalTree scratchLength discovery.finish).eval key scratchLength).sorted <;>
      simpa [driftTreeModel, finalizeSegment, finalDispatch, treeOutput, flag] using contract

end RegexRel.RustDriftFinalSlice
