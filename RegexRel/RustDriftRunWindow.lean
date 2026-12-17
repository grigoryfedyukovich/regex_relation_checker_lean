module

public import RegexRel.RustDriftMutableSlice

@[expose] public section

/-!
# Current slice at each ordinary driftsort discovery step

The source discovers and writes the next run before collapsing earlier
runs. The newly materialized suffix is framed by all those earlier
merges. Pushing the collapsed previous run describes the next loop head.
-/

namespace RegexRel.RustDriftRunWindow

open RustDriftDriver RustDriftDiscovery RustDriftRoot RustDriftOuter RustDriftMutableSlice

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

def scannedOutput (key : T → K) (scratchLength : Nat)
    (stack : List (TreeCell T)) (prev : MergeTree T) : List T :=
  stackOutput key scratchLength stack ++ treeOutput key scratchLength prev

private theorem scannedOutput_length (key : T → K) (scratchLength scan : Nat)
    (stack : List (TreeCell T)) (prev : MergeTree T)
    (valid : ForestValid key stack prev)
    (mass : (stackSource stack).length + prev.source.length = scan)
    (space : scan ≤ 2 * scratchLength) :
    (scannedOutput key scratchLength stack prev).length = scan := by
  unfold scannedOutput
  rw [List.length_append, stackOutput_length key scratchLength stack valid.1 (by omega),
    treeOutput_length key scratchLength prev valid.2 (by omega)]
  exact mass

def collapsedOutput (key : T → K) (scratchLength : Nat)
    (state : TreeState T) (depth : RustDriftScheduler.Depth) : List T :=
  let collapsed := collapseTrees scratchLength depth state.stack state.prev
  scannedOutput key scratchLength collapsed.1 collapsed.2

theorem collapsedOutput_length {key : T → K} {entries remaining : List T}
    {scratchLength : Nat} {state : TreeState T}
    (head : LoopHead key entries scratchLength state remaining)
    (space : entries.length - entries.length / 2 ≤ scratchLength)
    (depth : RustDriftScheduler.Depth) :
    (collapsedOutput key scratchLength state depth).length = state.scan := by
  let collapsed := collapseTrees scratchLength depth state.stack state.prev
  have hmass : (stackSource collapsed.1).length + collapsed.2.source.length = state.scan := by
    have merged := congrArg List.length (collapseTrees_source scratchLength depth state.stack state.prev)
    simp only [List.length_append] at merged
    exact merged.trans (by
      simpa only [TreeState.source, List.length_append] using
        source_length_eq_scan scratchLength state head.valid)
  have hpart := head.scan_add_remaining
  exact scannedOutput_length key scratchLength state.scan collapsed.1 collapsed.2
    (collapseTrees_leaves key scratchLength depth state.stack state.prev head.leaves) hmass (by omega)

/-- Discovery writes the next run first. The subsequent pop loop touches
only its earlier windows, retaining that whole new suffix. -/
theorem discovery_run_window {key : T → K} {entries remaining : List T}
    {scratchLength : Nat} {state : TreeState T}
    (head : LoopHead key entries scratchLength state remaining)
    (space : entries.length - entries.length / 2 ≤ scratchLength)
    (smallElement eager : Bool)
    (bounds : StepBounds entries.length scratchLength state
      (createRunTree key smallElement entries.length eager remaining)) :
    let tree := createRunTree key smallElement entries.length eager remaining
    let depth := stepDepth entries.length scratchLength state tree bounds
    let width := tree.source.length
    let initial := currentSlice key scratchLength state.stack state.prev remaining
    let suffix := treeOutput key scratchLength tree ++ remaining.drop width
    let stepped := driverStep entries.length scratchLength tree state bounds
    window initial state.scan width = tree.source ∧
      replaceWindow initial state.scan (state.scan + width) (treeOutput key scratchLength tree) =
        scannedOutput key scratchLength state.stack state.prev ++ suffix ∧
      CollapseWindows key scratchLength state.scan suffix depth state.stack state.prev ∧
      collapsedOutput key scratchLength state depth ++ suffix =
        currentSlice key scratchLength stepped.stack stepped.prev (remaining.drop width) := by
  dsimp only
  let tree := createRunTree key smallElement entries.length eager remaining
  let earlier := scannedOutput key scratchLength state.stack state.prev
  have hm : (stackSource state.stack).length + state.prev.source.length = state.scan := by
    simpa only [TreeState.source, List.length_append] using source_length_eq_scan scratchLength state head.valid
  have hpart := head.scan_add_remaining
  have hspace : state.scan ≤ 2 * scratchLength := by omega
  have hlen : earlier.length = state.scan :=
    scannedOutput_length key scratchLength state.scan state.stack state.prev head.leaves hm hspace
  have hsource : remaining.take tree.source.length = tree.source := by
    have h := createRunTree_source key smallElement entries.length scratchLength eager remaining
    rw [treeDescriptor_length] at h
    exact h.symm
  refine ⟨?_, ?_, collapseWindows_of_mass key scratchLength state.scan _ _ _ _ head.leaves hm hspace, ?_⟩
  · change window (earlier ++ remaining) state.scan tree.source.length = tree.source
    rw [← hlen]
    unfold window
    rw [List.drop_left]
    exact hsource
  · change replaceWindow (earlier ++ remaining) state.scan (state.scan + tree.source.length)
      (treeOutput key scratchLength tree) = _
    unfold replaceWindow
    rw [← hlen, List.take_left, List.drop_length_add_append, List.append_assoc]
  · simp only [driverStep, normalTreeStep, collapsedOutput, scannedOutput, currentSlice,
      stackOutput, List.append_assoc]

end RegexRel.RustDriftRunWindow
