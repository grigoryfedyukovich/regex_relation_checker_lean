module

public import RegexRel.RustDriftQuicksortWorkspace

@[expose] public section

/-!
# Scratch sufficiency in the exact driftsort discovery

The invariant for deferred leaves is carried from the initial sentinel
through each actual suffix discovery and each selected collapse.
The final tree uses the earlier per-node and whole-run capacity proof.
-/

namespace RegexRel.RustDriftWholeWorkspace

open RustDriftDriver RustDriftDiscovery RustDriftRoot RustDriftOuter RustDriftQuicksortWorkspace

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

def FrontierFits (scratchLength : Nat) (stack : List (TreeCell T)) (prev : MergeTree T) : Prop :=
  (∀ cell ∈ stack, LeavesFit scratchLength cell.tree) ∧ LeavesFit scratchLength prev

theorem collapse_fits (scratchLength : Nat) (depth : RustDriftScheduler.Depth)
    (stack : List (TreeCell T)) (prev : MergeTree T)
    (ready : FrontierFits scratchLength stack prev) :
    let result := collapseTrees scratchLength depth stack prev
    FrontierFits scratchLength result.1 result.2 := by
  induction stack generalizing prev with
  | nil => exact ready
  | cons top tail ih =>
      cases tail with
      | nil => exact ready
      | cons next tail =>
          by_cases hp : depth ≤ top.desiredDepth
          · simp only [collapseTrees, ite_eq_left hp]
            apply ih
            exact ⟨fun cell member => ready.1 cell (List.mem_cons_of_mem top member),
              ready.1 top (List.mem_cons_self ..), ready.2⟩
          · simpa only [collapseTrees, ite_eq_right hp] using ready

theorem normal_fits (scratchLength : Nat) (depth : RustDriftScheduler.Depth)
    (state : TreeState T) (next : MergeTree T)
    (ready : FrontierFits scratchLength state.stack state.prev)
    (created : LeavesFit scratchLength next) :
    let finish := normalTreeStep scratchLength depth next state
    FrontierFits scratchLength finish.stack finish.prev := by
  have merged := collapse_fits scratchLength depth state.stack state.prev ready
  refine ⟨?_, created⟩
  intro cell member
  change cell ∈ ⟨(collapseTrees scratchLength depth state.stack state.prev).2, depth⟩ ::
      (collapseTrees scratchLength depth state.stack state.prev).1 at member
  rcases List.mem_cons.mp member with rfl | member
  · exact merged.2
  · exact merged.1 cell member

theorem discover_preserves_fits (key : T → K) (smallElement eager : Bool)
    (entries : List T) (scratchLength : Nat) (hfit : entries.length < scaleBase)
    (space : entries.length - entries.length / 2 ≤ scratchLength)
    (state : TreeState T) (remaining : List T)
    (head : LoopHead key entries scratchLength state remaining)
    (ready : FrontierFits scratchLength state.stack state.prev) :
    let result := discover key smallElement eager entries scratchLength hfit state remaining head
    FrontierFits scratchLength result.finish.stack result.finish.prev := by
  suffices advance : ∀ length (current : TreeState T) (suffix : List T)
      (currentHead : LoopHead key entries scratchLength current suffix),
      FrontierFits scratchLength current.stack current.prev → suffix.length = length →
      let result := discover key smallElement eager entries scratchLength hfit current suffix currentHead
      FrontierFits scratchLength result.finish.stack result.finish.prev by
    exact advance remaining.length state remaining head ready rfl
  intro length
  induction length using Nat.strongRecOn with
  | ind length ih =>
      intro current suffix currentHead ready exactLength
      cases suffix with
      | nil => simpa only [discover] using ready
      | cons item tail =>
          let nextTree := createRunTree key smallElement entries.length eager (item :: tail)
          let rest := (item :: tail).drop (nextTree.descriptor scratchLength).length
          have shorter : rest.length < length := by
            simp only [rest, List.length_drop]
            have nonempty : 0 < (item :: tail).length := Nat.succ_pos _
            have positive : 0 < (nextTree.descriptor scratchLength).length :=
              createRunTree_length_pos key smallElement entries.length scratchLength eager (item :: tail) nonempty
            exact (Nat.sub_lt nonempty positive).trans_le (Nat.le_of_eq exactLength)
          simp only [discover]
          apply ih rest.length shorter _ rest _ _ rfl
          apply normal_fits
          · exact ready
          · exact created_leaf_fits key smallElement eager entries.length scratchLength (item :: tail) space

theorem whole_workspace (key : T → K) (smallElement eager : Bool)
    (entries : List T) (scratchLength : Nat) (hfit : entries.length < scaleBase)
    (space : entries.length - entries.length / 2 ≤ scratchLength) :
    let result := discover key smallElement eager entries scratchLength hfit initialTreeState entries
      (initial_head key entries scratchLength)
    let root := finalTree scratchLength result.finish
    CallsFit key scratchLength root ∧
      ((root.eval key scratchLength).sorted = false → (root.eval key scratchLength).output.length ≤ scratchLength) := by
  dsimp only
  let result := discover key smallElement eager entries scratchLength hfit initialTreeState entries
    (initial_head key entries scratchLength)
  have seed : FrontierFits scratchLength (initialTreeState (T := T)).stack initialTreeState.prev := by
    constructor
    · intro cell member
      simp [initialTreeState] at member
    · simp [LeavesFit, initialTreeState, dummyTree, dummySegment]
  have finish := discover_preserves_fits key smallElement eager entries scratchLength hfit space
    initialTreeState entries (initial_head key entries scratchLength) seed
  exact all_calls_fit key scratchLength _ (collapse_fits scratchLength RustDriftScheduler.rootDepth
    result.finish.stack result.finish.prev finish).2

end RegexRel.RustDriftWholeWorkspace
