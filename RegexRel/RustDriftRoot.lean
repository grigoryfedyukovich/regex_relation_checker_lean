module

public import RegexRel.RustDriftDriver

@[expose] public section

/-!
# The final root-depth driftsort iteration

The zero-depth iteration collapses every active stack cell into the previous
run and leaves the bottom sentinel. The source pushes the resulting run
before breaking and keeps it for the final sorted/unsorted dispatch.
-/

namespace RegexRel.RustDriftRoot

open RustDriftDriver RustDriftOuter

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

/-- The run retained by the source after the root-depth collapse. -/
def finalTree (scratchLength : Nat) (state : TreeState T) : MergeTree T :=
  (collapseTrees scratchLength RustDriftScheduler.rootDepth state.stack state.prev).2

/-- The actual final push preserves the collapsed run as the top cell. -/
def finalStack (scratchLength : Nat) (state : TreeState T) : List (TreeCell T) :=
  ⟨finalTree scratchLength state, RustDriftScheduler.rootDepth⟩ ::
    (collapseTrees scratchLength RustDriftScheduler.rootDepth state.stack state.prev).1

/-- The pop loop cannot remove a bottom cell. -/
theorem collapseTrees_bottom (scratchLength : Nat) (depth : RustDriftScheduler.Depth)
    (rest : List (TreeCell T)) (bottom : TreeCell T) (prev : MergeTree T) :
    ∃ kept, (collapseTrees scratchLength depth (rest ++ [bottom]) prev).1 =
      kept ++ [bottom] := by
  induction rest generalizing prev with
  | nil => exact ⟨[], rfl⟩
  | cons top rest ih =>
      cases rest with
      | nil =>
          by_cases h : depth ≤ top.desiredDepth
          · exact ⟨[], by simp [collapseTrees, h]⟩
          · exact ⟨[top], by simp [collapseTrees, h]⟩
      | cons next tail =>
          by_cases h : depth ≤ top.desiredDepth
          · obtain ⟨kept, hk⟩ := ih (prev := .node top.tree prev)
            exact ⟨kept, by simpa [collapseTrees, h] using hk⟩
          · exact ⟨top :: next :: tail, by simp [collapseTrees, h]⟩

/-- At final depth zero, the only retained stack cell is the original bottom. -/
theorem collapseTrees_root_bottom (scratchLength : Nat)
    (rest : List (TreeCell T)) (bottom : TreeCell T) (prev : MergeTree T) :
    (collapseTrees scratchLength RustDriftScheduler.rootDepth (rest ++ [bottom]) prev).1 =
      [bottom] := by
  have hshort := RustDriftScheduler.collapse_root_short scratchLength
    ((rest ++ [bottom]).map (TreeCell.descriptor scratchLength))
    (MergeTree.descriptor scratchLength prev)
  rw [← collapseTrees_stack_descriptor] at hshort
  obtain ⟨kept, hk⟩ :=
    collapseTrees_bottom scratchLength RustDriftScheduler.rootDepth rest bottom prev
  rw [hk] at hshort ⊢
  have hz : kept.length = 0 := by simpa using hshort
  have hnil : kept = [] := by simpa using hz
  simp [hnil]

/-- The final push has two initialized cells, the result and the sentinel. -/
theorem finalStack_of_sentinel (scratchLength : Nat) (state : TreeState T)
    (rest : List (TreeCell T)) (sentinelDepth : RustDriftScheduler.Depth)
    (hsentinel : state.stack = rest ++ [⟨dummyTree, sentinelDepth⟩]) :
    finalStack scratchLength state =
      [⟨finalTree scratchLength state, RustDriftScheduler.rootDepth⟩,
        ⟨dummyTree, sentinelDepth⟩] := by
  unfold finalStack
  rw [hsentinel, collapseTrees_root_bottom]

/-- The retained run contains the complete source of the pre-final state.
The sentinel accounts for no input elements. -/
theorem finalTree_source (scratchLength : Nat) (state : TreeState T)
    (rest : List (TreeCell T)) (sentinelDepth : RustDriftScheduler.Depth)
    (hsentinel : state.stack = rest ++ [⟨dummyTree, sentinelDepth⟩]) :
    (finalTree scratchLength state).source = state.source := by
  have hs := collapseTrees_source scratchLength RustDriftScheduler.rootDepth state.stack state.prev
  rw [hsentinel, collapseTrees_root_bottom] at hs
  simpa [finalTree, TreeState.source, hsentinel, stackSource, dummyTree, dummySegment,
    MergeTree.source] using hs

/-- Semantic validity of all leaves in the run forest at a loop head. -/
def ForestValid (key : T → K) (stack : List (TreeCell T)) (prev : MergeTree T) : Prop :=
  (∀ cell ∈ stack, cell.tree.LeavesValid key) ∧ prev.LeavesValid key

/-- Every pop joins adjacent valid subtrees without changing their leaves. -/
theorem collapseTrees_leaves (key : T → K) (scratchLength : Nat)
    (depth : RustDriftScheduler.Depth) (stack : List (TreeCell T)) (prev : MergeTree T)
    (hvalid : ForestValid key stack prev) :
    ForestValid key (collapseTrees scratchLength depth stack prev).1
      (collapseTrees scratchLength depth stack prev).2 := by
  induction stack generalizing prev with
  | nil => exact hvalid
  | cons top rest ih =>
      cases rest with
      | nil => exact hvalid
      | cons next tail =>
          by_cases h : depth ≤ top.desiredDepth
          · have hm : ForestValid key (next :: tail) (.node top.tree prev) :=
              ⟨fun cell hc => hvalid.1 cell (List.mem_cons_of_mem top hc),
                hvalid.1 top (List.mem_cons_self ..), hvalid.2⟩
            simpa [collapseTrees, h] using ih (.node top.tree prev) hm
          · simpa [collapseTrees, h] using hvalid

/-- One global scratch bound discharges every local shorter-side bound.
The induction validates the child outputs before using their lengths. -/
theorem workspace_of_length (key : T → K) (scratchLength : Nat) (tree : MergeTree T)
    (hleaves : tree.LeavesValid key) (hlen : tree.source.length ≤ 2 * scratchLength) :
    tree.Workspace key scratchLength := by
  induction tree with
  | leaf => trivial
  | node left right ihl ihr =>
      simp only [MergeTree.source, List.length_append] at hlen
      have hwl := ihl hleaves.1 (by omega)
      have hwr := ihr hleaves.2 (by omega)
      have hl := (MergeTree.eval_valid key scratchLength left hleaves.1 hwl).length_eq
      have hr := (MergeTree.eval_valid key scratchLength right hleaves.2 hwr).length_eq
      rw [MergeTree.eval_source] at hl hr
      refine ⟨hwl, hwr, ?_⟩
      rw [hl, hr]
      omega

/-- The exact root iteration and final dispatch close the stable sort contract
once the discovered forest accounts for the original input. -/
theorem final_contract (key : T → K) (scratchLength : Nat) (state : TreeState T)
    (entries : List T) (rest : List (TreeCell T)) (sentinelDepth : RustDriftScheduler.Depth)
    (hsentinel : state.stack = rest ++ [⟨dummyTree, sentinelDepth⟩])
    (hvalid : ForestValid key state.stack state.prev) (hsource : state.source = entries)
    (hspace : entries.length - entries.length / 2 ≤ scratchLength) :
    RustStableSmallSort.StableContract key entries
      (driftTreeModel key scratchLength (finalTree scratchLength state)) := by
  have hs := (finalTree_source scratchLength state rest sentinelDepth hsentinel).trans hsource
  have hv : (finalTree scratchLength state).LeavesValid key :=
    (collapseTrees_leaves key scratchLength RustDriftScheduler.rootDepth state.stack state.prev
      hvalid).2
  have hw := workspace_of_length key scratchLength (finalTree scratchLength state) hv (by
    rw [hs]
    omega)
  exact driftTreeModel_input_contract key scratchLength _ entries hv hw hs

end RegexRel.RustDriftRoot
