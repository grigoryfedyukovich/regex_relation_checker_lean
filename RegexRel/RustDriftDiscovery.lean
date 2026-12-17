module

public import RegexRel.RustDriftRoot

@[expose] public section

/-!
# Complete suffix-driven run discovery

At each recursive call the semantic run forest accounts for the prefix ending
at the source scan index. The run creator receives exactly the remaining
suffix. Its positive run length strictly decreases that suffix.
-/

namespace RegexRel.RustDriftDiscovery

open RustDriftDriver RustDriftRoot RustDriftOuter

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

def HasSentinel (state : TreeState T) : Prop :=
  ∃ (rest : List (TreeCell T)) (depth : RustDriftScheduler.Depth),
    state.stack = rest ++ [⟨dummyTree, depth⟩]

structure LoopHead (key : T → K) (entries : List T) (scratchLength : Nat)
    (state : TreeState T) (remaining : List T) : Prop where
  valid : state.Valid scratchLength
  leaves : ForestValid key state.stack state.prev
  bottom : (state.stack = [] ∧ state.prev = dummyTree ∧ state.scan = 0) ∨ HasSentinel state
  partition : state.source ++ remaining = entries

theorem stackSource_length (scratchLength : Nat) (stack : List (TreeCell T)) :
    (stackSource stack).length = RustDriftScheduler.stackRunLength
      (stack.map (TreeCell.descriptor scratchLength)) := by
  induction stack with
  | nil => rfl
  | cons top rest ih =>
      rw [stackSource_cons, List.length_append, ih, List.map_cons,
        RustDriftScheduler.stackRunLength_cons]
      change _ = (MergeTree.descriptor scratchLength top.tree).length + _
      rw [treeDescriptor_length]
      exact Nat.add_comm _ _

theorem source_length_eq_scan (scratchLength : Nat) (state : TreeState T)
    (hvalid : state.Valid scratchLength) : state.source.length = state.scan := by
  unfold TreeState.source
  rw [List.length_append, stackSource_length scratchLength,
    ← treeDescriptor_length scratchLength state.prev]
  exact (show (state.descriptor scratchLength).Valid from hvalid).2

/-- The supplied suffix is the exact input slice starting at the current scan. -/
theorem LoopHead.remaining_at_scan {key : T → K} {entries remaining : List T}
    {scratchLength : Nat} {state : TreeState T}
    (h : LoopHead key entries scratchLength state remaining) :
    entries.drop state.scan = remaining := by
  rw [← source_length_eq_scan scratchLength state h.valid, ← h.partition]
  exact List.drop_left

theorem LoopHead.scan_add_remaining {key : T → K} {entries remaining : List T}
    {scratchLength : Nat} {state : TreeState T}
    (h : LoopHead key entries scratchLength state remaining) :
    state.scan + remaining.length = entries.length := by
  rw [← source_length_eq_scan scratchLength state h.valid, ← List.length_append, h.partition]

theorem initial_head (key : T → K) (entries : List T) (scratchLength : Nat) :
    LoopHead key entries scratchLength initialTreeState entries := by
  refine ⟨initialTreeState_valid _, ⟨?_, ?_⟩, Or.inl ⟨rfl, rfl, rfl⟩, rfl⟩
  · simp [initialTreeState]
  · exact ⟨List.Perm.refl _, fun _ => List.Pairwise.nil, fun _ => rfl⟩

theorem normalStep_hasSentinel (scratchLength : Nat) (depth : RustDriftScheduler.Depth)
    (next : MergeTree T) (state : TreeState T)
    (h : (state.stack = [] ∧ state.prev = dummyTree ∧ state.scan = 0) ∨ HasSentinel state) :
    HasSentinel (normalTreeStep scratchLength depth next state) := by
  rcases h with ⟨hstack, hprev, _⟩ | ⟨rest, sentinelDepth, hbottom⟩
  · exact ⟨[], depth, by simp [normalTreeStep, hstack, hprev, collapseTrees]⟩
  · obtain ⟨kept, hkept⟩ :=
      collapseTrees_bottom scratchLength depth rest ⟨dummyTree, sentinelDepth⟩ state.prev
    rw [← hbottom] at hkept
    let top : TreeCell T := ⟨(collapseTrees scratchLength depth state.stack state.prev).2, depth⟩
    refine ⟨top :: kept, sentinelDepth, ?_⟩
    change top :: (collapseTrees scratchLength depth state.stack state.prev).1 =
      (top :: kept) ++ [⟨dummyTree, sentinelDepth⟩]
    rw [hkept, List.cons_append]

theorem normalStep_forestValid (key : T → K) (scratchLength : Nat)
    (depth : RustDriftScheduler.Depth) (next : MergeTree T) (state : TreeState T)
    (h : ForestValid key state.stack state.prev) (hnext : next.LeavesValid key) :
    let stepped := normalTreeStep scratchLength depth next state
    ForestValid key stepped.stack stepped.prev := by
  have hcollapsed := collapseTrees_leaves key scratchLength depth state.stack state.prev h
  refine ⟨?_, hnext⟩
  intro cell hcell
  change cell ∈ ⟨(collapseTrees scratchLength depth state.stack state.prev).2, depth⟩ ::
    (collapseTrees scratchLength depth state.stack state.prev).1 at hcell
  rcases List.mem_cons.mp hcell with rfl | htail
  · exact hcollapsed.2
  · exact hcollapsed.1 cell htail

theorem createRunTree_source (key : T → K) (smallElement : Bool) (wholeLength scratchLength : Nat)
    (eager : Bool) (entries : List T) :
    (createRunTree key smallElement wholeLength eager entries).source =
      entries.take (MergeTree.descriptor scratchLength
        (createRunTree key smallElement wholeLength eager entries)).length := by
  rw [createRunTree_descriptor]
  rfl

/-- Checked result of consuming the entire remaining input. -/
structure Discovery (key : T → K) (entries : List T) (scratchLength : Nat) (start : TreeState T) where
  finish : TreeState T
  trace : Trace entries.length scratchLength start finish
  closed : LoopHead key entries scratchLength finish []

/-- Source-shaped recursion across the exact input suffix. Only the current
iteration's discovered run determines the next scan and merge-tree step. -/
def discover (key : T → K) (smallElement eager : Bool) (entries : List T) (scratchLength : Nat)
    (hfit : entries.length < scaleBase) (state : TreeState T) :
    (remaining : List T) → LoopHead key entries scratchLength state remaining →
      Discovery key entries scratchLength state
  | [], hhead => ⟨state, .done state, hhead⟩
  | item :: tail, hhead => by
      let suffix := item :: tail
      let tree := createRunTree key smallElement entries.length eager suffix
      let length := (MergeTree.descriptor scratchLength tree).length
      have hpositive : 0 < suffix.length := Nat.succ_pos _
      have hsum : state.scan + suffix.length = entries.length := hhead.scan_add_remaining
      have hbounds : StepBounds entries.length scratchLength state tree :=
        createRunTree_stepBounds key smallElement entries.length scratchLength eager
          suffix state hfit hpositive hsum.le
      have hrun : 0 < length :=
        createRunTree_length_pos key smallElement entries.length scratchLength eager suffix hpositive
      let stepped := driverStep entries.length scratchLength tree state hbounds
      let rest := suffix.drop length
      have hshort : rest.length < suffix.length := by
        change (suffix.drop length).length < suffix.length
        rw [List.length_drop]
        omega
      have hpartition : stepped.source ++ rest = entries := by
        rw [show stepped.source = state.source ++ tree.source from
          driverStep_source entries.length scratchLength tree state hbounds]
        rw [show tree.source = suffix.take length from
          createRunTree_source key smallElement entries.length scratchLength eager suffix]
        change (state.source ++ suffix.take length) ++ suffix.drop length = entries
        rw [List.append_assoc, List.take_append_drop]
        exact hhead.partition
      have hnext : LoopHead key entries scratchLength stepped rest := {
        valid := driverStep_valid entries.length scratchLength tree state hbounds hhead.valid
        leaves := normalStep_forestValid key scratchLength _ tree state hhead.leaves
          (createRunTree_valid key smallElement entries.length eager suffix)
        bottom := Or.inr (normalStep_hasSentinel scratchLength _ tree state hhead.bottom)
        partition := hpartition
      }
      let result := discover key smallElement eager entries scratchLength hfit stepped rest hnext
      exact ⟨result.finish, .step tree hbounds result.trace, result.closed⟩
termination_by remaining => remaining.length
decreasing_by exact hshort

theorem Discovery.complete_source {key : T → K} {entries : List T} {scratchLength : Nat}
    {start : TreeState T} (result : Discovery key entries scratchLength start) :
    result.finish.source = entries := by
  simpa using result.closed.partition

theorem Discovery.final_sentinel {key : T → K} {entries : List T} {scratchLength : Nat}
    {start : TreeState T} (result : Discovery key entries scratchLength start)
    (hpositive : 0 < entries.length) : HasSentinel result.finish := by
  rcases result.closed.bottom with ⟨_, _, hzero⟩ | hsentinel
  · have hsum := result.closed.scan_add_remaining
    simp [hzero] at hsum
    omega
  · exact hsentinel

/-- Full successful source-level driver including the short-input return
and the final unsorted-root quicksort. -/
def sortModel (key : T → K) (smallElement eager : Bool) (entries : List T) (scratchLength : Nat)
    (hfit : entries.length < scaleBase) : List T :=
  if entries.length < 2 then entries
  else
    let result := discover key smallElement eager entries scratchLength hfit
      initialTreeState entries (initial_head key entries scratchLength)
    driftTreeModel key scratchLength (finalTree scratchLength result.finish)

theorem sortModel_contract (key : T → K) (smallElement eager : Bool) (entries : List T)
    (scratchLength : Nat) (hfit : entries.length < scaleBase)
    (hspace : entries.length - entries.length / 2 ≤ scratchLength) :
    RustStableSmallSort.StableContract key entries
      (sortModel key smallElement eager entries scratchLength hfit) := by
  unfold sortModel
  split
  · rename_i hshort
    exact ⟨List.Perm.refl _, RustStableSmallSort.short_pairwise key entries hshort, fun _ => rfl⟩
  · rename_i hlong
    let result := discover key smallElement eager entries scratchLength hfit
      initialTreeState entries (initial_head key entries scratchLength)
    obtain ⟨rest, depth, hbottom⟩ := result.final_sentinel (by omega)
    exact final_contract key scratchLength result.finish entries rest depth hbottom result.closed.leaves
      result.complete_source hspace

end RegexRel.RustDriftDiscovery
