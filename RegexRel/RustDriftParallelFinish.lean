module

public import RegexRel.RustDriftParallelDriver

@[expose] public section

/-!
# Independent numeric discovery through final-root dispatch

The executable wrapper runs the independent ordinary discovery, then invokes
the checked array collapse-and-push at root depth. The terminal record keeps
the arrays, active count, and scan; the root descriptor is observed from slot
one instead of retaining the ordinary loop's previous-descriptor field.

The root correspondence assumes positive input, which supplies the sentinel.
The stable-entry specialization below applies to the source's large-input
branch. Empty and small stable-entry returns remain the existing entry paths.
The final dispatcher consumes a supplied slice and the sorted flag read from
the actual root descriptor. Independent payload movement, raw memory and
unwinding remain separate refinements.
-/

namespace RegexRel.RustDriftParallelFinish

open RustDriftDriver RustDriftOuter RustDriftRoot RustDriftDiscovery
open RustDriftParallelStack RustDriftFinalSlice
open RustDriftParallelOps (Arrays)

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

/-- The numeric state after the root push. The root itself is read from the
arrays; there is no stale ordinary-loop previous-descriptor field. -/
structure Finished where
  arrays : Arrays
  active : Nat
  scan : Nat

/-- Execute the final checked collapse-and-push using only numeric state. -/
def finish (scratch : Nat) (state : RustDriftParallelDriver.State) :
    Option Finished :=
  match RustDriftParallelCollapse.collapseAndPush scratch
      RustDriftScheduler.rootDepth state.arrays state.active state.prev with
  | none => none
  | some (arrays, active) => some ⟨arrays, active, state.scan⟩

/-- Ordinary discovery followed by the independent final-root operation.
The root contracts below concern positive inputs. -/
def run (key : T → K) (smallElement eager : Bool) (entries : List T)
    (scratch : Nat) : Option Finished :=
  match RustDriftParallelDriver.run key smallElement eager entries scratch with
  | none => none
  | some state => finish scratch state

/-- Select the final value-list branch from the root descriptor actually read
at slot one. The caller supplies the materialized slice; an unexpected active
count or a missing paired root observation rejects the dispatch. -/
def dispatch (key : T → K) (finished : Finished) (slice : List T) :
    Option (List T) :=
  if finished.active = 2 then
    match RustDriftParallelOps.read finished.arrays 1 with
    | none => none
    | some (root, _) => some (finalDispatch key root.sorted slice)
  else none

/-- Semantic final replay is exactly one write at the independently computed
root index. Every other physical slot is retained. -/
theorem finishArrays_eq_write (scratch : Nat) (arrays : Arrays)
    (state : TreeState T) (sentinel : HasSentinel state) :
    RustDriftParallelReplay.finishArrays scratch arrays state =
      RustDriftParallelOps.write arrays 1
        (MergeTree.descriptor scratch (finalTree scratch state))
        RustDriftScheduler.rootDepth := by
  change RustDriftParallelOps.write arrays
      (collapseTrees scratch RustDriftScheduler.rootDepth state.stack state.prev).1.length
      (MergeTree.descriptor scratch (finalTree scratch state))
      RustDriftScheduler.rootDepth = _
  rw [(RustDriftStackAccess.final_push_index scratch state sentinel).1]

/-- A represented pre-final state executes the root push and returns the
numeric terminal state with two active cells and the same scan. -/
theorem finish_eq_write (scratch : Nat) (arrays : Arrays) (state : TreeState T)
    (sentinel : HasSentinel state)
    (initialized : ParallelInitialized scratch arrays.1 arrays.2 state.stack) :
    finish scratch (RustDriftParallelDriver.stateView scratch arrays state) =
      some ⟨RustDriftParallelOps.write arrays 1
        (MergeTree.descriptor scratch (finalTree scratch state))
        RustDriftScheduler.rootDepth, 2, state.scan⟩ := by
  let emit : Option (Arrays × Nat) → Option Finished := fun result =>
    match result with
    | none => none
    | some (updated, active) => some ⟨updated, active, state.scan⟩
  exact congrArg emit
    (RustDriftParallelCollapse.final_root scratch arrays state sentinel initialized)

/-- Independent finalization agrees with the complete semantic array replay,
including all inactive cells. -/
theorem finish_eq_replay (scratch : Nat) (arrays : Arrays) (state : TreeState T)
    (sentinel : HasSentinel state)
    (initialized : ParallelInitialized scratch arrays.1 arrays.2 state.stack) :
    finish scratch (RustDriftParallelDriver.stateView scratch arrays state) =
      some ⟨RustDriftParallelReplay.finishArrays scratch arrays state, 2, state.scan⟩ := by
  rw [finishArrays_eq_write scratch arrays state sentinel]
  exact finish_eq_write scratch arrays state sentinel initialized

/-- Final replay represents the exact root-plus-sentinel stack in both arrays. -/
theorem finishArrays_initialized (scratch : Nat) (arrays : Arrays)
    (state : TreeState T) (sentinel : HasSentinel state)
    (initialized : ParallelInitialized scratch arrays.1 arrays.2 state.stack) :
    let updated := RustDriftParallelReplay.finishArrays scratch arrays state
    ParallelInitialized scratch updated.1 updated.2 (finalStack scratch state) := by
  dsimp only
  rw [finishArrays_eq_write scratch arrays state sentinel]
  exact RustDriftParallelCollapse.final_root_initialized
    scratch arrays state sentinel initialized

/-- The terminal root read sees the descriptor and root depth written at slot
one; both bounds follow from the existing initialization invariant. -/
theorem finishArrays_read (scratch : Nat) (arrays : Arrays)
    (state : TreeState T) (sentinel : HasSentinel state)
    (initialized : ParallelInitialized scratch arrays.1 arrays.2 state.stack) :
    RustDriftParallelOps.read
        (RustDriftParallelReplay.finishArrays scratch arrays state) 1 =
      some (MergeTree.descriptor scratch (finalTree scratch state),
        RustDriftScheduler.rootDepth) := by
  rw [finishArrays_eq_write scratch arrays state sentinel]
  have runBound : 1 < arrays.1.length := by
    rw [initialized.runCapacity]
    omega
  have depthBound : 1 < arrays.2.length := by
    rw [initialized.depthCapacity]
    omega
  exact RustDriftParallelOps.read_write arrays 1
    (MergeTree.descriptor scratch (finalTree scratch state))
    RustDriftScheduler.rootDepth runBound depthBound

/-- Finalization frames every physical cell except the root destination. -/
theorem finishArrays_frames (scratch : Nat) (arrays : Arrays)
    (state : TreeState T) (sentinel : HasSentinel state)
    (query : Nat) (other : query ≠ 1) :
    let updated := RustDriftParallelReplay.finishArrays scratch arrays state
    updated.1[query]? = arrays.1[query]? ∧ updated.2[query]? = arrays.2[query]? := by
  dsimp only
  rw [finishArrays_eq_write scratch arrays state sentinel]
  exact RustDriftParallelOps.write_frames arrays 1
    (MergeTree.descriptor scratch (finalTree scratch state))
    RustDriftScheduler.rootDepth query other

/-- Positive-input execution completes independent discovery and the final
root push with exactly the accepted replay arrays and a complete scan. -/
theorem run_eq_replay (key : T → K) (smallElement eager : Bool) (entries : List T)
    (scratch : Nat) (fits : entries.length < scaleBase)
    (positive : 0 < entries.length) :
    let discovery := discover key smallElement eager entries scratch fits
      initialTreeState entries (initial_head key entries scratch)
    let ordinary := RustDriftParallelReplay.applyTrace discovery.trace RustDriftParallelOps.empty
    let updated := RustDriftParallelReplay.finishArrays scratch ordinary discovery.finish
    run key smallElement eager entries scratch = some ⟨updated, 2, entries.length⟩ := by
  dsimp only
  let discovery := discover key smallElement eager entries scratch fits
    initialTreeState entries (initial_head key entries scratch)
  let ordinary := RustDriftParallelReplay.applyTrace discovery.trace RustDriftParallelOps.empty
  let updated := RustDriftParallelReplay.finishArrays scratch ordinary discovery.finish
  have accepted := RustDriftParallelDriver.loop_discovery_contract
    key smallElement eager entries scratch fits entries.length
    initialTreeState entries (initial_head key entries scratch) RustDriftParallelOps.empty
    (Nat.le_refl _) (RustDriftParallelOps.empty_initialized scratch)
  have initialized :
      ParallelInitialized scratch ordinary.1 ordinary.2 discovery.finish.stack :=
    accepted.2
  have discovered : RustDriftParallelDriver.run key smallElement eager entries scratch =
      some (RustDriftParallelDriver.stateView scratch ordinary discovery.finish) :=
    RustDriftParallelDriver.run_eq_discover key smallElement eager entries scratch fits
  have completed :
      finish scratch (RustDriftParallelDriver.stateView scratch ordinary discovery.finish) =
        some ⟨updated, 2, discovery.finish.scan⟩ :=
    finish_eq_replay scratch ordinary discovery.finish
      (discovery.final_sentinel positive) initialized
  have scanned : discovery.finish.scan = entries.length := by
    have count := discovery.closed.scan_add_remaining
    simpa only [List.length_nil, Nat.add_zero] using count
  change run key smallElement eager entries scratch = some ⟨updated, 2, entries.length⟩
  calc
    run key smallElement eager entries scratch =
        finish scratch (RustDriftParallelDriver.stateView scratch ordinary discovery.finish) := by
      rw [run, discovered]
    _ = some ⟨updated, 2, discovery.finish.scan⟩ := completed
    _ = some ⟨updated, 2, entries.length⟩ :=
      congrArg (fun scan => some (Finished.mk updated 2 scan)) scanned

/-- Complete numeric execution preserves the final representation and both
capacities, exposes the root at slot one, and changes no other final-push cell. -/
theorem run_contract (key : T → K) (smallElement eager : Bool) (entries : List T)
    (scratch : Nat) (fits : entries.length < scaleBase)
    (positive : 0 < entries.length) :
    let discovery := discover key smallElement eager entries scratch fits
      initialTreeState entries (initial_head key entries scratch)
    let ordinary := RustDriftParallelReplay.applyTrace discovery.trace RustDriftParallelOps.empty
    let updated := RustDriftParallelReplay.finishArrays scratch ordinary discovery.finish
    run key smallElement eager entries scratch = some ⟨updated, 2, entries.length⟩ ∧
      ParallelInitialized scratch updated.1 updated.2 (finalStack scratch discovery.finish) ∧
      updated.1.length = 66 ∧ updated.2.length = 66 ∧
      RustDriftParallelOps.read updated 1 =
        some (MergeTree.descriptor scratch (finalTree scratch discovery.finish),
          RustDriftScheduler.rootDepth) ∧
      (∀ query, query ≠ 1 →
        updated.1[query]? = ordinary.1[query]? ∧ updated.2[query]? = ordinary.2[query]?) := by
  dsimp only
  let discovery := discover key smallElement eager entries scratch fits
    initialTreeState entries (initial_head key entries scratch)
  let ordinary := RustDriftParallelReplay.applyTrace discovery.trace RustDriftParallelOps.empty
  let updated := RustDriftParallelReplay.finishArrays scratch ordinary discovery.finish
  have accepted := RustDriftParallelDriver.loop_discovery_contract
    key smallElement eager entries scratch fits entries.length
    initialTreeState entries (initial_head key entries scratch) RustDriftParallelOps.empty
    (Nat.le_refl _) (RustDriftParallelOps.empty_initialized scratch)
  have ordinaryInitialized :
      ParallelInitialized scratch ordinary.1 ordinary.2 discovery.finish.stack :=
    accepted.2
  have sentinel : HasSentinel discovery.finish := discovery.final_sentinel positive
  have initialized :
      ParallelInitialized scratch updated.1 updated.2 (finalStack scratch discovery.finish) :=
    finishArrays_initialized scratch ordinary discovery.finish sentinel ordinaryInitialized
  refine ⟨run_eq_replay key smallElement eager entries scratch fits positive,
    initialized, initialized.runCapacity, initialized.depthCapacity, ?_, ?_⟩
  · exact finishArrays_read scratch ordinary discovery.finish sentinel ordinaryInitialized
  · intro query other
    exact finishArrays_frames scratch ordinary discovery.finish sentinel query other


open RustDriftFinalSlice RustDriftRunWindow RustStableEntryWorkspace RustStableSmallSort

/-- The final dispatch uses the sorted flag obtained from the actual root
read, once the numeric state has the required two-cell final prefix. -/
theorem dispatch_of_read (key : T → K) (finished : Finished) (slice : List T)
    (rootRun : RustDriftScheduler.Run) (depth : RustDriftScheduler.Depth)
    (active : finished.active = 2)
    (observed : RustDriftParallelOps.read finished.arrays 1 = some (rootRun, depth)) :
    dispatch key finished slice = some (finalDispatch key rootRun.sorted slice) := by
  unfold dispatch
  rw [if_pos active, observed]

/-- Under the source merge workspace bound, the final numeric descriptor
has the full input length and the same sorted flag as the evaluated root. -/
theorem discovery_root_descriptor
    {key : T → K} {entries : List T} {scratch : Nat}
    {start : TreeState T}
    (discovery : Discovery key entries scratch start)
    (positive : 0 < entries.length)
    (space : entries.length - entries.length / 2 ≤ scratch) :
    let root := finalTree scratch discovery.finish
    (MergeTree.descriptor scratch root).length = entries.length ∧
      (MergeTree.descriptor scratch root).sorted =
        (root.eval key scratch).sorted := by
  dsimp only
  let root := finalTree scratch discovery.finish
  obtain ⟨rest, depth, bottom⟩ := discovery.final_sentinel positive
  have source : root.source = entries :=
    (finalTree_source scratch discovery.finish rest depth bottom).trans
      discovery.complete_source
  have leaves : root.LeavesValid key :=
    (collapseTrees_leaves key scratch RustDriftScheduler.rootDepth
      discovery.finish.stack discovery.finish.prev discovery.closed.leaves).2
  have workspace : root.Workspace key scratch :=
    workspace_of_length key scratch root leaves (by
      rw [source]
      omega)
  constructor
  · rw [treeDescriptor_length, source]
  · exact (congrArg RustDriftScheduler.Run.sorted
      (MergeTree.eval_descriptor key scratch root leaves workspace)).symm

/-- On the ordinary large-input stable-entry branch, the independently
computed and read numeric root selects the accepted final dispatch on the
semantic collapsed slice. The slice remains a supplied value-model boundary;
the numeric controller does not claim to execute its payload transfers. -/
theorem run_stable_entry (key : T → K) (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (entries : List T)
    (positiveSize : 0 < elementBytes) (large : 20 < entries.length)
    (fits : entries.length < scaleBase)
    (heap : stackCapacity elementBytes < requested entries.length elementBytes →
      requested entries.length elementBytes ≤ heapCapacity) :
    let scratch := selected entries.length elementBytes heapCapacity
    let eager := decide (entries.length ≤ generalThreshold * 2)
    let discovery := RustDriftDiscovery.discover key smallElement eager entries scratch fits
      initialTreeState entries (initial_head key entries scratch)
    let root := finalTree scratch discovery.finish
    let slice := collapsedOutput key scratch discovery.finish RustDriftScheduler.rootDepth
    ∃ finished,
      run key smallElement eager entries scratch = some finished ∧
      finished.active = 2 ∧ finished.scan = entries.length ∧
      ParallelInitialized scratch finished.arrays.1 finished.arrays.2
        (finalStack scratch discovery.finish) ∧
      finished.arrays.1.length = 66 ∧ finished.arrays.2.length = 66 ∧
      RustDriftParallelOps.read finished.arrays 1 =
        some (MergeTree.descriptor scratch root, RustDriftScheduler.rootDepth) ∧
      (MergeTree.descriptor scratch root).length = entries.length ∧
      slice.length = entries.length ∧
      dispatch key finished slice =
        some (RustQuickSortRecursiveEntry.recursiveNormalEntry key smallElement
          elementBytes heapCapacity entries fits) ∧
      StableContract key entries
        (RustQuickSortRecursiveEntry.recursiveNormalEntry key smallElement
          elementBytes heapCapacity entries fits) := by
  dsimp only
  let scratch := selected entries.length elementBytes heapCapacity
  let eager := decide (entries.length ≤ generalThreshold * 2)
  let discovery := RustDriftDiscovery.discover key smallElement eager entries scratch fits
    initialTreeState entries (initial_head key entries scratch)
  let root := finalTree scratch discovery.finish
  let slice := collapsedOutput key scratch discovery.finish RustDriftScheduler.rootDepth
  let ordinary := RustDriftParallelReplay.applyTrace discovery.trace RustDriftParallelOps.empty
  let updated := RustDriftParallelReplay.finishArrays scratch ordinary discovery.finish
  have positive : 0 < entries.length := by omega
  have space : entries.length - entries.length / 2 ≤ scratch :=
    le_trans (Nat.le_max_left _ _)
      (selected_covers_drift entries.length elementBytes heapCapacity heap)
  obtain ⟨runExact, initialized, runCapacity, depthCapacity, rootRead, _frames⟩ :=
    run_contract key smallElement eager entries scratch fits positive
  have descriptorFacts := discovery_root_descriptor discovery positive space
  have sliceFacts := discoveredFinalSlice_contract discovery positive space
  obtain ⟨_runSlot, _depthSlot, _runCapacity, _depthCapacity, entryEq, stable⟩ :=
    RustDriftParallelReplay.final_root_replayed key smallElement elementBytes
      heapCapacity entries positiveSize large fits heap
  have numericDispatch :
      RustQuickSortRecursiveEntry.recursiveNormalEntry key smallElement elementBytes
          heapCapacity entries fits =
        finalDispatch key (MergeTree.descriptor scratch root).sorted slice := by
    rw [descriptorFacts.2]
    exact entryEq
  have dispatched : dispatch key ⟨updated, 2, entries.length⟩ slice =
      some (finalDispatch key (MergeTree.descriptor scratch root).sorted slice) :=
    dispatch_of_read key ⟨updated, 2, entries.length⟩ slice
      (MergeTree.descriptor scratch root) RustDriftScheduler.rootDepth rfl rootRead
  refine ⟨⟨updated, 2, entries.length⟩, runExact, rfl, rfl, initialized,
    runCapacity, depthCapacity, rootRead, descriptorFacts.1, sliceFacts.1, ?_, stable⟩
  exact dispatched.trans
    (congrArg (some : List T → Option (List T)) numericDispatch.symm)

end RegexRel.RustDriftParallelFinish
