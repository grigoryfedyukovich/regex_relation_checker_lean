module

public import RegexRel.RustOwnedDriftDriver
public import RegexRel.RustQuickSortRecursiveEntry

@[expose] public section

namespace RegexRel.RustOwnedStableEntry

open RustOwnedStorage
open RustOwnedPartition (liveSlots liveSlots_length)
open RustOwnedWindow (Pair)
open RustOwnedEagerFallback (State PhysicalFrame VacantScratch)
open RustOwnedDriftCollapse (DeferredFit collapseAndPush_contract)
open RustOwnedQuickSort (widenFrame)
open RustDriftDriver (TreeState collapseTrees treeDescriptor_length)
open RustDriftOuter (MergeTree)
open RustDriftDiscovery (Discovery discover initial_head)
open RustDriftRoot (finalTree)
open RustDriftMutableSlice (currentSlice treeOutput stackOutput)
open RustDriftParallelDriver (stateView)
open RustDriftParallelOps (Arrays)
open RustDriftParallelStack (ParallelInitialized)
open RustQuickSortRecursiveEval (copiedPivotRefPolicy)
open RustInsertionSort (keyLess)
open RustStableSmallSort (StableContract)
open RustStableEntryWorkspace (selected stackCapacity requested)

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

/-- Read the actual root and conditionally sort its materialized live window.
The saved root descriptor records the source flag seen before dispatch. -/
def finish (window : Pair) (key : T → K) (smallElement : Bool) (state : State T) :
    Option (State T) :=
  (RustOwnedDriftCollapse.push window key smallElement copiedPivotRefPolicy
    RustDriftScheduler.rootDepth state).bind fun settled =>
    if settled.numeric.active = 2 then
      match RustDriftParallelOps.read settled.numeric.arrays 1 with
      | none => none
      | some (root, _) =>
        if root.length = window.input.width then
          if root.sorted then some ⟨{ settled.numeric with prev := root }, settled.buffer⟩
          else Option.map (fun result => ⟨{ settled.numeric with prev := root }, result⟩)
            (RustOwnedQuickSort.runWindow key smallElement copiedPivotRefPolicy window settled.buffer)
        else none
    else none

def entryRegion (window : Pair) (elementBytes heapCapacity : Nat) : Pair :=
  ⟨window.input, ⟨window.scratch.base, selected window.input.width elementBytes heapCapacity⟩⟩

def run (window : Pair) (key : T → K) (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (buffer : Buffer T) : Option (State T) :=
  if window.input.base + window.input.width ≤ buffer.input.length then
    if window.input.width < 2 then some ⟨RustDriftParallelDriver.initial, buffer⟩
    else if window.input.width ≤ 20 then
      (RustOwnedInsertionSort.runWindow window.input (keyLess key) buffer none).bind fun (result, temporary) =>
        if temporary.isNone then some ⟨RustDriftParallelDriver.initial, result⟩ else none
    else
      let active := entryRegion window elementBytes heapCapacity
      if 0 < elementBytes ∧ active.scratch.width ≤ window.scratch.width then do
        let eager := decide (window.input.width ≤ RustStableSmallSort.generalThreshold * 2)
        let found ← RustOwnedDriftDriver.loop active key smallElement eager copiedPivotRefPolicy
          window.input.width ⟨RustDriftParallelDriver.initial, buffer⟩
        finish active key smallElement found
      else none
  else none

theorem finish_realizes (window : Pair) (key : T → K) (smallElement : Bool) (entries : List T) (start : TreeState T)
    (found : Discovery key entries window.scratch.width start)
    (arrays : Arrays) (buffer : Buffer T) (width : window.input.width = entries.length)
    (positive : 0 < entries.length)
    (scale : entries.length < RustDriftDriver.scaleBase)
    (scratch : 48 ≤ window.scratch.width)
    (workspace : window.input.width - window.input.width / 2 ≤ window.scratch.width)
    (fits : window.Fits buffer) (vacant : VacantScratch window buffer)
    (deferred : DeferredFit window.scratch.width found.finish.stack found.finish.prev)
    (initialized : ParallelInitialized window.scratch.width arrays.1 arrays.2 found.finish.stack)
    (live : window.input.slice buffer.input = RustOwnedPartition.liveSlots
      (currentSlice key window.scratch.width found.finish.stack found.finish.prev [])) :
    let cap := window.scratch.width
    let root := finalTree cap found.finish
    ∃ result, finish window key smallElement ⟨stateView cap arrays found.finish, buffer⟩ = some result ∧
      result.numeric.prev = root.descriptor cap ∧ result.numeric.active = 2 ∧
      result.numeric.scan = entries.length ∧
      RustDriftParallelOps.read result.numeric.arrays 1 = some (root.descriptor cap, RustDriftScheduler.rootDepth) ∧
      ParallelInitialized cap result.numeric.arrays.1 result.numeric.arrays.2
        (RustDriftRoot.finalStack cap found.finish) ∧
      window.input.slice result.buffer.input =
        RustOwnedPartition.liveSlots (RustDriftOuter.driftTreeModel key cap root) ∧
      PhysicalFrame window buffer result.buffer ∧ VacantScratch window result.buffer := by
  dsimp only
  let cap := window.scratch.width
  let state := found.finish
  let depth := RustDriftScheduler.rootDepth
  let root := finalTree cap state
  let collapsed := collapseTrees cap depth state.stack state.prev
  have sentinel : RustDriftDiscovery.HasSentinel state := found.final_sentinel positive
  have count : collapsed.1.length = 1 := (RustDriftStackAccess.final_push_index cap state sentinel).1
  have scan : state.scan = entries.length := by
    have total := found.closed.scan_add_remaining
    simpa using total
  have fitsScan : state.scan ≤ window.input.width := by omega
  obtain ⟨after, ran, contents, frames, scratchFree, collapsedAgreement⟩ :=
    collapseAndPush_contract window key smallElement copiedPivotRefPolicy depth arrays state [] buffer
      fits vacant workspace (width.trans_lt scale) scratch fitsScan found.closed.valid
      found.closed.leaves deferred initialized live
  have source : root.source = entries := by
    obtain ⟨rest, bottomDepth, atBottom⟩ := sentinel
    exact (RustDriftRoot.finalTree_source cap state rest bottomDepth atBottom).trans found.complete_source
  have countRoot : (root.descriptor cap).length = entries.length :=
    (treeDescriptor_length cap root).trans (congrArg List.length source)
  have rootLeaves := (RustDriftRoot.collapseTrees_leaves key cap depth state.stack state.prev found.closed.leaves).2
  have rootRoom : root.Workspace key cap :=
    RustDriftRoot.workspace_of_length key cap root rootLeaves (by rw [source]; omega)
  have rootProjection := root.eval_descriptor key cap rootLeaves rootRoom
  let finalArrays := RustDriftParallelOps.write arrays 1 (root.descriptor cap) depth
  have updated : RustDriftParallelOps.push cap arrays collapsed depth = finalArrays := by
    unfold RustDriftParallelOps.push
    rw [count]
    rfl
  have rootRead : RustDriftParallelOps.read finalArrays 1 = some (root.descriptor cap, depth) :=
    RustDriftParallelOps.read_write arrays 1 _ _ (by rw [initialized.runCapacity]; decide)
      (by rw [initialized.depthCapacity]; decide)
  have retained : ParallelInitialized cap finalArrays.1 finalArrays.2 (RustDriftRoot.finalStack cap state) :=
    RustDriftParallelCollapse.final_root_initialized cap arrays state sentinel initialized
  have values : window.input.slice after.input = RustOwnedPartition.liveSlots (treeOutput key cap root) := by
    obtain ⟨rest, bottomDepth, atBottom⟩ := sentinel
    have finished : collapsed.1 = [⟨RustDriftDriver.dummyTree, bottomDepth⟩] := by
      unfold collapsed
      rw [atBottom, RustDriftRoot.collapseTrees_root_bottom]
    change window.input.slice after.input =
      RustOwnedPartition.liveSlots (treeOutput key cap collapsed.2)
    rw [contents, currentSlice, finished]
    simp [stackOutput, treeOutput, RustDriftDriver.dummyTree, RustDriftDriver.dummySegment, MergeTree.eval]
    rfl
  have resultValue : root.descriptor cap = ⟨entries.length, (root.eval key cap).sorted⟩ := by
    rw [← rootProjection]
    simp [RustDriftOuter.Segment.descriptor, MergeTree.eval_source, source]
  let numeric := RustDriftParallelDriver.State.mk finalArrays 2 (root.descriptor cap) state.scan
  have stepFinished :
      RustOwnedDriftCollapse.push window key smallElement copiedPivotRefPolicy depth
        ⟨stateView cap arrays state, buffer⟩ = some ⟨numeric, after⟩ := by
    rw [ran, count, updated]
    rfl
  have readHeader :
      RustDriftParallelOps.read finalArrays 1 = some (root.descriptor cap, depth) := rootRead
  have size : (root.descriptor cap).length = window.input.width := countRoot.trans width.symm
  have dispatch (result : State T)
      (ranDispatch :
        (if (root.descriptor cap).sorted then some ⟨numeric, after⟩
        else (RustOwnedQuickSort.runWindow key smallElement copiedPivotRefPolicy window after).map
          (fun result => ⟨numeric, result⟩)) = some result) :
      finish window key smallElement ⟨stateView cap arrays state, buffer⟩ = some result := by
    unfold finish
    change (RustOwnedDriftCollapse.push window key smallElement copiedPivotRefPolicy depth
      ⟨stateView cap arrays state, buffer⟩).bind _ = _
    rw [stepFinished, Option.bind_some]
    change (if (2 : Nat) = 2 then (match RustDriftParallelOps.read finalArrays 1 with
      | none => none
      | some (found, _) => if found.length = window.input.width then _ else none) else none) = _
    simp only [↓reduceIte, readHeader, size]
    exact ranDispatch
  cases flag : (root.eval key cap).sorted
  · have descFlag : (root.descriptor cap).sorted = false := by rw [resultValue]; exact flag
    let inputs := treeOutput key cap root
    have inputCount : inputs.length = entries.length :=
      (RustDriftMutableSlice.treeOutput_length key cap root rootLeaves (by rw [source]; omega)).trans
        (congrArg List.length source)
    have deferredRoom : inputs.length ≤ cap :=
      RustDriftQuicksortWorkspace.unsorted_tree_fits key cap root collapsedAgreement.2 flag
    obtain ⟨result, sorted, actual, _, movement, released⟩ :=
      RustOwnedQuickSort.runWindow_contract key smallElement copiedPivotRefPolicy 0 inputs window after
        (frames.fits fits) values (by rwa [inputCount]) deferredRoom scratch scratchFree
    have model := RustQuickSortRecursiveGeneral.generalEvalAux_eq_wholeModel key smallElement copiedPivotRefPolicy
      0 cap (RustQuickSortFallback.sourceLimit inputs.length) none inputs scratch
      (RustQuickSortAncestorInvariant.ancestorLowerBound_none key inputs) deferredRoom
    change window.input.slice result.input = liveSlots (RustQuickSortRecursiveGeneral.generalEvalAux
      key smallElement copiedPivotRefPolicy 0 cap (RustQuickSortFallback.sourceLimit inputs.length) none inputs) at actual
    rw [model] at actual
    refine ⟨⟨numeric, result⟩, dispatch _ (by simp [descFlag, sorted]), rfl, rfl, scan, rootRead,
      retained, ?_, frames.trans movement, released⟩
    change window.input.slice result.input = liveSlots (RustDriftOuter.driftTreeModel key cap root)
    simpa [RustDriftOuter.driftTreeModel, RustDriftOuter.finalizeSegment, flag, inputs, treeOutput] using actual
  · have descFlag : (root.descriptor cap).sorted = true := by rw [resultValue]; exact flag
    refine ⟨⟨numeric, after⟩, dispatch _ (by simp [descFlag]), rfl, rfl, scan, rootRead, retained, ?_, frames, scratchFree⟩
    change window.input.slice after.input = liveSlots (RustDriftOuter.driftTreeModel key cap root)
    simpa [RustDriftOuter.driftTreeModel, RustDriftOuter.finalizeSegment, flag, treeOutput] using values


private theorem slice_prefix (window : RustOwnedWindow.Window) (cells : List (Cell T))
    (capacity : Nat) (space : capacity ≤ window.width)
    (empty : projectSlots (window.slice cells) = List.replicate window.width none) :
    projectSlots ((RustOwnedWindow.Window.mk window.base capacity).slice cells) = List.replicate capacity none := by
  have sliced : (RustOwnedWindow.Window.mk window.base capacity).slice cells = (window.slice cells).take capacity := by
    simp [RustOwnedWindow.Window.slice, List.take_take, Nat.min_eq_left space]
  rw [sliced]
  change List.map Cell.owned ((window.slice cells).take capacity) = _
  rw [List.map_take]
  change (projectSlots (window.slice cells)).take capacity = _
  rw [empty, List.take_replicate, Nat.min_eq_left space]

private theorem insertion_frame (window : Pair) (before after : Buffer T)
    (capacity : after.input.length = before.input.length) (scratch : after.scratch = before.scratch)
    (prefixExact : after.input.take window.input.base = before.input.take window.input.base)
    (suffixExact : after.input.drop (window.input.base + window.input.width) =
      before.input.drop (window.input.base + window.input.width)) :
    PhysicalFrame window before after := by
  refine ⟨capacity, congrArg List.length scratch, ?_, fun index _ => by rw [scratch]⟩
  intro index outside
  rcases outside with early | late
  · exact (List.getElem?_take_of_lt early).symm.trans
      ((congrArg (fun cells : List (Cell T) => cells[index]?) prefixExact).trans (List.getElem?_take_of_lt early))
  · have exact := congrArg (fun cells : List (Cell T) => cells[index - (window.input.base + window.input.width)]?)
      suffixExact
    simpa only [List.getElem?_drop, Nat.add_sub_of_le late] using exact

theorem run_contract (window : Pair) (key : T → K) (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (entries : List T) (buffer : Buffer T)
    (fits : window.Fits buffer) (live : window.input.slice buffer.input = liveSlots entries)
    (positiveSize : 0 < elementBytes) (scale : entries.length < RustDriftDriver.scaleBase)
    (heap : stackCapacity elementBytes < requested entries.length elementBytes →
      requested entries.length elementBytes ≤ heapCapacity)
    (reserved : 20 < entries.length → selected entries.length elementBytes heapCapacity ≤ window.scratch.width)
    (vacant : VacantScratch window buffer) :
    let model := RustQuickSortRecursiveEntry.recursiveNormalEntry key smallElement
      elementBytes heapCapacity entries scale
    ∃ result, run window key smallElement elementBytes heapCapacity buffer = some result ∧
      window.input.slice result.buffer.input = liveSlots model ∧ StableContract key entries model ∧
      PhysicalFrame window buffer result.buffer ∧ VacantScratch window result.buffer ∧
      (20 < entries.length → result.numeric.scan = entries.length ∧ result.numeric.active = 2 ∧
        result.numeric.arrays.1.length = 66 ∧ result.numeric.arrays.2.length = 66 ∧
        ∃ depth, RustDriftParallelOps.read result.numeric.arrays 1 = some (result.numeric.prev, depth)) := by
  dsimp only
  let model := RustQuickSortRecursiveEntry.recursiveNormalEntry key smallElement elementBytes heapCapacity entries scale
  have stable : StableContract key entries model :=
    RustQuickSortRecursiveEntry.recursiveNormalEntry_contract key smallElement elementBytes heapCapacity entries scale heap
  have width := RustOwnedQuickSort.width_exact window entries buffer fits live
  have bounds : window.input.base + window.input.width ≤ buffer.input.length := fits.1
  by_cases short : entries.length < 2
  · have count : window.input.width < 2 := width.trans_lt short
    refine ⟨⟨RustDriftParallelDriver.initial, buffer⟩, ?_, ?_, stable, PhysicalFrame.refl _ _, vacant, ?_⟩
    · simp [run, bounds, count]
    · unfold RustQuickSortRecursiveEntry.recursiveNormalEntry
      rw [ite_eq_left short]
      exact live
    · omega
  by_cases small : entries.length ≤ 20
  · have count : window.input.width ≤ 20 := width.trans_le small
    have enough : ¬ window.input.width < 2 := by rwa [width]
    obtain ⟨output, done, cap, scratch, prefixExact, suffixExact, payload⟩ :=
      RustOwnedInsertionSort.runWindow_contract window.input (keyLess key) buffer entries fits.1
        (by rw [live, RustOwnedQuickSort.live_projects])
    refine ⟨⟨RustDriftParallelDriver.initial, output⟩, ?_, ?_, stable,
      insertion_frame window buffer output cap scratch prefixExact suffixExact, ?_, ?_⟩
    · simp only [run, bounds, enough, count, ↓reduceIte, done, Option.bind_some, Option.isNone_none]
    · unfold RustQuickSortRecursiveEntry.recursiveNormalEntry
      rw [ite_eq_right short, ite_eq_left small]
      exact RustOwnedMergeUp.live_of_project _ _ payload
    · unfold VacantScratch
      rw [scratch]
      exact vacant
    · omega
  have big : 20 < entries.length := by omega
  let active := entryRegion window elementBytes heapCapacity
  let cap := selected entries.length elementBytes heapCapacity
  have capExact : active.scratch.width = cap := by unfold active entryRegion cap; rw [width]
  have outerCapacity : active.scratch.width ≤ window.scratch.width := by rw [capExact]; exact reserved big
  have activeFits : active.Fits buffer := by
    have full : window.scratch.base + window.scratch.width ≤ buffer.scratch.length := fits.2
    refine ⟨fits.1, ?_⟩
    change window.scratch.base + active.scratch.width ≤ buffer.scratch.length
    omega
  have activeVacant : VacantScratch active buffer :=
    slice_prefix window.scratch buffer.scratch active.scratch.width outerCapacity vacant
  have covers : max (entries.length - entries.length / 2) RustStableSmallSort.generalScratchLength ≤
      active.scratch.width := by
    rw [capExact]
    exact RustStableEntryWorkspace.selected_covers_drift entries.length elementBytes heapCapacity heap
  have workspace : active.input.width - active.input.width / 2 ≤ active.scratch.width := by
    change window.input.width - window.input.width / 2 ≤ _
    rw [width]
    exact (Nat.le_max_left _ _).trans covers
  have scratch : 48 ≤ active.scratch.width := (Nat.le_max_right _ _).trans covers
  let eager := decide (entries.length ≤ RustStableSmallSort.generalThreshold * 2)
  let start : TreeState T := RustDriftDriver.initialTreeState
  let head := initial_head key entries active.scratch.width
  let found := discover key smallElement eager entries active.scratch.width scale start entries head
  have initialized : ParallelInitialized active.scratch.width RustDriftParallelOps.empty.1
      RustDriftParallelOps.empty.2 start.stack :=
    RustDriftParallelOps.empty_initialized _
  have deferred : DeferredFit active.scratch.width start.stack start.prev := by
    simp [DeferredFit, start, RustDriftDriver.initialTreeState, RustDriftDriver.dummyTree,
      RustDriftDriver.dummySegment, RustDriftQuicksortWorkspace.LeavesFit]
  have materialized : active.input.slice buffer.input =
      liveSlots (currentSlice key active.scratch.width start.stack start.prev entries) := by
    simpa [active, entryRegion, currentSlice, stackOutput, treeOutput, start, RustDriftDriver.initialTreeState,
      RustDriftDriver.dummyTree, RustDriftDriver.dummySegment, MergeTree.eval] using live
  obtain ⟨afterDiscovery, arrays, discovery, left, firstFrame, firstVacant, remainingFit, represented⟩ :=
    RustOwnedDriftDriver.run_contract active key smallElement eager copiedPivotRefPolicy entries scale width
      workspace scratch window.input.width start entries RustDriftParallelOps.empty buffer width.ge head
      activeFits activeVacant deferred initialized materialized
  obtain ⟨result, ranFinish, descriptor, activeCount, scan, seen, finalArrays, exactValues, secondFrame, vacantFinal⟩ :=
    finish_realizes active key smallElement entries start found arrays afterDiscovery width (by omega) scale scratch
      workspace (firstFrame.fits activeFits) firstVacant remainingFit represented left
  have done : run window key smallElement elementBytes heapCapacity buffer = some result := by
    have enough : ¬ window.input.width < 2 := by rwa [width]
    have beyond : ¬ window.input.width ≤ 20 := by rwa [width]
    unfold run
    rw [ite_eq_left bounds, ite_eq_right enough, ite_eq_right beyond]
    change (if 0 < elementBytes ∧ active.scratch.width ≤ window.scratch.width then _ else _) = _
    rw [ite_eq_left ⟨positiveSize, outerCapacity⟩]
    have flag : decide (window.input.width ≤ RustStableSmallSort.generalThreshold * 2) = eager := by rw [width]
    simp only [bind, flag]
    change (RustOwnedDriftDriver.loop active key smallElement eager copiedPivotRefPolicy
      window.input.width ⟨stateView active.scratch.width RustDriftParallelOps.empty start, buffer⟩).bind
      (finish active key smallElement) = _
    rw [discovery, Option.bind_some]
    exact ranFinish
  have equivalence : model = RustDriftOuter.driftTreeModel key active.scratch.width
      (finalTree active.scratch.width found.finish) := by
    unfold model
    rw [RustQuickSortRecursiveEntry.recursiveNormalEntry_large _ _ _ _ _ _ big]
    change RustQuickSortRecursiveEntry.recursiveSortModel key smallElement eager entries cap scale = _
    rw [← capExact]
    rw [RustQuickSortRecursiveEntry.recursiveSortModel_eq_sortModel _ _ _ _ _ _ (by rw [← width]; exact workspace) scratch]
    unfold RustDriftDiscovery.sortModel
    rw [ite_eq_right short]
  have movement := firstFrame.trans secondFrame
  have exterior : PhysicalFrame window buffer result.buffer :=
    widenFrame (by rfl) (by rfl) (by rfl) (by
      change window.scratch.base + active.scratch.width ≤ window.scratch.base + window.scratch.width
      omega) movement
  have restored : VacantScratch window result.buffer :=
    RustOwnedEagerFallback.scratch_restored window.scratch active.scratch.width
      buffer.scratch result.buffer.scratch fits.2 movement.2.1 movement.2.2.2 vacant vacantFinal
  refine ⟨result, done, ?_, stable, exterior, restored, ?_⟩
  · change window.input.slice result.buffer.input = liveSlots model
    rw [equivalence]
    exact exactValues
  · intro _
    refine ⟨scan, activeCount, finalArrays.runCapacity, finalArrays.depthCapacity, RustDriftScheduler.rootDepth, ?_⟩
    rwa [descriptor]

theorem run_eq_recursiveNormalEntry (window : Pair) (key : T → K) (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (entries : List T) (buffer : Buffer T)
    (fits : window.Fits buffer) (live : window.input.slice buffer.input = liveSlots entries)
    (positiveSize : 0 < elementBytes) (scale : entries.length < RustDriftDriver.scaleBase)
    (heap : stackCapacity elementBytes < requested entries.length elementBytes →
      requested entries.length elementBytes ≤ heapCapacity)
    (reserved : 20 < entries.length → selected entries.length elementBytes heapCapacity ≤ window.scratch.width)
    (vacant : VacantScratch window buffer) :
    (run window key smallElement elementBytes heapCapacity buffer).map
      (fun result => projectSlots (window.input.slice result.buffer.input)) =
      some ((RustQuickSortRecursiveEntry.recursiveNormalEntry key smallElement
        elementBytes heapCapacity entries scale).map some) := by
  obtain ⟨result, executed, values, _, _, _, _⟩ :=
    run_contract window key smallElement elementBytes heapCapacity entries buffer
      fits live positiveSize scale heap reserved vacant
  rw [executed, Option.map_some, values, RustOwnedQuickSort.live_projects]

end RegexRel.RustOwnedStableEntry
