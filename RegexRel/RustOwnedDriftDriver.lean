module

public import RegexRel.RustOwnedDriftCollapse

@[expose] public section

namespace RegexRel.RustOwnedDriftDriver

open RustOwnedStorage
open RustOwnedPartition (liveSlots liveSlots_length)
open RustOwnedWindow (Window Pair)
open RustOwnedEagerFallback (State PhysicalFrame VacantScratch subwindow_slice replace_subwindow suffixWindow)
open RustOwnedDriftCollapse (DeferredFit collapseAndPush_contract)
open RustDriftScheduler (Run Depth)
open RustDriftParallelOps (Arrays)
open RustDriftParallelStack (ParallelInitialized)
open RustDriftDriver (minGoodRunLen TreeState TreeCell collapseTrees stackSource)
open RustDriftRoot (ForestValid)
open RustDriftMutableSlice (currentSlice stackOutput treeOutput stackOutput_length treeOutput_length)
open RustDriftParallelDriver (checkedDepth stateView)
open RustDriftDiscovery (LoopHead)
open RustStableSmallSort (generalThreshold)
open RustQuickSortRecursiveEval (PivotRefPolicy)

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

def step (window : Pair) (key : T → K) (smallElement eager : Bool) (policy : PivotRefPolicy T) (state : State T) :
    Option (State T) :=
  (RustOwnedCreateRun.createWindow (suffixWindow window state.numeric.scan) (RustInsertionSort.keyLess key) smallElement
    (minGoodRunLen window.input.width) generalThreshold eager state.buffer).bind fun created =>
    if 0 < created.length ∧ state.numeric.scan + created.length ≤ window.input.width then
      let next : Run := ⟨created.length, created.sorted⟩
      (checkedDepth window.input.width state.numeric.scan state.numeric.prev next).bind fun depth =>
        (RustOwnedDriftCollapse.push window key smallElement policy depth ⟨state.numeric, created.buffer⟩).map fun settled =>
          ⟨{ settled.numeric with prev := next, scan := settled.numeric.scan + next.length }, settled.buffer⟩
    else none

def loop (window : Pair) (key : T → K) (smallElement eager : Bool) (policy : PivotRefPolicy T) :
    Nat → State T → Option (State T)
  | fuel, state =>
    if state.numeric.scan = window.input.width then some state
    else match fuel with
      | 0 => none
      | fuel + 1 => (step window key smallElement eager policy state).bind (loop window key smallElement eager policy fuel)

private theorem materialized_mass (key : T → K) (cap : Nat) (state : TreeState T)
    (leaves : ForestValid key state.stack state.prev) (valid : state.Valid cap)
    (workspace : state.scan ≤ 2 * cap) :
    (stackOutput key cap state.stack ++ treeOutput key cap state.prev).length = state.scan := by
  have length : (stackSource state.stack).length + state.prev.source.length = state.scan := by
    simpa only [TreeState.source, List.length_append] using
      RustDriftDiscovery.source_length_eq_scan cap state valid
  rw [List.length_append, stackOutput_length key cap _ leaves.1 (by omega),
    treeOutput_length key cap _ leaves.2 (by omega)]
  exact length

private theorem project_liveSlots (values : List T) :
    projectSlots (RustOwnedPartition.liveSlots values) = values.map some := by
  simp [projectSlots, RustOwnedPartition.liveSlots, List.map_map, Function.comp_def, Cell.owned]

theorem create_suffix_realizes (window : Pair) (key : T → K) (smallElement eager : Bool)
    (entries remaining : List T) (state : TreeState T) (buffer : Buffer T)
    (width : window.input.width = entries.length)
    (head : LoopHead key entries window.scratch.width state remaining)
    (fits : window.Fits buffer) (vacant : VacantScratch window buffer)
    (workspace : window.input.width - window.input.width / 2 ≤ window.scratch.width)
    (scratchMinimum : 48 ≤ window.scratch.width)
    (live : window.input.slice buffer.input =
      RustOwnedPartition.liveSlots (currentSlice key window.scratch.width state.stack state.prev remaining)) :
    let less := RustInsertionSort.keyLess key
    let semantic := RustDriftCreateRun.create less (RustStableSmallSort.generalModel less smallElement)
      (minGoodRunLen window.input.width) generalThreshold eager remaining
    ∃ created, RustOwnedCreateRun.createWindow (suffixWindow window state.scan) less smallElement
      (minGoodRunLen window.input.width) generalThreshold eager buffer = some created ∧
      created.length = semantic.length ∧ created.sorted = semantic.sorted ∧
      window.input.slice created.buffer.input =
        RustOwnedPartition.liveSlots (currentSlice key window.scratch.width state.stack state.prev semantic.output) ∧
      PhysicalFrame window buffer created.buffer ∧ VacantScratch window created.buffer := by
  dsimp only
  let cap := window.scratch.width
  let less := RustInsertionSort.keyLess key
  let initial := stackOutput key cap state.stack ++ treeOutput key cap state.prev
  let suffixRegion := suffixWindow window state.scan
  have total : state.scan + remaining.length = window.input.width := head.scan_add_remaining.trans width.symm
  have initialSize : initial.length = state.scan :=
    materialized_mass key cap state head.leaves head.valid (by dsimp [cap]; omega)
  have fitRegion : suffixRegion.Fits buffer := by
    refine ⟨?_, fits.2⟩
    have outer : window.input.base + window.input.width ≤ buffer.input.length := fits.1
    change window.input.base + state.scan + (window.input.width - state.scan) ≤ buffer.input.length
    omega
  have remainingCount : suffixRegion.input.width = remaining.length := by
    change window.input.width - state.scan = _
    omega
  have materialized : suffixRegion.input.slice buffer.input = RustOwnedPartition.liveSlots remaining := by
    change (Window.mk (window.input.base + state.scan) (window.input.width - state.scan)).slice buffer.input = _
    rw [subwindow_slice _ _ _ _ (by omega), live]
    change ((RustOwnedPartition.liveSlots (initial ++ remaining)).drop state.scan).take
      (window.input.width - state.scan) = _
    have lhs : (RustOwnedPartition.liveSlots initial).length = state.scan := by
      simpa [RustOwnedPartition.liveSlots] using initialSize
    rw [show window.input.width - state.scan = remaining.length by omega,
      show RustOwnedPartition.liveSlots (initial ++ remaining) =
        RustOwnedPartition.liveSlots initial ++ RustOwnedPartition.liveSlots remaining by
        simp [RustOwnedPartition.liveSlots], ← lhs, List.drop_append_length]
    simp [RustOwnedPartition.liveSlots]
  have seedSpace : min generalThreshold suffixRegion.input.width + 16 ≤ suffixRegion.scratch.width := by
    change min generalThreshold (window.input.width - state.scan) + 16 ≤ window.scratch.width
    rw [RustStableSmallSort.generalThreshold_eq]
    omega
  obtain ⟨created, ran, proof⟩ := RustOwnedCreateRun.createWindow_contract suffixRegion key smallElement
    (minGoodRunLen window.input.width) generalThreshold eager buffer remaining fitRegion
    (by rw [materialized, project_liveSlots]) seedSpace vacant
  have inside : created.length ≤ suffixRegion.input.width := by
    rw [proof.length, remainingCount]
    exact RustDriftCreateRun.create_length_le _ _ _ _ _ _
  have suffixFrame : suffixRegion.input.Exterior buffer.input created.buffer.input := by
    intro index outside
    apply proof.inputFrame
    rcases outside with left | right
    · exact Or.inl left
    · exact Or.inr (by
        change suffixRegion.input.base + created.length ≤ index
        omega)
  have equivalent : suffixRegion.input =
      ⟨window.input.base + (RustOwnedPartition.liveSlots initial).length,
        (RustOwnedPartition.liveSlots remaining).length⟩ := by
    change Window.mk (window.input.base + state.scan) (window.input.width - state.scan) = _
    simp [RustOwnedPartition.liveSlots, initialSize]
    omega
  have inputLayout : window.input.slice buffer.input =
      RustOwnedPartition.liveSlots initial ++ RustOwnedPartition.liveSlots remaining ++ [] := by
    simpa [currentSlice, initial, RustOwnedPartition.liveSlots, List.map_append, List.append_assoc] using live
  have newContents := replace_subwindow window.input buffer.input created.buffer.input
    (RustOwnedPartition.liveSlots initial) (RustOwnedPartition.liveSlots remaining) [] _
    fits.1 proof.inputCapacity inputLayout (equivalent ▸ suffixFrame) (equivalent ▸ proof.exact)
  refine ⟨created, ran, proof.length, proof.flag, ?_, ?_, proof.scratchReleased⟩
  · simpa [currentSlice, initial, RustOwnedPartition.liveSlots, List.map_append, List.append_assoc] using newContents
  · refine ⟨proof.inputCapacity, proof.scratchCapacity, ?_, proof.scratchFrame⟩
    intro index outside
    apply suffixFrame
    change index < window.input.base + state.scan ∨
      window.input.base + state.scan + (window.input.width - state.scan) ≤ index
    rcases outside with before | after
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

open RustDriftDriver (StepBounds stepDepth driverStep createRunTree normalTreeStep)
open RustDriftOuter (createSegment Segment)
open RustDriftDiscovery (Discovery initial_head discover)
open RustDriftRoot (finalTree)

theorem step_realizes (window : Pair) (key : T → K) (smallElement eager : Bool) (policy : PivotRefPolicy T)
    (entries remaining : List T) (state : TreeState T) (arrays : Arrays) (buffer : Buffer T)
    (width : window.input.width = entries.length)
    (nonempty : 0 < remaining.length)
    (scale : entries.length < RustDriftDriver.scaleBase)
    (head : LoopHead key entries window.scratch.width state remaining)
    (fits : window.Fits buffer) (vacant : VacantScratch window buffer)
    (workspace : window.input.width - window.input.width / 2 ≤ window.scratch.width)
    (scratchMinimum : 48 ≤ window.scratch.width)
    (deferred : DeferredFit window.scratch.width state.stack state.prev)
    (initialized : ParallelInitialized window.scratch.width arrays.1 arrays.2 state.stack)
    (live : window.input.slice buffer.input =
      RustOwnedPartition.liveSlots (currentSlice key window.scratch.width state.stack state.prev remaining)) :
    let cap := window.scratch.width
    let tree := createRunTree key smallElement entries.length eager remaining
    ∀ bounds : StepBounds entries.length cap state tree,
      let depth := stepDepth entries.length cap state tree bounds
      let nextState := driverStep entries.length cap tree state bounds
      let nextArrays := RustDriftParallelOps.push cap arrays (collapseTrees cap depth state.stack state.prev) depth
      let nextRest := remaining.drop (tree.descriptor cap).length
      ∃ result : Buffer T,
        step window key smallElement eager policy ⟨stateView cap arrays state, buffer⟩ =
          some ⟨stateView cap nextArrays nextState, result⟩ ∧
        window.input.slice result.input =
          RustOwnedPartition.liveSlots (currentSlice key cap nextState.stack nextState.prev nextRest) ∧
        PhysicalFrame window buffer result ∧ VacantScratch window result ∧
        DeferredFit cap nextState.stack nextState.prev ∧
        ParallelInitialized cap nextArrays.1 nextArrays.2 nextState.stack := by
  dsimp only
  intro bounds
  let cap := window.scratch.width
  let less := RustInsertionSort.keyLess key
  let smallSort := RustStableSmallSort.generalModel less smallElement
  let tree := createRunTree key smallElement entries.length eager remaining
  let depth := stepDepth entries.length cap state tree bounds
  let semantic := RustDriftCreateRun.create less smallSort (minGoodRunLen entries.length)
    generalThreshold eager remaining
  let nextRest := remaining.drop (tree.descriptor cap).length
  let nextState := driverStep entries.length cap tree state bounds
  let collapsed := collapseTrees cap depth state.stack state.prev
  let nextArrays := RustDriftParallelOps.push cap arrays collapsed depth
  obtain ⟨created, ranCreate, length, sorted, values, createFrames, scratchFree⟩ :=
    create_suffix_realizes window key smallElement eager entries remaining state buffer
      width head fits vacant workspace scratchMinimum live
  have semanticLength : created.length = semantic.length := by
    simpa only [semantic, less, smallSort, width] using length
  have actual : Run.mk created.length created.sorted = tree.descriptor cap := by
    rw [RustDriftDriver.createRunTree_descriptor key smallElement entries.length cap eager remaining]
    have flag : created.sorted = semantic.sorted := by simpa only [semantic, width] using sorted
    change Run.mk created.length created.sorted = Run.mk semantic.length semantic.sorted
    rw [semanticLength, flag]
  have within : state.scan ≤ window.input.width := by
    have total := head.scan_add_remaining
    omega
  have sourceCount : created.length = (tree.descriptor cap).length := congrArg Run.length actual
  have positive : 0 < created.length := by
    rw [sourceCount]
    exact RustDriftDriver.createRunTree_length_pos key smallElement entries.length cap eager remaining nonempty
  have afterScan : state.scan + created.length ≤ window.input.width := by
    have total := head.scan_add_remaining
    have bounded := RustDriftCreateRun.create_length_le less smallSort
      (minGoodRunLen entries.length) generalThreshold eager remaining
    change semantic.length ≤ remaining.length at bounded
    omega
  have prefixPayload : window.input.slice created.buffer.input =
      RustOwnedPartition.liveSlots (currentSlice key cap state.stack state.prev semantic.output) := by
    simpa only [semantic, less, smallSort, width, cap] using values
  obtain ⟨output, ranPush, pushed, mergeFrames, finalFree, remainingDeferredFit⟩ :=
    collapseAndPush_contract window key smallElement policy depth arrays state semantic.output created.buffer
      (createFrames.fits fits) scratchFree workspace (width.trans_lt scale) scratchMinimum
      within head.valid head.leaves deferred initialized prefixPayload
  have wantedDepth : checkedDepth window.input.width state.scan (state.prev.descriptor cap)
      (Run.mk created.length created.sorted) = some depth := by
    rw [width, actual]
    exact RustDriftParallelDriver.checkedDepth_eq_stepDepth entries.length cap state tree bounds
  have runtime : step window key smallElement eager policy ⟨stateView cap arrays state, buffer⟩ =
      some ⟨stateView cap nextArrays nextState, output⟩ := by
    unfold step
    change (RustOwnedCreateRun.createWindow (suffixWindow window state.scan) less smallElement
      (minGoodRunLen window.input.width) generalThreshold eager buffer).bind _ = _
    rw [ranCreate, Option.bind_some]
    have admitted : 0 < created.length ∧
        (stateView cap arrays state).scan + created.length ≤ window.input.width :=
      ⟨positive, afterScan⟩
    rw [ite_eq_left admitted]
    change (checkedDepth window.input.width state.scan (state.prev.descriptor cap)
      (Run.mk created.length created.sorted)).bind _ = _
    rw [wantedDepth, Option.bind_some, ranPush]
    change some (State.mk ⟨nextArrays, collapsed.1.length + 1,
      Run.mk created.length created.sorted, state.scan + created.length⟩ output) = _
    rw [actual, sourceCount]
    rfl
  have newFit : RustDriftQuicksortWorkspace.LeavesFit cap tree :=
    RustDriftQuicksortWorkspace.created_leaf_fits key smallElement eager entries.length cap remaining
      (by rw [← width]; exact workspace)
  have allDeferredFit : DeferredFit cap nextState.stack nextState.prev := by
    change DeferredFit cap (⟨collapsed.2, depth⟩ :: collapsed.1) tree
    refine ⟨?_, newFit⟩
    intro cell member
    rcases List.mem_cons.mp member with rfl | later
    · exact remainingDeferredFit.2
    · exact remainingDeferredFit.1 cell later
  have agrees : semantic.output = treeOutput key cap tree ++ nextRest := by
    have sourceLen : (tree.descriptor cap).length = semantic.length := sourceCount.symm.trans semanticLength
    have unchanged := RustDriftCreateRun.create_suffix less smallSort (minGoodRunLen entries.length)
      generalThreshold eager remaining
      (fun xs _ => RustStableSmallSort.generalModel_perm less smallElement xs)
    have tail : semantic.output.drop semantic.length = nextRest := by
      rw [show nextRest = remaining.drop (tree.descriptor cap).length from rfl, sourceLen]
      exact unchanged
    have front : treeOutput key cap tree = semantic.output.take semantic.length := rfl
    rw [front, ← tail, List.take_append_drop]
  have outputExact : window.input.slice output.input =
      RustOwnedPartition.liveSlots (currentSlice key cap nextState.stack nextState.prev nextRest) := by
    rw [pushed]
    change RustOwnedPartition.liveSlots (currentSlice key cap collapsed.1 collapsed.2 semantic.output) =
      RustOwnedPartition.liveSlots
        (currentSlice key cap (⟨collapsed.2, depth⟩ :: collapsed.1) tree nextRest)
    rw [agrees]
    simp only [currentSlice, stackOutput, List.append_assoc]
  exact ⟨output, runtime, outputExact, createFrames.trans mergeFrames, finalFree, allDeferredFit,
    RustDriftParallelDriver.step_initialized entries.length cap state tree arrays bounds head.valid initialized⟩

theorem run_contract (window : Pair) (key : T → K) (smallElement eager : Bool) (policy : PivotRefPolicy T) (entries : List T)
    (scaleFit : entries.length < RustDriftDriver.scaleBase) (width : window.input.width = entries.length)
    (workspace : window.input.width - window.input.width / 2 ≤ window.scratch.width)
    (scratchMinimum : 48 ≤ window.scratch.width) :
    ∀ (fuel : Nat) (state : TreeState T) (remaining : List T) (arrays : Arrays) (buffer : Buffer T),
      remaining.length ≤ fuel →
      ∀ (head : LoopHead key entries window.scratch.width state remaining),
      window.Fits buffer → VacantScratch window buffer →
      DeferredFit window.scratch.width state.stack state.prev →
      ParallelInitialized window.scratch.width arrays.1 arrays.2 state.stack →
      window.input.slice buffer.input =
        RustOwnedPartition.liveSlots (currentSlice key window.scratch.width state.stack state.prev remaining) →
      let cap := window.scratch.width
      let found := discover key smallElement eager entries cap scaleFit state remaining head
      ∃ result : Buffer T, ∃ finalArrays : Arrays,
        loop window key smallElement eager policy fuel ⟨stateView cap arrays state, buffer⟩ =
          some ⟨stateView cap finalArrays found.finish, result⟩ ∧
        window.input.slice result.input =
          RustOwnedPartition.liveSlots (currentSlice key cap found.finish.stack found.finish.prev []) ∧
        PhysicalFrame window buffer result ∧ VacantScratch window result ∧
        DeferredFit cap found.finish.stack found.finish.prev ∧
        ParallelInitialized cap finalArrays.1 finalArrays.2 found.finish.stack := by
  let cap := window.scratch.width
  intro fuel
  induction fuel with
  | zero =>
    intro state remaining arrays buffer enough head fits vacant deferred initialized live
    have empty : remaining = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst remaining
    have done : state.scan = window.input.width := by
      have total := head.scan_add_remaining
      simp only [List.length_nil, Nat.add_zero] at total
      omega
    dsimp only
    rw [discover]
    refine ⟨buffer, arrays, ?_, live, PhysicalFrame.refl _ _, vacant, deferred, initialized⟩
    rw [loop]
    change (if state.scan = window.input.width then _ else _) = _
    rw [ite_eq_left done]
  | succ fuel ih =>
    intro state remaining arrays buffer enough head fits vacant deferred initialized live
    cases remaining with
    | nil =>
      have done : state.scan = window.input.width := by
        have total := head.scan_add_remaining
        simp only [List.length_nil, Nat.add_zero] at total
        omega
      dsimp only
      rw [discover]
      refine ⟨buffer, arrays, ?_, live, PhysicalFrame.refl _ _, vacant, deferred, initialized⟩
      rw [loop]
      change (if state.scan = window.input.width then _ else _) = _
      rw [ite_eq_left done]
    | cons item tail =>
      let remaining := item :: tail
      let tree := createRunTree key smallElement entries.length eager remaining
      have positive : 0 < remaining.length := Nat.succ_pos _
      have total : state.scan + remaining.length = entries.length := head.scan_add_remaining
      have unfinished : state.scan ≠ window.input.width := by omega
      let bounds : StepBounds entries.length cap state tree :=
        RustDriftDriver.createRunTree_stepBounds key smallElement entries.length cap eager
          remaining state scaleFit positive total.le
      let stepped := driverStep entries.length cap tree state bounds
      let rest := remaining.drop (tree.descriptor cap).length
      let depth := stepDepth entries.length cap state tree bounds
      let pushed := RustDriftParallelOps.push cap arrays (collapseTrees cap depth state.stack state.prev) depth
      have nextHead : LoopHead key entries cap stepped rest :=
        RustDriftParallelDriver.next_head key smallElement eager entries cap state remaining head bounds
      have more : 0 < (tree.descriptor cap).length :=
        RustDriftDriver.createRunTree_length_pos key smallElement entries.length cap eager remaining positive
      have restFuel : rest.length ≤ fuel := by
        change (remaining.drop (tree.descriptor cap).length).length ≤ fuel
        rw [List.length_drop]
        change remaining.length ≤ fuel + 1 at enough
        omega
      obtain ⟨updated, ran, values, frame, scratchFree, nextDeferredFit, nextInitialized⟩ :=
        step_realizes window key smallElement eager policy entries remaining state arrays buffer width
          positive scaleFit head fits vacant workspace scratchMinimum deferred initialized live bounds
      obtain ⟨result, finalArrays, continued, resultExact, resultFrame, resultScratch, resultDeferredFit, resultInitialized⟩ :=
        ih stepped rest pushed updated restFuel nextHead (frame.fits fits) scratchFree nextDeferredFit nextInitialized values
      dsimp only
      rw [RustDriftParallelDriver.discover_cons_eq key smallElement eager entries cap scaleFit state item tail head
        bounds nextHead]
      refine ⟨result, finalArrays, ?_, resultExact, frame.trans resultFrame,
        resultScratch, resultDeferredFit, resultInitialized⟩
      rw [loop]
      change (if state.scan = window.input.width then _ else _) = _
      rw [ite_eq_right unfinished, ran, Option.bind_some]
      exact continued

end RegexRel.RustOwnedDriftDriver
