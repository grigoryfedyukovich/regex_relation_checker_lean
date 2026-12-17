module

public import RegexRel.RustOwnedLogicalMerge
public import RegexRel.RustDriftQuicksortWorkspace

@[expose] public section

namespace RegexRel.RustOwnedDriftCollapse

open RustOwnedStorage
open RustOwnedPartition (liveSlots liveSlots_length)
open RustOwnedWindow (Window Pair)
open RustOwnedEagerFallback (State Collapsed PhysicalFrame VacantScratch subwindow_slice replace_subwindow)
open RustOwnedLogicalMerge (Workspace)
open RustQuickSortRecursiveEval (PivotRefPolicy)
open RustDriftScheduler (Run Depth logicalMergeRun)
open RustDriftParallelOps (Arrays)
open RustDriftParallelStack (ParallelInitialized)
open RustInsertionSort (keyLess)

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

def region (window : Pair) (scan : Nat) (left right : Run) : Pair :=
  ⟨⟨window.input.base + (scan - (left.length + right.length)), left.length + right.length⟩, window.scratch⟩

def mergeAdjacent (window : Pair) (key : T → K) (smallElement : Bool) (policy : PivotRefPolicy T)
    (scan : Nat) (left right : Run) (buffer : Buffer T) : Option (Run × Buffer T) :=
  if left.length + right.length ≤ scan ∧ scan ≤ window.input.width then
    (RustOwnedLogicalMerge.runWindow key smallElement policy (region window scan left right) left right buffer).map
      fun result => (result.descriptor, result.buffer)
  else none

theorem mergeAdjacent_descriptor (window : Pair) (key : T → K) (smallElement : Bool)
    (policy : PivotRefPolicy T) (scan : Nat) (left right merged : Run) (before after : Buffer T)
    (ran : mergeAdjacent window key smallElement policy scan left right before = some (merged, after)) :
    merged = logicalMergeRun window.scratch.width left right := by
  unfold mergeAdjacent at ran
  split at ran
  · obtain ⟨result, executed, same⟩ := Option.map_eq_some_iff.mp ran
    have sameRun := congrArg Prod.fst same
    change result.descriptor = merged at sameRun
    rw [← sameRun]
    exact RustOwnedLogicalMerge.descriptor_of_success key smallElement policy
      (region window scan left right) left right before result executed
  · cases ran

theorem mergeAdjacent_realizes (window : Pair) (key : T → K) (smallElement : Bool) (policy : PivotRefPolicy T)
    (front left right suffix : List T) (leftFlag rightFlag : Bool) (buffer : Buffer T)
    (fits : window.Fits buffer)
    (live : window.input.slice buffer.input = liveSlots (front ++ left ++ right ++ suffix))
    (scale : window.input.width < RustDriftDriver.scaleBase)
    (space : Workspace window.scratch.width ⟨left.length, leftFlag⟩ ⟨right.length, rightFlag⟩)
    (scratch : 48 ≤ window.scratch.width) (vacant : VacantScratch window buffer)
    (marked : RustLogicalMergeCorrect.MarkedSorted key left.length leftFlag rightFlag (left ++ right)) :
    let l : Run := ⟨left.length, leftFlag⟩
    let r : Run := ⟨right.length, rightFlag⟩
    let model := RustLogicalMerge.run (keyLess key) (RustQuickSortWhole.quickSortFn key)
      window.scratch.width left.length leftFlag rightFlag (left ++ right)
    ∃ after, mergeAdjacent window key smallElement policy (front.length + left.length + right.length)
        l r buffer = some (logicalMergeRun window.scratch.width l r, after) ∧
      window.input.slice after.input = liveSlots (front ++ model.output ++ suffix) ∧
      PhysicalFrame window buffer after ∧ VacantScratch window after := by
  let l : Run := ⟨left.length, leftFlag⟩
  let r : Run := ⟨right.length, rightFlag⟩
  let scan := front.length + left.length + right.length
  let slice := region window scan l r
  let cells := liveSlots (left ++ right)
  have fullWidth := RustOwnedQuickSort.width_exact window (front ++ left ++ right ++ suffix) buffer fits live
  have scanBound : scan ≤ window.input.width := by
    simp only [scan, fullWidth, List.length_append]
    omega
  have lengthBound : left.length + right.length ≤ scan := by unfold scan; omega
  have subwindow : slice.input = ⟨window.input.base + front.length, left.length + right.length⟩ := by
    unfold slice region scan l r
    simp only
    congr 1
    have exact : front.length + left.length + right.length - (left.length + right.length) = front.length := by omega
    rw [exact]
  have sliceFit : slice.Fits buffer := by
    have big : window.input.base + window.input.width ≤ buffer.input.length := fits.1
    refine ⟨?_, fits.2⟩
    change slice.input.base + slice.input.width ≤ buffer.input.length
    rw [subwindow]
    dsimp only
    omega
  have laidOut : window.input.slice buffer.input = liveSlots front ++ cells ++ liveSlots suffix := by
    simpa [liveSlots, cells, List.map_append, List.append_assoc] using live
  have localValues : slice.input.slice buffer.input = cells := by
    rw [subwindow, subwindow_slice _ _ _ _ (by omega), laidOut]
    rw [List.append_assoc, ← liveSlots_length front, List.drop_append_length]
    have exact : left.length + right.length = cells.length := by simp [cells]
    rw [exact, List.take_append_length]
  obtain ⟨result, executed, _, _, contents, _, framed, released⟩ :=
    RustOwnedLogicalMerge.runWindow_contract key smallElement policy slice left right leftFlag rightFlag
      buffer sliceFit localValues (by simp only [List.length_append]; omega) space scratch vacant marked
  have descriptor := RustOwnedLogicalMerge.descriptor_of_success key smallElement policy
    slice l r buffer result executed
  refine ⟨result.buffer, ?_, ?_, ?_, released⟩
  · unfold mergeAdjacent
    have bounds : l.length + r.length ≤ scan ∧ scan ≤ window.input.width := ⟨lengthBound, scanBound⟩
    change (if l.length + r.length ≤ scan ∧ scan ≤ window.input.width then _ else _) = _
    rw [ite_eq_left bounds, executed, Option.map_some, descriptor]
    rfl
  · have byRegion : slice.input =
        ⟨window.input.base + (liveSlots front).length, cells.length⟩ := by simp [subwindow, cells]
    have exterior := framed.2.2.1
    rw [byRegion] at exterior contents
    have final := replace_subwindow window.input buffer.input result.buffer.input (liveSlots front) cells
      (liveSlots suffix) _ fits.1 framed.1 laidOut exterior contents
    simpa [liveSlots, List.map_append, List.append_assoc, slice, region] using final
  · apply RustOwnedQuickSort.widenFrame (inner := slice) _ _ (by rfl) (by rfl) framed
    · rw [subwindow]; simp
    · rw [subwindow]; simp only; omega

def collapse (window : Pair) (key : T → K) (smallElement : Bool) (policy : PivotRefPolicy T) (incoming : Depth)
    (arrays : Arrays) (scan : Nat) : Nat → Run → Buffer T → Option (Collapsed T)
  | 0, previous, buffer => some ⟨0, previous, buffer⟩
  | 1, previous, buffer => some ⟨1, previous, buffer⟩
  | active + 2, previous, buffer =>
    match RustDriftParallelOps.read arrays (active + 1) with
    | none => none
    | some (left, depth) =>
      if incoming ≤ depth then
        (mergeAdjacent window key smallElement policy scan left previous buffer).bind fun (merged, after) =>
          collapse window key smallElement policy incoming arrays scan (active + 1) merged after
      else some ⟨active + 2, previous, buffer⟩

theorem collapse_numeric (window : Pair) (key : T → K) (smallElement : Bool) (policy : PivotRefPolicy T) (incoming : Depth)
    (arrays : Arrays) (scan active : Nat) (previous : Run) (before : Buffer T) (out : Collapsed T)
    (ran : collapse window key smallElement policy incoming arrays scan active previous before = some out) :
    RustDriftParallelCollapse.collapse window.scratch.width incoming arrays active previous =
      some (out.active, out.previous) := by
  induction active using Nat.strong_induction_on generalizing previous before out with
  | ind active ih =>
    cases active with
    | zero => cases ran; rfl
    | succ active =>
      cases active with
      | zero => cases ran; rfl
      | succ index =>
        cases observed : RustDriftParallelOps.read arrays (index + 1) with
        | none => simp [collapse, observed] at ran
        | some pair =>
          obtain ⟨left, depth⟩ := pair
          by_cases pops : incoming ≤ depth
          · have tail : (mergeAdjacent window key smallElement policy scan left previous before).bind
                (fun (merged, after) => collapse window key smallElement policy incoming arrays scan (index + 1) merged after) =
                some out := by
              simpa only [collapse, observed, ite_eq_left pops] using ran
            obtain ⟨⟨merged, after⟩, first, remaining⟩ := Option.bind_eq_some_iff.mp tail
            have mergedExact := mergeAdjacent_descriptor window key smallElement policy scan left previous merged before after first
            rw [RustDriftParallelCollapse.collapse_pop _ _ _ _ _ _ _ observed pops, ← mergedExact]
            exact ih (index + 1) (by omega) merged after out remaining
          · have returned : some ⟨index + 2, previous, before⟩ = some out := by
              simpa only [collapse, observed, ite_eq_right pops] using ran
            cases returned
            exact RustDriftParallelCollapse.collapse_stop _ _ _ _ _ _ _ observed pops

def push (window : Pair) (key : T → K) (smallElement : Bool) (policy : PivotRefPolicy T) (incoming : Depth) (state : State T) :
    Option (State T) :=
  (collapse window key smallElement policy incoming state.numeric.arrays state.numeric.scan
    state.numeric.active state.numeric.prev state.buffer).bind fun settled =>
    if settled.active < state.numeric.arrays.1.length ∧ settled.active < state.numeric.arrays.2.length then
      let arrays := RustDriftParallelOps.write state.numeric.arrays settled.active settled.previous incoming
      some ⟨⟨arrays, settled.active + 1, settled.previous, state.numeric.scan⟩, settled.buffer⟩
    else none

theorem push_numeric (window : Pair) (key : T → K) (smallElement : Bool) (policy : PivotRefPolicy T) (incoming : Depth)
    (initial result : State T) (ran : push window key smallElement policy incoming initial = some result) :
    RustDriftParallelCollapse.collapseAndPush window.scratch.width incoming initial.numeric.arrays
      initial.numeric.active initial.numeric.prev = some (result.numeric.arrays, result.numeric.active) ∧
    result.numeric.scan = initial.numeric.scan := by
  unfold push at ran
  obtain ⟨settled, finished, rest⟩ := Option.bind_eq_some_iff.mp ran
  split at rest
  · rename_i room
    cases rest
    have numeric := collapse_numeric window key smallElement policy incoming initial.numeric.arrays initial.numeric.scan
      initial.numeric.active initial.numeric.prev initial.buffer settled finished
    exact ⟨RustDriftParallelCollapse.collapseAndPush_of_collapse _ _ _ _ _ _ _ numeric room.1 room.2, rfl⟩
  · cases rest

open RustDriftOuter (MergeTree)
open RustDriftDriver (TreeState TreeCell collapseTrees stackSource stackSource_cons treeDescriptor_length)
open RustDriftRoot (ForestValid workspace_of_length)
open RustDriftMutableSlice (currentSlice stackOutput treeOutput stackOutput_length treeOutput_length)

def DeferredFit (capacity : Nat) (stack : List (TreeCell T)) (previous : MergeTree T) : Prop :=
  (∀ cell ∈ stack, RustDriftQuicksortWorkspace.LeavesFit capacity cell.tree) ∧
    RustDriftQuicksortWorkspace.LeavesFit capacity previous

theorem collapse_realizes (window : Pair) (key : T → K) (smallElement : Bool) (policy : PivotRefPolicy T) (depth : Depth) (arrays : Arrays)
    (scan : Nat) (stack : List (TreeCell T)) (previous : MergeTree T) (suffix : List T)
    (buffer : Buffer T) (fits : window.Fits buffer) (vacant : VacantScratch window buffer)
    (workspace : window.input.width - window.input.width / 2 ≤ window.scratch.width)
    (scale : window.input.width < RustDriftDriver.scaleBase)
    (scratch : 48 ≤ window.scratch.width)
    (within : scan ≤ window.input.width)
    (mass : (stackSource stack).length + previous.source.length = scan)
    (valid : ForestValid key stack previous) (deferred : DeferredFit window.scratch.width stack previous)
    (initialized : ParallelInitialized window.scratch.width arrays.1 arrays.2 stack)
    (live : window.input.slice buffer.input =
      RustOwnedPartition.liveSlots (currentSlice key window.scratch.width stack previous suffix)) :
    let model := collapseTrees window.scratch.width depth stack previous
    ∃ result, collapse window key smallElement policy depth arrays scan stack.length
        (previous.descriptor window.scratch.width) buffer = some result ∧
      result.active = model.1.length ∧ result.previous = model.2.descriptor window.scratch.width ∧
      window.input.slice result.buffer.input =
        RustOwnedPartition.liveSlots (currentSlice key window.scratch.width model.1 model.2 suffix) ∧
      PhysicalFrame window buffer result.buffer ∧ VacantScratch window result.buffer ∧
      DeferredFit window.scratch.width model.1 model.2 := by
  let cap := window.scratch.width
  have twice : scan ≤ 2 * cap := by dsimp only [cap]; omega
  induction stack generalizing previous buffer with
  | nil =>
    exact ⟨⟨0, previous.descriptor cap, buffer⟩, rfl, rfl, rfl, live,
      PhysicalFrame.refl _ _, vacant, deferred⟩
  | cons top rest ih =>
    cases rest with
    | nil =>
      exact ⟨⟨1, previous.descriptor cap, buffer⟩, rfl, rfl, rfl, live,
        PhysicalFrame.refl _ _, vacant, deferred⟩
    | cons next tail =>
      have observed : RustDriftParallelOps.read arrays (tail.length + 1) =
          some (top.tree.descriptor cap, top.desiredDepth) :=
        RustDriftParallelCollapse.read_top initialized
      by_cases acted : depth ≤ top.desiredDepth
      · let rest := next :: tail
        let leading := stackOutput key cap rest
        let left := treeOutput key cap top.tree
        let right := treeOutput key cap previous
        let merged := MergeTree.node top.tree previous
        have topValid := valid.1 top (List.mem_cons_self ..)
        have restValid : ∀ cell ∈ rest, cell.tree.LeavesValid key :=
          fun cell member => valid.1 cell (List.mem_cons_of_mem _ member)
        have quantities : (stackSource rest).length + top.tree.source.length + previous.source.length = scan := by
          simpa only [rest, stackSource_cons, List.length_append] using mass
        have leadingLength : leading.length = (stackSource rest).length :=
          stackOutput_length key cap rest restValid (by omega)
        have leftLength : left.length = top.tree.source.length :=
          treeOutput_length key cap top.tree topValid (by omega)
        have rightLength : right.length = previous.source.length :=
          treeOutput_length key cap previous valid.2 (by omega)
        have scanExact : leading.length + left.length + right.length = scan := by
          rw [leadingLength, leftLength, rightLength]
          exact quantities
        have room : min left.length right.length ≤ cap := by omega
        have liveExact : window.input.slice buffer.input =
            RustOwnedPartition.liveSlots (leading ++ left ++ right ++ suffix) := by
          simpa only [currentSlice, stackOutput, left, right, leading, rest] using live
        let leftValue := top.tree.eval key cap
        let rightValue := previous.eval key cap
        have topSpace : top.tree.Workspace key cap :=
          workspace_of_length key cap top.tree topValid (by omega)
        have prevSpace : previous.Workspace key cap :=
          workspace_of_length key cap previous valid.2 (by omega)
        have leftDescriptor : top.tree.descriptor cap = ⟨left.length, leftValue.sorted⟩ := by
          rw [← top.tree.eval_descriptor key cap topValid topSpace, leftLength]
          simp only [RustDriftOuter.Segment.descriptor, MergeTree.eval_source]
          rfl
        have rightDescriptor : previous.descriptor cap = ⟨right.length, rightValue.sorted⟩ := by
          rw [← previous.eval_descriptor key cap valid.2 prevSpace, rightLength]
          simp only [RustDriftOuter.Segment.descriptor, MergeTree.eval_source]
          rfl
        have calls : Workspace cap ⟨left.length, leftValue.sorted⟩ ⟨right.length, rightValue.sorted⟩ :=
          ⟨RustDriftQuicksortWorkspace.unsorted_tree_fits key cap top.tree
              (deferred.1 top (List.mem_cons_self ..)),
            RustDriftQuicksortWorkspace.unsorted_tree_fits key cap previous deferred.2, room⟩
        have marks : RustLogicalMergeCorrect.MarkedSorted key left.length leftValue.sorted rightValue.sorted
            (left ++ right) := by
          unfold RustLogicalMergeCorrect.MarkedSorted
          rw [List.take_append_length, List.drop_append_length]
          exact ⟨(top.tree.eval_valid key cap topValid topSpace).sorted,
            (previous.eval_valid key cap valid.2 prevSpace).sorted⟩
        obtain ⟨updated, mergedBy, values, updatedFrame, scratchFree⟩ :=
          mergeAdjacent_realizes window key smallElement policy leading left right suffix
            leftValue.sorted rightValue.sorted buffer fits liveExact scale calls scratch vacant marks
        have wanted : merged.descriptor cap =
            logicalMergeRun cap ⟨left.length, leftValue.sorted⟩ ⟨right.length, rightValue.sorted⟩ := by
          unfold merged MergeTree.descriptor
          rw [leftDescriptor, rightDescriptor]
        have mergedCall : mergeAdjacent window key smallElement policy scan (top.tree.descriptor cap)
            (previous.descriptor cap) buffer = some (merged.descriptor cap, updated) := by
          rw [leftDescriptor, rightDescriptor, wanted, ← scanExact]
          exact mergedBy
        have semantic : treeOutput key cap merged =
            (RustLogicalMerge.run (keyLess key) (RustQuickSortWhole.quickSortFn key) cap left.length
              leftValue.sorted rightValue.sorted (left ++ right)).output := rfl
        have materialized : window.input.slice updated.input =
            RustOwnedPartition.liveSlots (currentSlice key cap rest merged suffix) := by
          simpa only [currentSlice, leading, semantic, cap] using values
        have massNext : (stackSource rest).length + merged.source.length = scan := by
          simp only [merged, MergeTree.source, List.length_append]
          omega
        have fitNext : DeferredFit cap rest merged :=
          ⟨fun cell member => deferred.1 cell (List.mem_cons_of_mem _ member),
            ⟨deferred.1 top (List.mem_cons_self ..), deferred.2⟩⟩
        obtain ⟨finished, continued, steps, descriptor, payload, frames, finalVacant, finalDeferredFit⟩ :=
          ih merged updated (updatedFrame.fits fits) scratchFree massNext ⟨restValid, topValid, valid.2⟩
            fitNext (RustDriftParallelOps.pop_preserves initialized) materialized
        have runtime : collapse window key smallElement policy depth arrays scan (top :: rest).length
            (previous.descriptor cap) buffer = some finished := by
          change collapse window key smallElement policy depth arrays scan (tail.length + 2)
            (previous.descriptor cap) buffer = _
          rw [collapse, observed]
          dsimp only
          rw [ite_eq_left acted, mergedCall]
          exact continued
        rw [collapseTrees, ite_eq_left acted]
        exact ⟨finished, runtime, steps, descriptor, payload, updatedFrame.trans frames, finalVacant, finalDeferredFit⟩
      · have runtime : collapse window key smallElement policy depth arrays scan (tail.length + 2)
            (previous.descriptor cap) buffer =
            some ⟨tail.length + 2, previous.descriptor cap, buffer⟩ := by
          rw [collapse, observed]
          dsimp only
          rw [ite_eq_right acted]
        rw [collapseTrees, ite_eq_right acted]
        exact ⟨_, runtime, rfl, rfl, live, PhysicalFrame.refl _ _, vacant, deferred⟩

open RustDriftDiscovery (LoopHead)
open RustDriftParallelDriver (stateView)

theorem collapseAndPush_contract (window : Pair) (key : T → K) (smallElement : Bool) (policy : PivotRefPolicy T) (depth : Depth)
    (arrays : Arrays) (state : TreeState T) (suffix : List T)
    (buffer : Buffer T) (fits : window.Fits buffer) (vacant : VacantScratch window buffer)
    (workspace : window.input.width - window.input.width / 2 ≤ window.scratch.width)
    (scale : window.input.width < RustDriftDriver.scaleBase)
    (scratch : 48 ≤ window.scratch.width)
    (within : state.scan ≤ window.input.width) (valid : state.Valid window.scratch.width)
    (forest : ForestValid key state.stack state.prev)
    (deferred : DeferredFit window.scratch.width state.stack state.prev)
    (initialized : ParallelInitialized window.scratch.width arrays.1 arrays.2 state.stack)
    (live : window.input.slice buffer.input =
      RustOwnedPartition.liveSlots (currentSlice key window.scratch.width state.stack state.prev suffix)) :
    let cap := window.scratch.width
    let collapsed := collapseTrees cap depth state.stack state.prev
    let next := RustDriftParallelOps.push cap arrays collapsed depth
    ∃ result : Buffer T,
      push window key smallElement policy depth ⟨stateView cap arrays state, buffer⟩ =
        some ⟨⟨next, collapsed.1.length + 1, collapsed.2.descriptor cap, state.scan⟩, result⟩ ∧
      window.input.slice result.input =
        RustOwnedPartition.liveSlots (currentSlice key cap collapsed.1 collapsed.2 suffix) ∧
      PhysicalFrame window buffer result ∧ VacantScratch window result ∧
      DeferredFit cap collapsed.1 collapsed.2 := by
  dsimp only
  let cap := window.scratch.width
  let collapsed := collapseTrees cap depth state.stack state.prev
  have mass : (stackSource state.stack).length + state.prev.source.length = state.scan := by
    simpa only [TreeState.source, List.length_append] using
      RustDriftDiscovery.source_length_eq_scan cap state valid
  obtain ⟨settled, execution, count, descriptor, exact, frames, released, ready⟩ :=
    collapse_realizes window key smallElement policy depth arrays state.scan state.stack state.prev suffix buffer
      fits vacant workspace scale scratch within mass forest deferred initialized live
  have capacity : collapsed.1.length < 66 :=
    Nat.lt_of_le_of_lt (RustDriftParallelCollapse.collapse_stack_length_le
      cap depth arrays state.stack state.prev initialized) (RustDriftStackAccess.stack_capacity cap state valid)
  have room : settled.active < arrays.1.length ∧ settled.active < arrays.2.length := by
    rw [count, initialized.runCapacity, initialized.depthCapacity]
    exact ⟨capacity, capacity⟩
  refine ⟨settled.buffer, ?_, exact, frames, released, ready⟩
  unfold push
  change (collapse window key smallElement policy depth arrays state.scan state.stack.length
    (state.prev.descriptor cap) buffer).bind _ = _
  rw [execution, Option.bind_some]
  have checkedRoom :
      settled.active < (stateView cap arrays state).arrays.1.length ∧
      settled.active < (stateView cap arrays state).arrays.2.length := room
  rw [ite_eq_left checkedRoom]
  change some (State.mk ⟨RustDriftParallelOps.write arrays settled.active settled.previous depth,
    settled.active + 1, settled.previous, state.scan⟩ settled.buffer) = _
  rw [count, descriptor]
  rfl

end RegexRel.RustOwnedDriftCollapse
