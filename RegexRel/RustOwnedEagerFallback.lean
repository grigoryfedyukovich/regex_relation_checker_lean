module

public import RegexRel.RustOwnedCreateRun
public import RegexRel.RustQuickSortEagerScheduler
public import RegexRel.RustDriftParallelFinish
public import RegexRel.RustDriftMutableSlice

@[expose] public section

namespace RegexRel.RustOwnedEagerFallback

open RustOwnedStorage
open RustOwnedWindow (Window Pair)
open RustDriftScheduler (Run Depth)
open RustDriftParallelOps (Arrays)
open RustDriftDriver (minGoodRunLen)
open RustStableSmallSort (generalThreshold)
open RustDriftParallelDriver (checkedDepth)

universe u v
variable {T : Type u}

structure State (T : Type u) where
  numeric : RustDriftParallelDriver.State
  buffer : Buffer T

structure Collapsed (T : Type u) where
  active : Nat
  previous : Run
  buffer : Buffer T

def mergeWindow (window : Pair) (scan : Nat) (left right : Run) : Pair :=
  ⟨⟨window.input.base + (scan - (left.length + right.length)), left.length + right.length⟩,
    ⟨window.scratch.base, min left.length right.length⟩⟩

/-- Eager descent into a recursive sorter has no branch here. A pair is
admitted only when both initialized descriptors are already sorted. -/
def mergeSorted (window : Pair) (less : T → T → Bool) (scan : Nat) (left right : Run)
    (buffer : Buffer T) : Option (Run × Buffer T) :=
  if left.sorted && right.sorted then
    if left.length + right.length ≤ scan ∧ scan ≤ window.input.width ∧
        min left.length right.length ≤ window.scratch.width then
      if left.length = 0 ∨ right.length = 0 then
        some (⟨left.length + right.length, true⟩, buffer)
      else
        (RustOwnedMergeWindow.runWindow (mergeWindow window scan left right) less left.length buffer).map
          fun result => (⟨left.length + right.length, true⟩, result.buffer)
    else none
  else none

theorem mergeSorted_descriptor (window : Pair) (less : T → T → Bool) (scan : Nat)
    (left right result : Run) (before after : Buffer T)
    (ran : mergeSorted window less scan left right before = some (result, after)) :
    left.sorted = true ∧ right.sorted = true ∧
      result = RustDriftScheduler.logicalMergeRun window.scratch.width left right := by
  unfold mergeSorted at ran
  split at ran
  · rename_i sorted
    have ordered := Bool.and_eq_true_iff.mp sorted
    have expected : RustDriftScheduler.logicalMergeRun window.scratch.width left right =
        ⟨left.length + right.length, true⟩ := by
      simp [RustDriftScheduler.logicalMergeRun, ordered.1]
    refine ⟨ordered.1, ordered.2, ?_⟩
    split at ran
    · split at ran
      · cases ran
        exact expected.symm
      · obtain ⟨merged, _, same⟩ := Option.map_eq_some_iff.mp ran
        exact (congrArg Prod.fst same).symm.trans expected.symm
    · cases ran
  · cases ran

/-- Every selected pop reads its exact paired descriptor/depth slot. Its
payload merge occurs before the next pop is considered. -/
def collapse (window : Pair) (less : T → T → Bool) (incoming : Depth)
    (arrays : Arrays) (scan : Nat) : Nat → Run → Buffer T → Option (Collapsed T)
  | 0, previous, buffer => some ⟨0, previous, buffer⟩
  | 1, previous, buffer => some ⟨1, previous, buffer⟩
  | active + 2, previous, buffer =>
    match RustDriftParallelOps.read arrays (active + 1) with
    | none => none
    | some (left, depth) =>
      if incoming ≤ depth then
        (mergeSorted window less scan left previous buffer).bind fun (merged, after) =>
          collapse window less incoming arrays scan (active + 1) merged after
      else some ⟨active + 2, previous, buffer⟩

theorem collapse_numeric (window : Pair) (less : T → T → Bool) (incoming : Depth)
    (arrays : Arrays) (scan active : Nat) (previous : Run) (before : Buffer T) (out : Collapsed T)
    (ran : collapse window less incoming arrays scan active previous before = some out) :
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
          · have tail : (mergeSorted window less scan left previous before).bind
                (fun (merged, after) => collapse window less incoming arrays scan (index + 1) merged after) =
                some out := by
              simpa only [collapse, observed, ite_eq_left pops] using ran
            obtain ⟨⟨merged, after⟩, first, remaining⟩ := Option.bind_eq_some_iff.mp tail
            have mergedExact := (mergeSorted_descriptor window less scan left previous merged before after first).2.2
            rw [RustDriftParallelCollapse.collapse_pop _ _ _ _ _ _ _ observed pops, ← mergedExact]
            exact ih (index + 1) (by omega) merged after out remaining
          · have returned : some ⟨index + 2, previous, before⟩ = some out := by
              simpa only [collapse, observed, ite_eq_right pops] using ran
            cases returned
            exact RustDriftParallelCollapse.collapse_stop _ _ _ _ _ _ _ observed pops

def push (window : Pair) (less : T → T → Bool) (incoming : Depth) (state : State T) :
    Option (State T) :=
  (collapse window less incoming state.numeric.arrays state.numeric.scan
    state.numeric.active state.numeric.prev state.buffer).bind fun settled =>
    if settled.active < state.numeric.arrays.1.length ∧ settled.active < state.numeric.arrays.2.length then
      let arrays := RustDriftParallelOps.write state.numeric.arrays settled.active settled.previous incoming
      some ⟨⟨arrays, settled.active + 1, settled.previous, state.numeric.scan⟩, settled.buffer⟩
    else none

theorem push_numeric (window : Pair) (less : T → T → Bool) (incoming : Depth)
    (initial result : State T) (ran : push window less incoming initial = some result) :
    RustDriftParallelCollapse.collapseAndPush window.scratch.width incoming initial.numeric.arrays
      initial.numeric.active initial.numeric.prev = some (result.numeric.arrays, result.numeric.active) ∧
    result.numeric.scan = initial.numeric.scan := by
  unfold push at ran
  obtain ⟨settled, finished, rest⟩ := Option.bind_eq_some_iff.mp ran
  split at rest
  · rename_i room
    cases rest
    have numeric := collapse_numeric window less incoming initial.numeric.arrays initial.numeric.scan
      initial.numeric.active initial.numeric.prev initial.buffer settled finished
    exact ⟨RustDriftParallelCollapse.collapseAndPush_of_collapse _ _ _ _ _ _ _ numeric room.1 room.2, rfl⟩
  · cases rest

def suffixWindow (window : Pair) (scan : Nat) : Pair :=
  ⟨⟨window.input.base + scan, window.input.width - scan⟩, window.scratch⟩

def step (window : Pair) (less : T → T → Bool) (smallElement : Bool) (state : State T) :
    Option (State T) :=
  (RustOwnedCreateRun.createWindow (suffixWindow window state.numeric.scan) less smallElement
    (minGoodRunLen window.input.width) generalThreshold true state.buffer).bind fun created =>
    if created.sorted ∧ 0 < created.length ∧ state.numeric.scan + created.length ≤ window.input.width then
      let next : Run := ⟨created.length, created.sorted⟩
      (checkedDepth window.input.width state.numeric.scan state.numeric.prev next).bind fun depth =>
        (push window less depth ⟨state.numeric, created.buffer⟩).map fun settled =>
          ⟨{ settled.numeric with prev := next, scan := settled.numeric.scan + next.length }, settled.buffer⟩
    else none

def loop (window : Pair) (less : T → T → Bool) (smallElement : Bool) :
    Nat → State T → Option (State T)
  | fuel, state =>
    if state.numeric.scan = window.input.width then some state
    else match fuel with
      | 0 => none
      | fuel + 1 => (step window less smallElement state).bind (loop window less smallElement fuel)

def finish (window : Pair) (less : T → T → Bool) (state : State T) : Option (State T) :=
  (push window less RustDriftScheduler.rootDepth state).bind fun finished =>
    if finished.numeric.active = 2 then
      match RustDriftParallelOps.read finished.numeric.arrays 1 with
      | some (root, _) =>
        if root.sorted ∧ root.length = window.input.width then
          some ⟨{ finished.numeric with prev := root }, finished.buffer⟩
        else none
      | none => none
    else none

def runWindow (window : Pair) (less : T → T → Bool) (smallElement : Bool)
    (buffer : Buffer T) : Option (State T) :=
  if window.input.base + window.input.width ≤ buffer.input.length then
    if window.input.width < 2 then
      let initial := RustDriftParallelDriver.initial
      some ⟨⟨initial.arrays, initial.active, ⟨window.input.width, true⟩, window.input.width⟩, buffer⟩
    else
      (loop window less smallElement window.input.width ⟨RustDriftParallelDriver.initial, buffer⟩).bind
        (finish window less)
  else none

theorem subwindow_slice (window : Window) (cells : List (Cell T)) (base count : Nat)
    (fits : base + count ≤ window.width) :
    (Window.mk (window.base + base) count).slice cells = ((window.slice cells).drop base).take count := by
  have room : count ≤ window.width - base := by omega
  simp only [Window.slice, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left room]

private theorem take_at (before merged after : List (Cell T)) :
    (before ++ merged ++ after).take before.length = before := by
  rw [List.append_assoc, List.take_append_length]

private theorem middle_at (before merged after : List (Cell T)) :
    ((before ++ merged ++ after).drop before.length).take merged.length = merged := by
  rw [List.append_assoc, List.drop_append_length, List.take_append_length]

private theorem drop_at (before merged after : List (Cell T)) :
    (before ++ merged ++ after).drop (before.length + merged.length) = after := by
  simpa only [List.length_append] using
    (List.drop_append_length (l₁ := before ++ merged) (l₂ := after))

/-- An exterior frame on the physical subwindow fixes both adjacent pieces
of the enclosing owned window. -/
theorem replace_subwindow (window : Window) (before after : List (Cell T))
    (left current right output : List (Cell T))
    (fits : window.Fits before) (capacity : after.length = before.length)
    (layout : window.slice before = left ++ current ++ right)
    (frame : (Window.mk (window.base + left.length) current.length).Exterior before after)
    (replaced : (Window.mk (window.base + left.length) current.length).slice after = output) :
    window.slice after = left ++ output ++ right := by
  have beforeLen : (window.slice before).length = window.width := window.slice_length before fits
  have fitsAfter : window.Fits after := by unfold Window.Fits at *; omega
  have afterLen := window.slice_length after fitsAfter
  have pieces := congrArg List.length layout
  simp only [List.length_append, beforeLen] at pieces
  have bounds : left.length + current.length ≤ window.width := by omega
  have pre : (window.slice after).take left.length = (window.slice before).take left.length := by
    apply List.ext_getElem?
    intro i
    by_cases inside : i < left.length
    · have within : i < window.width := by omega
      rw [List.getElem?_take_of_lt inside, List.getElem?_take_of_lt inside,
        RustOwnedWindow.read_translate window after i within,
        RustOwnedWindow.read_translate window before i within]
      exact frame _ (Or.inl (by dsimp; omega))
    · rw [List.getElem?_eq_none (by simp only [List.length_take]; omega),
        List.getElem?_eq_none (by simp only [List.length_take]; omega)]
  have post : (window.slice after).drop (left.length + current.length) =
      (window.slice before).drop (left.length + current.length) := by
    apply List.ext_getElem?
    intro i
    by_cases inside : left.length + current.length + i < window.width
    · rw [List.getElem?_drop, List.getElem?_drop,
        RustOwnedWindow.read_translate window after _ inside,
        RustOwnedWindow.read_translate window before _ inside]
      exact frame _ (Or.inr (by dsimp; omega))
    · rw [List.getElem?_eq_none (by simp only [List.length_drop, afterLen]; omega),
        List.getElem?_eq_none (by simp only [List.length_drop, beforeLen]; omega)]
  rw [layout, take_at] at pre
  rw [layout, drop_at] at post
  have replacement : ((window.slice after).drop left.length).take current.length = output := by
    rw [← subwindow_slice _ _ _ _ bounds]
    exact replaced
  calc
    window.slice after =
        (window.slice after).take (left.length + current.length) ++
          (window.slice after).drop (left.length + current.length) :=
      (List.take_append_drop _ _).symm
    _ = left ++ output ++ right := by
      rw [List.take_add, pre, replacement, post]

theorem scratch_restored (outer : Window) (width : Nat) (before after : List (Cell T))
    (fits : outer.Fits before) (capacity : after.length = before.length)
    (frame : (Window.mk outer.base width).Exterior before after)
    (vacant : projectSlots (outer.slice before) = List.replicate outer.width none)
    (prefixVacant : projectSlots ((Window.mk outer.base width).slice after) = List.replicate width none) :
    projectSlots (outer.slice after) = List.replicate outer.width none := by
  have fitsAfter : outer.Fits after := by unfold Window.Fits at *; omega
  apply List.ext_getElem?
  intro i
  by_cases inside : i < outer.width
  · have expected : (List.replicate outer.width (none : Option T))[i]? = some none :=
      List.getElem?_replicate_of_lt inside
    rw [projectSlots_get, RustOwnedWindow.read_translate outer after i inside, expected]
    by_cases accessed : i < width
    · have actual := congrArg (fun l : List (Option T) => l[i]?) prefixVacant
      rw [projectSlots_get, RustOwnedWindow.read_translate (Window.mk outer.base width) after i accessed,
        List.getElem?_replicate_of_lt accessed] at actual
      exact actual
    · have same : after[outer.base + i]? = before[outer.base + i]? :=
        frame _ (Or.inr (by dsimp; omega))
      rw [same]
      have actual := congrArg (fun l : List (Option T) => l[i]?) vacant
      rw [projectSlots_get, RustOwnedWindow.read_translate outer before i inside, expected] at actual
      exact actual
  · have length := outer.slice_length after fitsAfter
    rw [List.getElem?_eq_none (by simp only [projectSlots_length, length]; omega),
      List.getElem?_eq_none (by simp only [List.length_replicate]; omega)]

/-- Use the actual scratch storage, with the active prefix narrowed to the
shorter of the two adjacent runs. The semantic merge dispatch is independent
of surplus scratch capacity after its guard succeeds. -/
theorem mergeSorted_exact (window : Pair) (less : T → T → Bool)
    (front left right tail : List T) (buffer : Buffer T)
    (fits : window.Fits buffer)
    (live : window.input.slice buffer.input = RustOwnedPartition.liveSlots (front ++ left ++ right ++ tail))
    (vacant : projectSlots (window.scratch.slice buffer.scratch) = List.replicate window.scratch.width none)
    (room : min left.length right.length ≤ window.scratch.width) :
    let l : Run := ⟨left.length, true⟩
    let r : Run := ⟨right.length, true⟩
    let scan := front.length + left.length + right.length
    let semantic := RustMergeRuns.run less window.scratch.width left.length (left ++ right)
    ∃ result, mergeSorted window less scan l r buffer = some (⟨left.length + right.length, true⟩, result) ∧
      window.input.slice result.input = RustOwnedPartition.liveSlots (front ++ semantic.output ++ tail) ∧
      result.input.length = buffer.input.length ∧ result.scratch.length = buffer.scratch.length ∧
      RustOwnedWindow.Frames window buffer result ∧
      projectSlots (window.scratch.slice result.scratch) = List.replicate window.scratch.width none := by
  dsimp only
  let l : Run := ⟨left.length, true⟩
  let r : Run := ⟨right.length, true⟩
  let scan := front.length + left.length + right.length
  let needed := min left.length right.length
  let area := mergeWindow window scan l r
  have whole : window.input.width = front.length + (left.length + right.length) + tail.length := by
    have h := congrArg List.length live
    simp only [window.input.slice_length _ fits.1, RustOwnedPartition.liveSlots, List.length_map,
      List.length_append] at h
    omega
  have areaInput : area.input = ⟨window.input.base + front.length, (left ++ right).length⟩ := by
    have offset : scan - (left.length + right.length) = front.length := by dsimp [scan]; omega
    simp only [area, mergeWindow, l, r, List.length_append, offset]
  have areaScratch : area.scratch = ⟨window.scratch.base, needed⟩ := rfl
  have limits : left.length + right.length ≤ scan ∧ scan ≤ window.input.width ∧
      needed ≤ window.scratch.width := by dsimp only [scan]; omega
  by_cases empty : left.length = 0 ∨ right.length = 0
  · have idle : RustMergeRuns.run less window.scratch.width left.length (left ++ right) =
        RustMergeRuns.idle (left ++ right) := by
      apply RustMergeRuns.run_refused
      simp only [List.length_append]
      omega
    refine ⟨buffer, ?_, ?_, rfl, rfl, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, vacant⟩
    · change mergeSorted window less scan l r buffer = _
      have enabled : (l.sorted && r.sorted) = true := rfl
      have safe : l.length + r.length ≤ scan ∧ scan ≤ window.input.width ∧
          min l.length r.length ≤ window.scratch.width := limits
      unfold mergeSorted
      rw [ite_eq_left enabled, ite_eq_left safe, ite_eq_left empty]
    · rw [idle]
      simpa only [RustMergeRuns.idle, List.append_assoc] using live
  · have areasFit : area.Fits buffer := by
      constructor
      · have outer := fits.1
        change window.input.base + window.input.width ≤ buffer.input.length at outer
        change area.input.base + area.input.width ≤ buffer.input.length
        rw [areaInput]
        simp only [List.length_append]
        omega
      · have outer := fits.2
        change window.scratch.base + window.scratch.width ≤ buffer.scratch.length at outer
        change area.scratch.base + area.scratch.width ≤ buffer.scratch.length
        rw [areaScratch]
        dsimp only
        omega
    have inputLayout : window.input.slice buffer.input =
        RustOwnedPartition.liveSlots front ++ RustOwnedPartition.liveSlots (left ++ right) ++
          RustOwnedPartition.liveSlots tail := by
      simpa [RustOwnedPartition.liveSlots, List.map_append, List.append_assoc] using live
    have sizes : front.length + (left ++ right).length ≤ window.input.width := by
      rw [List.length_append]
      omega
    have areaValues :
        area.input.slice buffer.input = RustOwnedPartition.liveSlots (left ++ right) := by
      rw [areaInput, subwindow_slice _ _ _ _ sizes, inputLayout]
      have a : (RustOwnedPartition.liveSlots front).length = front.length := by
        simp [RustOwnedPartition.liveSlots]
      have b : (RustOwnedPartition.liveSlots (left ++ right)).length = (left ++ right).length := by
        simp [RustOwnedPartition.liveSlots]
      simpa only [a, b] using middle_at (RustOwnedPartition.liveSlots front)
        (RustOwnedPartition.liveSlots (left ++ right)) (RustOwnedPartition.liveSlots tail)
    have enough : needed ≤ window.scratch.width := room
    have narrowed : projectSlots (area.scratch.slice buffer.scratch) =
        List.replicate needed none := by
      rw [areaScratch]
      have scope : (Window.mk window.scratch.base needed).slice buffer.scratch =
        (window.scratch.slice buffer.scratch).take needed := by
        simp only [Window.slice, List.take_take, Nat.min_eq_left enough]
      rw [scope]
      simpa only [projectSlots, List.map_take, List.take_replicate, Nat.min_eq_left enough] using
        congrArg (List.take needed) vacant
    have width : area.input.width = (left ++ right).length := by rw [areaInput]
    have saved : min left.length (area.input.width - left.length) = needed := by
      rw [width, List.length_append, Nat.add_sub_cancel_left]
    have permitted : ¬RustOwnedMergeWindow.refuses area left.length := by
      change ¬(left.length = 0 ∨ area.input.width ≤ left.length ∨
        needed < min left.length (area.input.width - left.length))
      rw [saved, width]
      simp only [List.length_append]
      omega
    obtain ⟨merged, ran, _, _, output, frame, released⟩ :=
      RustOwnedMergeWindow.runWindow_contract area less left.length (left ++ right) buffer areasFit
        width (by
          rw [areaValues]
          simp [RustOwnedPartition.liveSlots, projectSlots, Cell.owned, List.map_map, Function.comp_def])
        (fun _ => by rw [saved, narrowed, List.take_replicate, Nat.min_self])
    have sameOutput :
        RustMergeRuns.run less area.scratch.width left.length (left ++ right) =
          RustMergeRuns.run less window.scratch.width left.length (left ++ right) := by
      rw [areaScratch]
      have remaining : (left ++ right).length - left.length = right.length := by
        simp
      have notIdle : ¬(left.length = 0 ∨ (left ++ right).length ≤ left.length ∨
          window.scratch.width < min left.length ((left ++ right).length - left.length)) := by
        rw [remaining]
        simp only [List.length_append]
        omega
      have notNarrowIdle : ¬(left.length = 0 ∨ (left ++ right).length ≤ left.length ∨
          needed < min left.length ((left ++ right).length - left.length)) := by
        rw [remaining]
        simp only [List.length_append, needed]
        omega
      unfold RustMergeRuns.run
      rw [ite_eq_right notNarrowIdle, ite_eq_right notIdle]
    have physical :
        mergeSorted window less scan l r buffer = some (⟨left.length + right.length, true⟩, merged.buffer) := by
      have safe : l.length + r.length ≤ scan ∧ scan ≤ window.input.width ∧
          min l.length r.length ≤ window.scratch.width := limits
      unfold mergeSorted
      rw [ite_eq_left (show (l.sorted && r.sorted) = true from rfl), ite_eq_left safe, ite_eq_right empty]
      change (RustOwnedMergeWindow.runWindow area less left.length buffer).map _ = _
      rw [ran]
      rfl
    refine ⟨merged.buffer, physical, ?_, frame.inputLength, frame.scratchLength, ?_, ?_⟩
    · rw [sameOutput] at output
      have windowFrame := frame.exterior.1
      rw [areaInput] at windowFrame output
      have leftSize : (RustOwnedPartition.liveSlots front).length = front.length := by
        simp [RustOwnedPartition.liveSlots]
      have middleSize : (RustOwnedPartition.liveSlots (left ++ right)).length = (left ++ right).length := by
        simp [RustOwnedPartition.liveSlots]
      have rebuilt := replace_subwindow window.input buffer.input merged.buffer.input
        (RustOwnedPartition.liveSlots front) (RustOwnedPartition.liveSlots (left ++ right))
        (RustOwnedPartition.liveSlots tail)
        (RustOwnedPartition.liveSlots (RustMergeRuns.run less window.scratch.width left.length (left ++ right)).output)
        fits.1 frame.inputLength inputLayout
        (by rw [leftSize, middleSize]; exact windowFrame)
        (by rw [leftSize, middleSize]; exact output)
      simpa [RustOwnedPartition.liveSlots, List.map_append] using rebuilt
    · constructor
      · intro i exterior
        apply frame.exterior.1
        rw [areaInput]
        change i < window.input.base + front.length ∨
          window.input.base + front.length + (left ++ right).length ≤ i
        rcases exterior with before | after
        · exact Or.inl (by omega)
        · exact Or.inr (by simp only [List.length_append]; omega)
      · intro i exterior
        apply frame.exterior.2
        rw [areaScratch]
        change i < window.scratch.base ∨ window.scratch.base + needed ≤ i
        rcases exterior with before | after
        · exact Or.inl before
        · exact Or.inr (by omega)
    · have releasedPrefix := released permitted
      rw [saved] at releasedPrefix
      have frames := frame.exterior.2
      rw [areaScratch] at frames
      exact scratch_restored _ _ _ _ fits.2 frame.scratchLength frames vacant releasedPrefix

open RustDriftDriver (TreeCell TreeState collapseTrees treeDescriptor_length stackSource stackSource_cons)
open RustDriftOuter (MergeTree mergeSegment mergeResult)
open RustDriftMutableSlice (currentSlice treeOutput stackOutput treeOutput_length stackOutput_length)
open RustDriftRoot (ForestValid workspace_of_length)
open RustDriftParallelStack (ParallelInitialized)

variable {K : Type v} [LinearOrder K]

def Marked (scratch : Nat) (stack : List (TreeCell T)) (previous : MergeTree T) : Prop :=
  (∀ cell ∈ stack, (cell.tree.descriptor scratch).sorted = true) ∧
    (previous.descriptor scratch).sorted = true

def PhysicalFrame (window : Pair) (before after : Buffer T) : Prop :=
  after.input.length = before.input.length ∧ after.scratch.length = before.scratch.length ∧
    RustOwnedWindow.Frames window before after

theorem PhysicalFrame.refl (window : Pair) (buffer : Buffer T) : PhysicalFrame window buffer buffer :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem PhysicalFrame.trans {window : Pair} {initial middle last : Buffer T}
    (first : PhysicalFrame window initial middle) (next : PhysicalFrame window middle last) :
    PhysicalFrame window initial last :=
  ⟨next.1.trans first.1, next.2.1.trans first.2.1, RustOwnedWindow.compose_frames first.2.2 next.2.2⟩

theorem PhysicalFrame.fits {window : Pair} {initial last : Buffer T}
    (frame : PhysicalFrame window initial last) (within : window.Fits initial) : window.Fits last := by
  unfold Pair.Fits Window.Fits at *
  rw [frame.1, frame.2.1]
  exact within

def VacantScratch (window : Pair) (buffer : Buffer T) : Prop :=
  projectSlots (window.scratch.slice buffer.scratch) = List.replicate window.scratch.width none

/-- The proof witness does not influence the run-array reads or the checked
payload merge. It identifies the actual adjacent materialized trees. -/
theorem collapse_realizes (window : Pair) (key : T → K) (depth : Depth) (arrays : Arrays)
    (scan : Nat) (stack : List (TreeCell T)) (previous : MergeTree T) (suffix : List T)
    (buffer : Buffer T) (fits : window.Fits buffer) (vacant : VacantScratch window buffer)
    (workspace : window.input.width - window.input.width / 2 ≤ window.scratch.width)
    (within : scan ≤ window.input.width)
    (mass : (stackSource stack).length + previous.source.length = scan)
    (valid : ForestValid key stack previous) (marked : Marked window.scratch.width stack previous)
    (initialized : ParallelInitialized window.scratch.width arrays.1 arrays.2 stack)
    (live : window.input.slice buffer.input =
      RustOwnedPartition.liveSlots (currentSlice key window.scratch.width stack previous suffix)) :
    let model := collapseTrees window.scratch.width depth stack previous
    ∃ result, collapse window (RustInsertionSort.keyLess key) depth arrays scan stack.length
        (previous.descriptor window.scratch.width) buffer = some result ∧
      result.active = model.1.length ∧ result.previous = model.2.descriptor window.scratch.width ∧
      window.input.slice result.buffer.input =
        RustOwnedPartition.liveSlots (currentSlice key window.scratch.width model.1 model.2 suffix) ∧
      PhysicalFrame window buffer result.buffer ∧ VacantScratch window result.buffer ∧
      Marked window.scratch.width model.1 model.2 := by
  let cap := window.scratch.width
  let less := RustInsertionSort.keyLess key
  have twice : scan ≤ 2 * cap := by dsimp only [cap]; omega
  induction stack generalizing previous buffer with
  | nil =>
    exact ⟨⟨0, previous.descriptor cap, buffer⟩, rfl, rfl, rfl, live,
      PhysicalFrame.refl _ _, vacant, marked⟩
  | cons top rest ih =>
    cases rest with
    | nil =>
      exact ⟨⟨1, previous.descriptor cap, buffer⟩, rfl, rfl, rfl, live,
        PhysicalFrame.refl _ _, vacant, marked⟩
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
        obtain ⟨updated, mergedBy, values, inputCount, scratchCount, exterior, scratchFree⟩ :=
          mergeSorted_exact window less leading left right suffix buffer fits liveExact vacant room
        have leftFlag := marked.1 top (List.mem_cons_self ..)
        have rightFlag := marked.2
        have leftDescriptor : top.tree.descriptor cap = ⟨left.length, true⟩ := by
          cases descriptor : top.tree.descriptor cap with
          | mk length sorted =>
            have exactLength := treeDescriptor_length cap top.tree
            rw [descriptor] at exactLength leftFlag
            change length = _ at exactLength
            change sorted = true at leftFlag
            rw [leftLength, ← exactLength, leftFlag]
        have rightDescriptor : previous.descriptor cap = ⟨right.length, true⟩ := by
          cases descriptor : previous.descriptor cap with
          | mk length sorted =>
            have exactLength := treeDescriptor_length cap previous
            rw [descriptor] at exactLength rightFlag
            change length = _ at exactLength
            change sorted = true at rightFlag
            rw [rightLength, ← exactLength, rightFlag]
        have wanted : merged.descriptor cap = ⟨left.length + right.length, true⟩ := by
          simp [merged, MergeTree.descriptor, leftDescriptor, rightDescriptor, RustDriftScheduler.logicalMergeRun]
        have mergedCall : mergeSorted window less scan (top.tree.descriptor cap)
            (previous.descriptor cap) buffer = some (merged.descriptor cap, updated) := by
          rw [leftDescriptor, rightDescriptor, wanted, ← scanExact]
          exact mergedBy
        have topSpace : top.tree.Workspace key cap :=
          workspace_of_length key cap top.tree topValid (by omega)
        have prevSpace : previous.Workspace key cap :=
          workspace_of_length key cap previous valid.2 (by omega)
        have modelLeft : (top.tree.eval key cap).sorted = true := by
          have agreement := top.tree.eval_descriptor key cap topValid topSpace
          exact (congrArg Run.sorted agreement).trans leftFlag
        have modelRight : (previous.eval key cap).sorted = true := by
          have agreement := previous.eval_descriptor key cap valid.2 prevSpace
          exact (congrArg Run.sorted agreement).trans rightFlag
        have semantic : treeOutput key cap merged =
            (RustMergeRuns.run less cap left.length (left ++ right)).output := by
          change (RustLogicalMerge.run less (RustQuickSortWhole.quickSortFn key) cap left.length
            (top.tree.eval key cap).sorted (previous.eval key cap).sorted (left ++ right)).output = _
          rw [modelLeft, modelRight, RustLogicalMerge.run_both_sorted, RustMergeReplay.run_eq]
        have materialized : window.input.slice updated.input =
            RustOwnedPartition.liveSlots (currentSlice key cap rest merged suffix) := by
          simpa only [currentSlice, leading, semantic, cap] using values
        have updatedFrame : PhysicalFrame window buffer updated := ⟨inputCount, scratchCount, exterior⟩
        have massNext : (stackSource rest).length + merged.source.length = scan := by
          simp only [merged, MergeTree.source, List.length_append]
          omega
        have sortedNext : Marked cap rest merged :=
          ⟨fun cell member => marked.1 cell (List.mem_cons_of_mem _ member),
            by rw [wanted]⟩
        obtain ⟨finished, continued, steps, descriptor, payload, frames, finalVacant, finalMarked⟩ :=
          ih merged updated (updatedFrame.fits fits) scratchFree massNext ⟨restValid, topValid, valid.2⟩
            sortedNext (RustDriftParallelOps.pop_preserves initialized) materialized
        have runtime : collapse window less depth arrays scan (top :: rest).length
            (previous.descriptor cap) buffer = some finished := by
          change collapse window less depth arrays scan (tail.length + 2)
            (previous.descriptor cap) buffer = _
          rw [collapse, observed]
          dsimp only
          rw [ite_eq_left acted, mergedCall]
          exact continued
        rw [collapseTrees, ite_eq_left acted]
        exact ⟨finished, runtime, steps, descriptor, payload, updatedFrame.trans frames, finalVacant, finalMarked⟩
      · have runtime : collapse window less depth arrays scan (tail.length + 2)
            (previous.descriptor cap) buffer =
            some ⟨tail.length + 2, previous.descriptor cap, buffer⟩ := by
          rw [collapse, observed]
          dsimp only
          rw [ite_eq_right acted]
        rw [collapseTrees, ite_eq_right acted]
        exact ⟨_, runtime, rfl, rfl, live, PhysicalFrame.refl _ _, vacant, marked⟩

open RustDriftDiscovery (LoopHead)
open RustDriftParallelDriver (stateView)

theorem push_realizes (window : Pair) (key : T → K) (depth : Depth)
    (arrays : Arrays) (state : TreeState T) (suffix : List T)
    (buffer : Buffer T) (fits : window.Fits buffer) (vacant : VacantScratch window buffer)
    (workspace : window.input.width - window.input.width / 2 ≤ window.scratch.width)
    (within : state.scan ≤ window.input.width) (valid : state.Valid window.scratch.width)
    (forest : ForestValid key state.stack state.prev)
    (marked : Marked window.scratch.width state.stack state.prev)
    (initialized : ParallelInitialized window.scratch.width arrays.1 arrays.2 state.stack)
    (live : window.input.slice buffer.input =
      RustOwnedPartition.liveSlots (currentSlice key window.scratch.width state.stack state.prev suffix)) :
    let cap := window.scratch.width
    let collapsed := collapseTrees cap depth state.stack state.prev
    let next := RustDriftParallelOps.push cap arrays collapsed depth
    ∃ result : Buffer T,
      push window (RustInsertionSort.keyLess key) depth ⟨stateView cap arrays state, buffer⟩ =
        some ⟨⟨next, collapsed.1.length + 1, collapsed.2.descriptor cap, state.scan⟩, result⟩ ∧
      window.input.slice result.input =
        RustOwnedPartition.liveSlots (currentSlice key cap collapsed.1 collapsed.2 suffix) ∧
      PhysicalFrame window buffer result ∧ VacantScratch window result ∧
      Marked cap collapsed.1 collapsed.2 := by
  dsimp only
  let cap := window.scratch.width
  let collapsed := collapseTrees cap depth state.stack state.prev
  have mass : (stackSource state.stack).length + state.prev.source.length = state.scan := by
    simpa only [TreeState.source, List.length_append] using
      RustDriftDiscovery.source_length_eq_scan cap state valid
  obtain ⟨settled, execution, count, descriptor, exact, frames, released, ready⟩ :=
    collapse_realizes window key depth arrays state.scan state.stack state.prev suffix buffer
      fits vacant workspace within mass forest marked initialized live
  have capacity : collapsed.1.length < 66 :=
    Nat.lt_of_le_of_lt (RustDriftParallelCollapse.collapse_stack_length_le
      cap depth arrays state.stack state.prev initialized) (RustDriftStackAccess.stack_capacity cap state valid)
  have room : settled.active < arrays.1.length ∧ settled.active < arrays.2.length := by
    rw [count, initialized.runCapacity, initialized.depthCapacity]
    exact ⟨capacity, capacity⟩
  refine ⟨settled.buffer, ?_, exact, frames, released, ready⟩
  unfold push
  change (collapse window (RustInsertionSort.keyLess key) depth arrays state.scan state.stack.length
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

private theorem eager_flag (less : T → T → Bool) (smallSort : List T → List T)
    (minimum threshold : Nat) (entries : List T) :
    (RustDriftCreateRun.create less smallSort minimum threshold true entries).sorted = true := by
  unfold RustDriftCreateRun.create
  by_cases scan : minimum ≤ entries.length
  · rw [ite_eq_left scan]
    dsimp only
    split <;> rfl
  · rw [ite_eq_right scan]
    rfl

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

theorem create_suffix_realizes (window : Pair) (key : T → K) (smallElement : Bool)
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
      (minGoodRunLen window.input.width) generalThreshold true remaining
    ∃ created, RustOwnedCreateRun.createWindow (suffixWindow window state.scan) less smallElement
      (minGoodRunLen window.input.width) generalThreshold true buffer = some created ∧
      created.length = semantic.length ∧ created.sorted = true ∧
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
    (minGoodRunLen window.input.width) generalThreshold true buffer remaining fitRegion
    (by rw [materialized, project_liveSlots]) seedSpace vacant
  have sorted : created.sorted = true :=
    proof.flag.trans (eager_flag less _ _ _ _)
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
  refine ⟨created, ran, proof.length, sorted, ?_, ?_, proof.scratchReleased⟩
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

theorem step_realizes (window : Pair) (key : T → K) (smallElement : Bool)
    (entries remaining : List T) (state : TreeState T) (arrays : Arrays) (buffer : Buffer T)
    (width : window.input.width = entries.length)
    (nonempty : 0 < remaining.length)
    (head : LoopHead key entries window.scratch.width state remaining)
    (fits : window.Fits buffer) (vacant : VacantScratch window buffer)
    (workspace : window.input.width - window.input.width / 2 ≤ window.scratch.width)
    (scratchMinimum : 48 ≤ window.scratch.width)
    (marked : Marked window.scratch.width state.stack state.prev)
    (initialized : ParallelInitialized window.scratch.width arrays.1 arrays.2 state.stack)
    (live : window.input.slice buffer.input =
      RustOwnedPartition.liveSlots (currentSlice key window.scratch.width state.stack state.prev remaining)) :
    let cap := window.scratch.width
    let tree := createRunTree key smallElement entries.length true remaining
    ∀ bounds : StepBounds entries.length cap state tree,
      let depth := stepDepth entries.length cap state tree bounds
      let nextState := driverStep entries.length cap tree state bounds
      let nextArrays := RustDriftParallelOps.push cap arrays (collapseTrees cap depth state.stack state.prev) depth
      let nextRest := remaining.drop (tree.descriptor cap).length
      ∃ result : Buffer T,
        step window (RustInsertionSort.keyLess key) smallElement ⟨stateView cap arrays state, buffer⟩ =
          some ⟨stateView cap nextArrays nextState, result⟩ ∧
        window.input.slice result.input =
          RustOwnedPartition.liveSlots (currentSlice key cap nextState.stack nextState.prev nextRest) ∧
        PhysicalFrame window buffer result ∧ VacantScratch window result ∧
        Marked cap nextState.stack nextState.prev ∧
        ParallelInitialized cap nextArrays.1 nextArrays.2 nextState.stack := by
  dsimp only
  intro bounds
  let cap := window.scratch.width
  let less := RustInsertionSort.keyLess key
  let smallSort := RustStableSmallSort.generalModel less smallElement
  let tree := createRunTree key smallElement entries.length true remaining
  let depth := stepDepth entries.length cap state tree bounds
  let semantic := RustDriftCreateRun.create less smallSort (minGoodRunLen entries.length)
    generalThreshold true remaining
  let nextRest := remaining.drop (tree.descriptor cap).length
  let nextState := driverStep entries.length cap tree state bounds
  let collapsed := collapseTrees cap depth state.stack state.prev
  let nextArrays := RustDriftParallelOps.push cap arrays collapsed depth
  obtain ⟨created, ranCreate, length, sorted, values, createFrames, scratchFree⟩ :=
    create_suffix_realizes window key smallElement entries remaining state buffer
      width head fits vacant workspace scratchMinimum live
  have semanticLength : created.length = semantic.length := by
    simpa only [semantic, less, smallSort, width] using length
  have actual : Run.mk created.length created.sorted = tree.descriptor cap := by
    rw [RustDriftDriver.createRunTree_descriptor key smallElement entries.length cap true remaining,
      semanticLength, sorted]
    have flag : semantic.sorted = true := eager_flag less smallSort _ _ _
    change Run.mk semantic.length true = Run.mk semantic.length semantic.sorted
    rw [flag]
  have within : state.scan ≤ window.input.width := by
    have total := head.scan_add_remaining
    omega
  have sourceCount : created.length = (tree.descriptor cap).length := congrArg Run.length actual
  have positive : 0 < created.length := by
    rw [sourceCount]
    exact RustDriftDriver.createRunTree_length_pos key smallElement entries.length cap true remaining nonempty
  have afterScan : state.scan + created.length ≤ window.input.width := by
    have total := head.scan_add_remaining
    have bounded := RustDriftCreateRun.create_length_le less smallSort
      (minGoodRunLen entries.length) generalThreshold true remaining
    change semantic.length ≤ remaining.length at bounded
    omega
  have prefixPayload : window.input.slice created.buffer.input =
      RustOwnedPartition.liveSlots (currentSlice key cap state.stack state.prev semantic.output) := by
    simpa only [semantic, less, smallSort, width, cap] using values
  obtain ⟨output, ranPush, pushed, mergeFrames, finalFree, remainingMarked⟩ :=
    push_realizes window key depth arrays state semantic.output created.buffer
      (createFrames.fits fits) scratchFree workspace within head.valid head.leaves marked initialized prefixPayload
  have wantedDepth : checkedDepth window.input.width state.scan (state.prev.descriptor cap)
      (Run.mk created.length created.sorted) = some depth := by
    rw [width, actual]
    exact RustDriftParallelDriver.checkedDepth_eq_stepDepth entries.length cap state tree bounds
  have runtime : step window less smallElement ⟨stateView cap arrays state, buffer⟩ =
      some ⟨stateView cap nextArrays nextState, output⟩ := by
    unfold step
    change (RustOwnedCreateRun.createWindow (suffixWindow window state.scan) less smallElement
      (minGoodRunLen window.input.width) generalThreshold true buffer).bind _ = _
    rw [ranCreate, Option.bind_some]
    have admitted : created.sorted = true ∧ 0 < created.length ∧
        (stateView cap arrays state).scan + created.length ≤ window.input.width :=
      ⟨sorted, positive, afterScan⟩
    rw [ite_eq_left admitted]
    change (checkedDepth window.input.width state.scan (state.prev.descriptor cap)
      (Run.mk created.length created.sorted)).bind _ = _
    rw [wantedDepth, Option.bind_some, ranPush]
    change some (State.mk ⟨nextArrays, collapsed.1.length + 1,
      Run.mk created.length created.sorted, state.scan + created.length⟩ output) = _
    rw [actual, sourceCount]
    rfl
  have nextSorted : (tree.descriptor cap).sorted = true := by
    rw [← actual, sorted]
  have allMarked : Marked cap nextState.stack nextState.prev := by
    change Marked cap (⟨collapsed.2, depth⟩ :: collapsed.1) tree
    refine ⟨?_, nextSorted⟩
    intro cell member
    rcases List.mem_cons.mp member with rfl | later
    · exact remainingMarked.2
    · exact remainingMarked.1 cell later
  have agrees : semantic.output = treeOutput key cap tree ++ nextRest := by
    have sourceLen : (tree.descriptor cap).length = semantic.length := sourceCount.symm.trans semanticLength
    have unchanged := RustDriftCreateRun.create_suffix less smallSort (minGoodRunLen entries.length)
      generalThreshold true remaining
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
  exact ⟨output, runtime, outputExact, createFrames.trans mergeFrames, finalFree, allMarked,
    RustDriftParallelDriver.step_initialized entries.length cap state tree arrays bounds head.valid initialized⟩

theorem loop_realizes (window : Pair) (key : T → K) (smallElement : Bool) (entries : List T)
    (scaleFit : entries.length < RustDriftDriver.scaleBase) (width : window.input.width = entries.length)
    (workspace : window.input.width - window.input.width / 2 ≤ window.scratch.width)
    (scratchMinimum : 48 ≤ window.scratch.width) :
    ∀ (fuel : Nat) (state : TreeState T) (remaining : List T) (arrays : Arrays) (buffer : Buffer T),
      remaining.length ≤ fuel →
      ∀ (head : LoopHead key entries window.scratch.width state remaining),
      window.Fits buffer → VacantScratch window buffer →
      Marked window.scratch.width state.stack state.prev →
      ParallelInitialized window.scratch.width arrays.1 arrays.2 state.stack →
      window.input.slice buffer.input =
        RustOwnedPartition.liveSlots (currentSlice key window.scratch.width state.stack state.prev remaining) →
      let cap := window.scratch.width
      let found := discover key smallElement true entries cap scaleFit state remaining head
      ∃ result : Buffer T, ∃ finalArrays : Arrays,
        loop window (RustInsertionSort.keyLess key) smallElement fuel ⟨stateView cap arrays state, buffer⟩ =
          some ⟨stateView cap finalArrays found.finish, result⟩ ∧
        window.input.slice result.input =
          RustOwnedPartition.liveSlots (currentSlice key cap found.finish.stack found.finish.prev []) ∧
        PhysicalFrame window buffer result ∧ VacantScratch window result ∧
        Marked cap found.finish.stack found.finish.prev ∧
        ParallelInitialized cap finalArrays.1 finalArrays.2 found.finish.stack := by
  let cap := window.scratch.width
  let less := RustInsertionSort.keyLess key
  intro fuel
  induction fuel with
  | zero =>
    intro state remaining arrays buffer enough head fits vacant marked initialized live
    have empty : remaining = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst remaining
    have done : state.scan = window.input.width := by
      have total := head.scan_add_remaining
      simp only [List.length_nil, Nat.add_zero] at total
      omega
    dsimp only
    rw [discover]
    refine ⟨buffer, arrays, ?_, live, PhysicalFrame.refl _ _, vacant, marked, initialized⟩
    rw [loop]
    change (if state.scan = window.input.width then _ else _) = _
    rw [ite_eq_left done]
  | succ fuel ih =>
    intro state remaining arrays buffer enough head fits vacant marked initialized live
    cases remaining with
    | nil =>
      have done : state.scan = window.input.width := by
        have total := head.scan_add_remaining
        simp only [List.length_nil, Nat.add_zero] at total
        omega
      dsimp only
      rw [discover]
      refine ⟨buffer, arrays, ?_, live, PhysicalFrame.refl _ _, vacant, marked, initialized⟩
      rw [loop]
      change (if state.scan = window.input.width then _ else _) = _
      rw [ite_eq_left done]
    | cons item tail =>
      let remaining := item :: tail
      let tree := createRunTree key smallElement entries.length true remaining
      have positive : 0 < remaining.length := Nat.succ_pos _
      have total : state.scan + remaining.length = entries.length := head.scan_add_remaining
      have unfinished : state.scan ≠ window.input.width := by omega
      let bounds : StepBounds entries.length cap state tree :=
        RustDriftDriver.createRunTree_stepBounds key smallElement entries.length cap true
          remaining state scaleFit positive total.le
      let stepped := driverStep entries.length cap tree state bounds
      let rest := remaining.drop (tree.descriptor cap).length
      let depth := stepDepth entries.length cap state tree bounds
      let pushed := RustDriftParallelOps.push cap arrays (collapseTrees cap depth state.stack state.prev) depth
      have nextHead : LoopHead key entries cap stepped rest :=
        RustDriftParallelDriver.next_head key smallElement true entries cap state remaining head bounds
      have more : 0 < (tree.descriptor cap).length :=
        RustDriftDriver.createRunTree_length_pos key smallElement entries.length cap true remaining positive
      have restFuel : rest.length ≤ fuel := by
        change (remaining.drop (tree.descriptor cap).length).length ≤ fuel
        rw [List.length_drop]
        change remaining.length ≤ fuel + 1 at enough
        omega
      obtain ⟨updated, ran, values, frame, scratchFree, nextMarked, nextInitialized⟩ :=
        step_realizes window key smallElement entries remaining state arrays buffer width
          positive head fits vacant workspace scratchMinimum marked initialized live bounds
      obtain ⟨result, finalArrays, continued, resultExact, resultFrame, resultScratch, resultMarked, resultInitialized⟩ :=
        ih stepped rest pushed updated restFuel nextHead (frame.fits fits) scratchFree nextMarked nextInitialized values
      dsimp only
      rw [RustDriftParallelDriver.discover_cons_eq key smallElement true entries cap scaleFit state item tail head
        bounds nextHead]
      refine ⟨result, finalArrays, ?_, resultExact, frame.trans resultFrame,
        resultScratch, resultMarked, resultInitialized⟩
      rw [loop]
      change (if state.scan = window.input.width then _ else _) = _
      rw [ite_eq_right unfinished, ran, Option.bind_some]
      exact continued

theorem finish_realizes (window : Pair) (key : T → K) (entries : List T) (start : TreeState T)
    (found : Discovery key entries window.scratch.width start)
    (arrays : Arrays) (buffer : Buffer T) (width : window.input.width = entries.length)
    (positive : 0 < entries.length)
    (workspace : window.input.width - window.input.width / 2 ≤ window.scratch.width)
    (fits : window.Fits buffer) (vacant : VacantScratch window buffer)
    (marked : Marked window.scratch.width found.finish.stack found.finish.prev)
    (initialized : ParallelInitialized window.scratch.width arrays.1 arrays.2 found.finish.stack)
    (live : window.input.slice buffer.input = RustOwnedPartition.liveSlots
      (currentSlice key window.scratch.width found.finish.stack found.finish.prev [])) :
    let cap := window.scratch.width
    let root := finalTree cap found.finish
    ∃ result, finish window (RustInsertionSort.keyLess key) ⟨stateView cap arrays found.finish, buffer⟩ = some result ∧
      result.numeric.prev = ⟨entries.length, true⟩ ∧ result.numeric.active = 2 ∧
      (root.descriptor cap).sorted = true ∧
      ParallelInitialized cap result.numeric.arrays.1 result.numeric.arrays.2
        (RustDriftRoot.finalStack cap found.finish) ∧
      window.input.slice result.buffer.input = RustOwnedPartition.liveSlots (treeOutput key cap root) ∧
      PhysicalFrame window buffer result.buffer ∧ VacantScratch window result.buffer := by
  dsimp only
  let cap := window.scratch.width
  let less := RustInsertionSort.keyLess key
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
    push_realizes window key depth arrays state [] buffer fits vacant workspace fitsScan found.closed.valid
      found.closed.leaves marked initialized live
  have rootEq : root.descriptor cap = ⟨entries.length, true⟩ := by
    obtain ⟨rest, bottomDepth, atBottom⟩ := sentinel
    have source : root.source = entries :=
      (RustDriftRoot.finalTree_source cap state rest bottomDepth atBottom).trans found.complete_source
    have length := (treeDescriptor_length cap root).trans (congrArg List.length source)
    have sorted : (root.descriptor cap).sorted = true := collapsedAgreement.2
    cases equation : root.descriptor cap with
    | mk n sortedFlag =>
      rw [equation] at length sorted
      change n = entries.length at length
      change sortedFlag = true at sorted
      rw [length, sorted]
  let finalArrays := RustDriftParallelOps.write arrays 1 (root.descriptor cap) depth
  have updated : RustDriftParallelOps.push cap arrays collapsed depth = finalArrays := by
    unfold RustDriftParallelOps.push
    rw [count]
    rfl
  have rootRead : RustDriftParallelOps.read finalArrays 1 = some (root.descriptor cap, depth) :=
    RustDriftParallelOps.read_write arrays 1 _ _ (by rw [initialized.runCapacity]; decide)
      (by rw [initialized.depthCapacity]; decide)
  have exit : finish window less ⟨stateView cap arrays state, buffer⟩ =
      some (State.mk ⟨finalArrays, 2, root.descriptor cap, state.scan⟩ after) := by
    unfold finish
    rw [ran, Option.bind_some, count, updated]
    change (match RustDriftParallelOps.read finalArrays 1 with
      | some (root, _) =>
        if root.sorted ∧ root.length = window.input.width then
          some (State.mk ⟨finalArrays, 2, root, state.scan⟩ after)
        else none
      | none => none) = _
    rw [rootRead, rootEq, width]
    simp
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
  exact ⟨_, exit, rootEq, rfl, by rw [rootEq], retained, values, frames, scratchFree⟩

theorem short_returns (window : Pair) (less : T → T → Bool) (smallElement : Bool) (buffer : Buffer T)
    (fits : window.input.Fits buffer.input) (short : window.input.width < 2) :
    ∃ final, runWindow window less smallElement buffer = some final ∧ final.buffer = buffer := by
  have bounds : window.input.base + window.input.width ≤ buffer.input.length := fits
  unfold runWindow
  rw [ite_eq_left bounds, ite_eq_left short]
  exact ⟨_, rfl, rfl⟩

theorem runWindow_contract (window : Pair) (key : T → K) (smallElement : Bool) (entries : List T)
    (buffer : Buffer T) (fits : window.Fits buffer)
    (live : projectSlots (window.input.slice buffer.input) = entries.map some)
    (lengthFits : entries.length < RustDriftDriver.scaleBase) (nontrivial : 1 < entries.length)
    (space : entries.length - entries.length / 2 ≤ window.scratch.width)
    (scratchMinimum : 48 ≤ window.scratch.width) (vacant : VacantScratch window buffer) :
    let model := RustQuickSortEagerScheduler.exactEagerFallbackModel key smallElement
      window.scratch.width entries lengthFits
    ∃ result, runWindow window (RustInsertionSort.keyLess key) smallElement buffer = some result ∧
      result.numeric.prev = ⟨entries.length, true⟩ ∧ result.numeric.active = 2 ∧
      window.input.slice result.buffer.input = RustOwnedPartition.liveSlots model ∧
      RustStableSmallSort.StableContract key entries model ∧
      PhysicalFrame window buffer result.buffer ∧ VacantScratch window result.buffer := by
  dsimp only
  let cap := window.scratch.width
  let less := RustInsertionSort.keyLess key
  let start : TreeState T := RustDriftDriver.initialTreeState
  let head := initial_head key entries cap
  let found := discover key smallElement true entries cap lengthFits start entries head
  have count : window.input.width = entries.length := by
    simpa [window.input.slice_length _ fits.1] using congrArg List.length live
  have readySpace : window.input.width - window.input.width / 2 ≤ cap := by rw [count]; exact space
  have materialized : window.input.slice buffer.input =
      RustOwnedPartition.liveSlots (currentSlice key cap start.stack start.prev entries) := by
    simpa [start, RustDriftDriver.initialTreeState, currentSlice, stackOutput, treeOutput,
      RustDriftDriver.dummyTree, RustDriftDriver.dummySegment, MergeTree.eval] using
      RustOwnedMergeUp.live_of_project _ _ live
  have marked : Marked cap start.stack start.prev := by
    simp [Marked, start, RustDriftDriver.initialTreeState, RustDriftDriver.dummyTree,
      RustDriftDriver.dummySegment, MergeTree.descriptor, RustDriftOuter.Segment.descriptor]
  have initialized : ParallelInitialized cap RustDriftParallelOps.empty.1 RustDriftParallelOps.empty.2 start.stack := by
    refine ⟨rfl, rfl, ?_⟩
    intro i cell invalid
    simp [start, RustDriftDriver.initialTreeState] at invalid
  obtain ⟨after, arrays, ran, contents, frame, scratchFree, lastMarked, lastInitialized⟩ :=
    loop_realizes window key smallElement entries lengthFits count readySpace scratchMinimum window.input.width
      start entries RustDriftParallelOps.empty buffer (by omega) head fits vacant marked initialized materialized
  obtain ⟨result, ended, descriptor, active, rootMarked, _, finalValues, finalFrame, finalScratch⟩ :=
    finish_realizes window key entries start found arrays after count (by omega) readySpace
      (frame.fits fits) scratchFree lastMarked lastInitialized contents
  have executed : runWindow window less smallElement buffer = some result := by
    have inputBounds : window.input.base + window.input.width ≤ buffer.input.length := fits.1
    have large : ¬ window.input.width < 2 := by omega
    unfold runWindow
    rw [ite_eq_left inputBounds, ite_eq_right large]
    change (loop window less smallElement window.input.width
      ⟨stateView cap RustDriftParallelOps.empty start, buffer⟩).bind _ = _
    rw [ran, Option.bind_some]
    exact ended
  have exact : window.input.slice result.buffer.input = RustOwnedPartition.liveSlots
      (RustQuickSortEagerScheduler.exactEagerFallbackModel key smallElement cap entries lengthFits) := by
    have sorted : ((finalTree cap found.finish).eval key cap).sorted = true := by
      have source := RustQuickSortEagerScheduler.exactEagerFinalTree_source key smallElement cap entries
        lengthFits (by omega)
      have leaves := (RustDriftRoot.collapseTrees_leaves key cap RustDriftScheduler.rootDepth
        found.finish.stack found.finish.prev found.closed.leaves).2
      have world : (finalTree cap found.finish).Workspace key cap :=
        workspace_of_length key cap _ leaves (by
          rw [show (finalTree cap found.finish).source = entries from source]
          omega)
      have agreement := (finalTree cap found.finish).eval_descriptor key cap leaves world
      exact (congrArg Run.sorted agreement).trans rootMarked
    rw [finalValues]
    congr 1
    unfold RustQuickSortEagerScheduler.exactEagerFallbackModel RustDriftOuter.driftTreeModel
    change treeOutput key cap (finalTree cap found.finish) =
      (RustDriftOuter.finalizeSegment key ((finalTree cap found.finish).eval key cap)).output
    unfold treeOutput RustDriftOuter.finalizeSegment
    rw [ite_eq_left sorted]
  exact ⟨result, executed, descriptor, active, exact,
    RustQuickSortEagerScheduler.exactEagerFallbackModel_contract key smallElement cap entries lengthFits
      nontrivial space, frame.trans finalFrame, finalScratch⟩

/-- Each accepted physical merge uses two sorted operands. Its logical
request list therefore has just the shorter-half merge and no quicksort call. -/
theorem accepted_merge_requests (window : Pair) (less : T → T → Bool)
    (scan : Nat) (left right merged : Run) (before after : Buffer T)
    (ran : mergeSorted window less scan left right before = some (merged, after)) :
    RustLogicalMerge.requests (left.length + right.length) left.length left.sorted right.sorted =
      [.merge left.length] := by
  have sorted := mergeSorted_descriptor window less scan left right merged before after ran
  simp [RustLogicalMerge.requests, sorted.1, sorted.2.1]

theorem runWindow_generalFallback_contract (window : Pair) (key : T → K) (smallElement : Bool)
    (minimum : Nat) (entries : List T) (buffer : Buffer T) (fits : window.Fits buffer)
    (live : projectSlots (window.input.slice buffer.input) = entries.map some)
    (lengthFits : entries.length < RustDriftDriver.scaleBase) (nontrivial : 1 < entries.length)
    (space : entries.length - entries.length / 2 ≤ window.scratch.width)
    (scratchMinimum : 48 ≤ window.scratch.width) (vacant : VacantScratch window buffer) :
    let model := RustQuickSortFallback.generalFallbackModel key smallElement minimum entries
    ∃ result, runWindow window (RustInsertionSort.keyLess key) smallElement buffer = some result ∧
      result.numeric.prev = ⟨entries.length, true⟩ ∧ result.numeric.active = 2 ∧
      window.input.slice result.buffer.input = RustOwnedPartition.liveSlots model ∧
      RustStableSmallSort.StableContract key entries model ∧
      PhysicalFrame window buffer result.buffer ∧ VacantScratch window result.buffer := by
  have exact := runWindow_contract window key smallElement entries buffer fits live lengthFits
    nontrivial space scratchMinimum vacant
  rw [RustQuickSortEagerScheduler.exactEagerFallbackModel_eq_generalFallbackModel key smallElement
    minimum window.scratch.width entries lengthFits nontrivial space] at exact
  exact exact

namespace Controls

def observe (entries : List Nat) (capacity : Nat) :
    Option (List (Option Nat) × Nat × Nat × Bool) :=
  let window : Pair := ⟨⟨1, entries.length⟩, ⟨0, capacity⟩⟩
  let buffer := Buffer.ofList (91 :: entries ++ [92]) capacity
  (runWindow window (fun a b => decide (a < b)) true buffer).map fun result =>
    (projectSlots result.buffer.input, result.numeric.active, result.numeric.prev.length,
      result.numeric.prev.sorted)

set_option maxRecDepth 10000
set_option maxHeartbeats 18000000

theorem singleton_returns_without_stack :
    observe [7] 0 = some ([some 91, some 7, some 92], 0, 1, true) := by
  rfl

theorem descending_single_run :
    observe [7,6,5,4,3,2,1,0] 48 =
      some ((91 :: List.range 8 ++ [92]).map some, 2, 8, true) := by
  decide +kernel

/-- A 97-element permutation forces multiple eager creations and a short
final run. The reserved scratch has exactly the admitted half-width. -/
theorem repeated_collapse_and_short_tail :
    observe ((List.range 97).map (fun i => (17 * i) % 97)) 49 =
      some ((91 :: List.range 97 ++ [92]).map some, 2, 97, true) := by
  decide +kernel

end Controls

end RegexRel.RustOwnedEagerFallback
