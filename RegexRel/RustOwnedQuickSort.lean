module

public import RegexRel.RustOwnedEagerFallback
public import RegexRel.RustOwnedQuickSortStep
public import RegexRel.RustQuickSortRecursiveGeneral

@[expose] public section

namespace RegexRel.RustOwnedQuickSort

open RustOwnedStorage RustOwnedWindow RustOwnedPartition
open RustOwnedEagerFallback (PhysicalFrame VacantScratch replace_subwindow subwindow_slice)
open RustInsertionSort (keyLess)
open RustQuickSortAncestorInvariant (AncestorLowerBound ancestorLowerBound_none)
open RustQuickSortRecursiveEval (PivotRefPolicy partitionStepOutput partitionStepOutput_perm)
open RustQuickSortRecursiveGeneral (generalEvalAux)
open RustQuickSortControl (represented)
open RustStableSmallSort (generalThreshold StableContract)

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

/-- Partition uses only the active-length prefix of shared scratch. Recursive
children reuse the full reserved scratch after the partition releases it. -/
def partitionRegion (window : Pair) : Pair :=
  ⟨window.input, ⟨window.scratch.base, window.input.width⟩⟩

def leftRegion (window : Pair) (mid : Nat) : Pair :=
  ⟨⟨window.input.base, mid⟩, window.scratch⟩

def rightRegion (window : Pair) (mid : Nat) : Pair :=
  ⟨⟨window.input.base + mid, window.input.width - mid⟩, window.scratch⟩

def descend (policy : PivotRefPolicy T) (recurse : Option T → Pair → Buffer T → Option (Buffer T))
    (window : Pair) (ancestor : Option T) (pivot : T) (result : RustOwnedQuickSortStep.Result T) :
    Option (Buffer T) :=
  match result.branch with
  | .equal mid => recurse none (rightRegion window mid) result.buffer
  | .split mid => do
    let right ← recurse (policy.rightAncestor pivot) (rightRegion window mid) result.buffer
    recurse ancestor (leftRegion window mid) right

def runAux (key : T → K) (smallElement : Bool) (policy : PivotRefPolicy T) :
    Nat → Option T → Pair → Buffer T → Option (Buffer T)
  | fuel, ancestor, window, buffer =>
    if window.input.width ≤ generalThreshold then
      RustOwnedSmallSort.runWindow window (keyLess key) smallElement buffer
    else match fuel with
      | 0 => (RustOwnedEagerFallback.runWindow window (keyLess key) smallElement buffer).map
          RustOwnedEagerFallback.State.buffer
      | rest + 1 =>
        if window.input.width ≤ window.scratch.width then do
          let (selection, pivot) ← RustOwnedPivotSelection.chooseWindow key window.input buffer
          let step ← RustOwnedQuickSortStep.runBranch (partitionRegion window)
            (keyLess key) ancestor selection.index buffer
          descend policy (runAux key smallElement policy rest) window ancestor pivot step
        else none

def runWindow (key : T → K) (smallElement : Bool) (policy : PivotRefPolicy T)
    (window : Pair) (buffer : Buffer T) : Option (Buffer T) :=
  runAux key smallElement policy (RustQuickSortFallback.sourceLimit window.input.width) none window buffer

theorem width_exact (window : Pair) (entries : List T) (buffer : Buffer T)
    (fits : window.Fits buffer) (live : window.input.slice buffer.input = liveSlots entries) :
    window.input.width = entries.length := by
  simpa only [window.input.slice_length _ fits.1, liveSlots_length] using congrArg List.length live

theorem live_projects (entries : List T) :
    projectSlots (liveSlots entries) = entries.map some := by
  simp [liveSlots, projectSlots, List.map_map, Function.comp_def, Cell.owned]

private theorem live_append (left right : List T) :
    liveSlots (left ++ right) = liveSlots left ++ liveSlots right := by
  simp [liveSlots]

private theorem windowSplit (region : Window) (cells : List (Cell T))
    (_fits : region.Fits cells) :
    cells = cells.take region.base ++ region.slice cells ++ cells.drop (region.base + region.width) := by
  unfold Window.slice
  rw [List.append_assoc, ← List.drop_drop]
  simp only [List.take_append_drop]

private theorem sliceAppends (left active right : List (Cell T)) :
    (Window.mk left.length active.length).slice (left ++ active ++ right) = active := by
  simp only [Window.slice, List.append_assoc, List.drop_append_length, List.take_append_length]

private theorem pick_split (entries : List T) (index : Nat) (pivot : T)
    (selected : entries[index]? = some pivot) :
    ∃ front back, entries = represented front pivot back ∧ front.length = index := by
  have valid := List.getElem?_eq_some_iff.mp selected
  refine ⟨entries.take index, entries.drop (index + 1), ?_, ?_⟩
  · unfold represented
    rw [← valid.2, ← List.drop_eq_getElem_cons valid.1]
    exact (List.take_append_drop index entries).symm
  · simp [List.length_take, Nat.min_eq_left valid.1.le]

private theorem containedFrames {outer inner : Window} (base : outer.base ≤ inner.base)
    (finish : inner.base + inner.width ≤ outer.base + outer.width)
    {before after : List (Cell T)} (frame : inner.Exterior before after) :
    outer.Exterior before after := by
  intro index outside
  apply frame
  rcases outside with early | late
  · exact .inl (early.trans_le base)
  · exact .inr (finish.trans late)

theorem widenFrame {outer inner : Pair}
    (inputBase : outer.input.base ≤ inner.input.base)
    (inputEnd : inner.input.base + inner.input.width ≤ outer.input.base + outer.input.width)
    (scratchBase : outer.scratch.base ≤ inner.scratch.base)
    (scratchEnd : inner.scratch.base + inner.scratch.width ≤ outer.scratch.base + outer.scratch.width)
    {before after : Buffer T} (frame : PhysicalFrame inner before after) :
    PhysicalFrame outer before after :=
  ⟨frame.1, frame.2.1,
    containedFrames inputBase inputEnd frame.2.2.1,
    containedFrames scratchBase scratchEnd frame.2.2.2⟩

private theorem scratchPrefix (window : Window) (cells : List (Cell T))
    (width : Nat) (space : width ≤ window.width)
    (vacant : projectSlots (window.slice cells) = List.replicate window.width none) :
    projectSlots ((Window.mk window.base width).slice cells) = List.replicate width none := by
  have prefixSlice : (Window.mk window.base width).slice cells = (window.slice cells).take width := by
    simp only [Window.slice, List.take_take, Nat.min_eq_left space]
  rw [prefixSlice]
  change List.map Cell.owned ((window.slice cells).take width) = _
  rw [List.map_take]
  change (projectSlots (window.slice cells)).take width = _
  rw [vacant, List.take_replicate, Nat.min_eq_left space]

private theorem vacantHoles (cells : List (Cell T)) (seen : projectSlots cells = List.replicate cells.length none) :
    cells = (cells.map Cell.payload).map Cell.vacant := by
  induction cells with
  | nil => rfl
  | cons head tail ih =>
    change Cell.owned head :: projectSlots tail = none :: List.replicate tail.length none at seen
    obtain ⟨empty, rest⟩ := List.cons.inj seen
    cases head with
    | live item => cases empty
    | vacant stale => simp only [List.map_cons, Cell.payload, List.cons.injEq, true_and]; exact ih rest

/-- Lift one checked branch from its clipped partition region to the entire
caller window, retaining the exact stable payload and released shared scratch. -/
theorem partition_call (window : Pair) (key : T → K) (ancestor : Option T)
    (front back : List T) (pivot : T) (buffer : Buffer T)
    (fits : window.Fits buffer) (space : window.input.width ≤ window.scratch.width)
    (vacant : VacantScratch window buffer)
    (live : window.input.slice buffer.input = liveSlots (represented front pivot back)) :
    let model := RustOwnedQuickSortStep.semanticPartition (keyLess key) ancestor pivot front back
    ∃ result, RustOwnedQuickSortStep.runBranch (partitionRegion window) (keyLess key)
      ancestor front.length buffer = some result ∧
      result.branch = RustQuickSortControl.chooseBranch (keyLess key) ancestor pivot front back ∧
      window.input.slice result.buffer.input = liveSlots model.output ∧
      PhysicalFrame window buffer result.buffer ∧ VacantScratch window result.buffer := by
  dsimp only
  let entries := represented front pivot back
  let part := partitionRegion window
  let scratch := part.scratch.slice buffer.scratch
  let holes := scratch.map Cell.payload
  have width := width_exact window entries buffer fits live
  have partFits : part.Fits buffer := by
    refine ⟨fits.1, ?_⟩
    have full := fits.2
    change window.scratch.base + window.scratch.width ≤ buffer.scratch.length at full
    change window.scratch.base + window.input.width ≤ buffer.scratch.length
    omega
  have scratchWidth : scratch.length = window.input.width :=
    part.scratch.slice_length buffer.scratch partFits.2
  have holesWidth : holes.length = entries.length := by
    rw [show holes.length = scratch.length from List.length_map .., scratchWidth, width]
  have scratchEmpty : projectSlots scratch = List.replicate scratch.length none := by
    rw [scratchWidth]
    exact scratchPrefix window.scratch buffer.scratch window.input.width space vacant
  have scratchLayout : scratch = holes.map Cell.vacant := vacantHoles scratch scratchEmpty
  let before := buffer.input.take part.input.base
  let after := buffer.input.drop (part.input.base + part.input.width)
  let scratchBefore := buffer.scratch.take part.scratch.base
  let scratchAfter := buffer.scratch.drop (part.scratch.base + part.scratch.width)
  have inputPrefix : before.length = part.input.base := by
    have bound : part.input.base + part.input.width ≤ buffer.input.length := partFits.1
    simp [before, List.length_take, Nat.min_eq_left (show part.input.base ≤ buffer.input.length by omega)]
  have scratchPrefixLength : scratchBefore.length = part.scratch.base := by
    have bound : part.scratch.base + part.scratch.width ≤ buffer.scratch.length := partFits.2
    simp [scratchBefore, List.length_take, Nat.min_eq_left (show part.scratch.base ≤ buffer.scratch.length by omega)]
  obtain ⟨result, called, branch, _, _, _, frame, contents, discharged⟩ :=
    RustOwnedQuickSortStep.run_branch_contract (keyLess key) ancestor pivot front back holes
      before after scratchBefore scratchAfter holesWidth
  have partExact : (⟨⟨before.length, entries.length⟩,
      ⟨scratchBefore.length, entries.length⟩⟩ : Pair) = part := by
    rw [inputPrefix, scratchPrefixLength, ← width]
    rfl
  have bufferExact : (⟨before ++ liveSlots entries ++ after,
      scratchBefore ++ holes.map Cell.vacant ++ scratchAfter⟩ : Buffer T) = buffer := by
    congr 1
    · have layout := windowSplit part.input buffer.input partFits.1
      have actual : part.input.slice buffer.input = liveSlots entries := live
      rw [actual] at layout
      exact layout.symm
    · have layout := windowSplit part.scratch buffer.scratch partFits.2
      change buffer.scratch = scratchBefore ++ scratch ++ scratchAfter at layout
      rw [scratchLayout] at layout
      exact layout.symm
  rw [partExact, bufferExact] at called frame
  have frameOuter : PhysicalFrame window buffer result.buffer :=
    widenFrame (by rfl) (by rfl) (by rfl) (by change window.scratch.base + window.input.width ≤ _; omega)
      ⟨frame.inputLength, frame.scratchLength, frame.exterior⟩
  let model := RustOwnedQuickSortStep.semanticPartition (keyLess key) ancestor pivot front back
  have modeled : model.output.length = entries.length ∧
      (model.left ++ model.rightScratchRev).length = entries.length := by
    unfold model RustOwnedQuickSortStep.semanticPartition
    have lengths (less : T → T → Bool) (direction : Bool) :
        let partition := RustStablePartition.partition less pivot direction front back
        partition.output.length = entries.length ∧
          (partition.left ++ partition.rightScratchRev).length = entries.length := by
      dsimp only
      have size := (RustQuickSortRecursiveEval.partition_output_perm_represented
        less pivot direction front back).length_eq
      refine ⟨size, ?_⟩
      simpa only [RustStablePartition.partition_right_scratch, List.length_reverse,
        List.length_append, RustStablePartition.partition_output] using size
    split
    · exact lengths _ true
    · exact lengths _ false
  have modeSlice : window.input.slice result.buffer.input = liveSlots model.output := by
    rw [contents]
    have sliced := sliceAppends before (liveSlots model.output) after
    rw [inputPrefix, liveSlots_length, modeled.1, ← width] at sliced
    exact sliced
  have returnedPrefix : projectSlots (part.scratch.slice result.buffer.scratch) =
      List.replicate window.input.width none := by
    let released := releasedSlots (model.left ++ model.rightScratchRev)
    have length : released.length = window.input.width := by
      rw [show released.length = _ from releasedSlots_length _, modeled.2, ← width]
    rw [discharged]
    have sliced := sliceAppends scratchBefore released scratchAfter
    rw [scratchPrefixLength, length] at sliced
    change projectSlots ((Window.mk part.scratch.base window.input.width).slice
      (scratchBefore ++ released ++ scratchAfter)) = _
    rw [sliced]
    change projectSlots (releasedSlots (model.left ++ model.rightScratchRev)) = _
    rw [project_releasedSlots, modeled.2, ← width]
  refine ⟨result, called, branch, modeSlice, frameOuter, ?_⟩
  exact RustOwnedEagerFallback.scratch_restored window.scratch window.input.width
    buffer.scratch result.buffer.scratch fits.2 frame.scratchLength frame.exterior.2 vacant returnedPrefix

theorem leftFits (window : Pair) (mid : Nat) (buffer : Buffer T)
    (fits : window.Fits buffer) (room : mid ≤ window.input.width) :
    (leftRegion window mid).Fits buffer := by
  have outer : window.input.base + window.input.width ≤ buffer.input.length := fits.1
  refine ⟨?_, fits.2⟩
  change window.input.base + mid ≤ buffer.input.length
  omega

theorem rightFits (window : Pair) (mid : Nat) (buffer : Buffer T)
    (fits : window.Fits buffer) (room : mid ≤ window.input.width) :
    (rightRegion window mid).Fits buffer := by
  have outer : window.input.base + window.input.width ≤ buffer.input.length := fits.1
  refine ⟨?_, fits.2⟩
  change window.input.base + mid + (window.input.width - mid) ≤ buffer.input.length
  omega

theorem leftLive (window : Pair) (left right : List T) (buffer : Buffer T)
    (count : left.length + right.length = window.input.width)
    (live : window.input.slice buffer.input = liveSlots (left ++ right)) :
    (leftRegion window left.length).input.slice buffer.input = liveSlots left := by
  have enough : 0 + left.length ≤ window.input.width := by omega
  have extracted := subwindow_slice window.input buffer.input 0 left.length enough
  simpa [leftRegion, live, live_append, liveSlots_length] using extracted

theorem rightLive (window : Pair) (left right : List T) (buffer : Buffer T)
    (count : left.length + right.length = window.input.width)
    (live : window.input.slice buffer.input = liveSlots (left ++ right)) :
    (rightRegion window left.length).input.slice buffer.input = liveSlots right := by
  have suffix : window.input.width - left.length = right.length := by omega
  change (Window.mk (window.input.base + left.length) (window.input.width - left.length)).slice
    buffer.input = _
  rw [suffix, subwindow_slice _ _ _ _ count.le, live, live_append]
  rw [← liveSlots_length left, List.drop_append_length, ← liveSlots_length right, List.take_length]

theorem afterRight (window : Pair) (left right sorted : List T) (initial final : Buffer T)
    (fits : window.Fits initial) (count : left.length + right.length = window.input.width)
    (live : window.input.slice initial.input = liveSlots (left ++ right))
    (frame : PhysicalFrame (rightRegion window left.length) initial final)
    (payload : (rightRegion window left.length).input.slice final.input = liveSlots sorted) :
    window.input.slice final.input = liveSlots (left ++ sorted) ∧
      PhysicalFrame window initial final := by
  have width : window.input.width - left.length = right.length := by omega
  have region : (rightRegion window left.length).input =
      ⟨window.input.base + (liveSlots left).length, (liveSlots right).length⟩ := by
    simp [rightRegion, width, liveSlots_length]
  have laidOut : window.input.slice initial.input = liveSlots left ++ liveSlots right ++ [] := by
    simpa only [List.append_nil, ← live_append] using live
  refine ⟨?_, widenFrame (by simp [rightRegion]) (by simp [rightRegion, width]; omega)
    (by rfl) (by rfl) frame⟩
  have exterior := frame.2.2.1
  rw [region] at exterior payload
  simpa only [List.append_nil, ← live_append] using
    replace_subwindow window.input initial.input final.input
      (liveSlots left) (liveSlots right) [] (liveSlots sorted)
      fits.1 frame.1 laidOut exterior payload

theorem afterLeft (window : Pair) (left right sorted : List T) (initial final : Buffer T)
    (fits : window.Fits initial) (count : left.length + right.length = window.input.width)
    (live : window.input.slice initial.input = liveSlots (left ++ right))
    (frame : PhysicalFrame (leftRegion window left.length) initial final)
    (payload : (leftRegion window left.length).input.slice final.input = liveSlots sorted) :
    window.input.slice final.input = liveSlots (sorted ++ right) ∧
      PhysicalFrame window initial final := by
  have region : (leftRegion window left.length).input =
      ⟨window.input.base + ([] : List (Cell T)).length, (liveSlots left).length⟩ := by
    simp [leftRegion, liveSlots_length]
  have laidOut : window.input.slice initial.input = [] ++ liveSlots left ++ liveSlots right := by
    simpa only [List.nil_append, ← live_append] using live
  refine ⟨?_, widenFrame (by rfl) (by simp [leftRegion]; omega) (by rfl) (by rfl) frame⟩
  have exterior := frame.2.2.1
  rw [region] at exterior payload
  simpa only [List.nil_append, ← live_append] using
    replace_subwindow window.input initial.input final.input
      [] (liveSlots left) (liveSlots right) (liveSlots sorted)
      fits.1 frame.1 laidOut exterior payload

open RustQuickSortChildInvariant
open RustQuickSortRecursiveStable (partitionStepOutput_filter_key)
open RustQuickSortBranchOrder (partitionStepOutput_sorted)
open RustQuickSortRecursiveGeneral
  (generalEvalAux_perm generalEvalAux_contract generalEvalAux_sorted generalEvalAux_filter_key)
open RustQuickSortRecursiveCanonical (stableContract_output_unique)
open RustStablePartition (partition partition_numLeft_eq_left_length partition_output)

private theorem selected_continuation_contract (key : T → K) (smallElement : Bool)
    (policy : PivotRefPolicy T) (minimum capacity fuel : Nat)
    (ancestor : Option T) (front back : List T) (pivot : T)
    (space : (represented front pivot back).length ≤ capacity)
    (scratch : 48 ≤ capacity)
    (lower : AncestorLowerBound key ancestor (represented front pivot back)) :
    StableContract key (represented front pivot back)
      (partitionStepOutput key policy (generalEvalAux key smallElement policy minimum capacity fuel)
        ancestor pivot front back) := by
  let recurse := generalEvalAux key smallElement policy minimum capacity fuel
  have permutations : ∀ a items, (recurse a items).Perm items :=
    generalEvalAux_perm key smallElement policy minimum capacity fuel
  refine ⟨partitionStepOutput_perm key policy recurse permutations ancestor pivot front back, ?_, ?_⟩
  · apply partitionStepOutput_sorted key policy recurse ancestor pivot front back permutations _ lower
    intro childAncestor items childLower shorter
    exact generalEvalAux_sorted key smallElement policy minimum capacity fuel scratch childAncestor items
      childLower (by rw [RustQuickSortControl.represented_length] at space; omega)
  · intro wanted
    exact partitionStepOutput_filter_key key policy recurse
      (generalEvalAux_filter_key key smallElement policy minimum capacity fuel) ancestor pivot front back wanted

open RustQuickSortControl
  (ancestorRequestsEqual equalLess chooseBranch_ancestor chooseBranch_ordinary_zero chooseBranch_ordinary_split)

private theorem small_exact (key : T → K) (smallElement : Bool) (policy : PivotRefPolicy T)
    (minimum fuel : Nat) (ancestor : Option T) (entries : List T) (window : Pair) (buffer : Buffer T)
    (width : window.input.width = entries.length) (fits : window.Fits buffer)
    (live : window.input.slice buffer.input = liveSlots entries) (scratch : 48 ≤ window.scratch.width)
    (vacant : VacantScratch window buffer) (small : entries.length ≤ generalThreshold) :
    ∃ result, runAux key smallElement policy fuel ancestor window buffer = some result ∧
      window.input.slice result.input =
        liveSlots (generalEvalAux key smallElement policy minimum window.scratch.width fuel ancestor entries) ∧
      PhysicalFrame window buffer result ∧ VacantScratch window result := by
  have physicalSmall : window.input.width ≤ generalThreshold := width.trans_le small
  have space : window.input.width + 16 ≤ window.scratch.width := by
    have bound := RustStableSmallSort.quicksort_general_scratch_sufficient entries.length window.scratch.width
      small scratch
    omega
  obtain ⟨result, returned, contents, inputCount, scratchCount, exterior, released⟩ :=
    RustOwnedSmallSort.runWindow_eq_generalModel key window smallElement entries buffer fits
      (by rw [live, live_projects]) space vacant
  have exactSpec : generalEvalAux key smallElement policy minimum window.scratch.width fuel ancestor entries =
      RustStableSmallSort.generalModel (keyLess key) smallElement entries := by
    cases fuel <;> simp only [generalEvalAux, small, ↓reduceDIte, ↓reduceIte]
  exact ⟨result, by cases fuel <;> rw [runAux, ite_eq_left physicalSmall] <;> exact returned,
    by rw [exactSpec]; exact contents, ⟨inputCount, scratchCount, exterior⟩, released⟩

theorem runAux_contract (key : T → K) (smallElement : Bool) (policy : PivotRefPolicy T)
    (minimum : Nat) (fuel : Nat) :
    ∀ (ancestor : Option T) (entries : List T) (window : Pair) (buffer : Buffer T),
      window.Fits buffer → window.input.slice buffer.input = liveSlots entries →
      entries.length < RustDriftDriver.scaleBase → entries.length ≤ window.scratch.width →
      48 ≤ window.scratch.width → VacantScratch window buffer →
      AncestorLowerBound key ancestor entries →
      ∃ result, runAux key smallElement policy fuel ancestor window buffer = some result ∧
        window.input.slice result.input =
          liveSlots (generalEvalAux key smallElement policy minimum window.scratch.width fuel ancestor entries) ∧
        PhysicalFrame window buffer result ∧ VacantScratch window result := by
  induction fuel with
  | zero =>
    intro ancestor entries window buffer fits live scale room scratch vacant lower
    have width := width_exact window entries buffer fits live
    by_cases small : entries.length ≤ generalThreshold
    · exact small_exact key smallElement policy minimum 0 ancestor entries window buffer width fits live scratch vacant small
    · have large : ¬ window.input.width ≤ generalThreshold := by rwa [width]
      have gt : 1 < entries.length := by
        have threshold : 1 < generalThreshold := by decide
        omega
      have needed : entries.length - entries.length / 2 ≤ window.scratch.width := by omega
      obtain ⟨result, returned, descriptor, active, contents, stable, frame, released⟩ :=
        RustOwnedEagerFallback.runWindow_generalFallback_contract window key smallElement minimum entries
          buffer fits (by rw [live, live_projects]) scale gt needed scratch vacant
      refine ⟨result.buffer, ?_, ?_, frame, released⟩
      · rw [runAux, ite_eq_right large, returned]
        rfl
      · rw [generalEvalAux, ite_eq_right small]
        exact contents
  | succ fuel ih =>
    intro ancestor entries window buffer fits live scale room scratch vacant lower
    have width := width_exact window entries buffer fits live
    by_cases small : entries.length ≤ generalThreshold
    · exact small_exact key smallElement policy minimum (fuel + 1) ancestor entries window buffer
        width fits live scratch vacant small
    have large : ¬ window.input.width ≤ generalThreshold := by rwa [width]
    have enough : 8 ≤ entries.length := by
      have threshold : 8 ≤ generalThreshold := by decide
      omega
    have space : window.input.width ≤ window.scratch.width := width.trans_le room
    obtain ⟨selection, pivot, _, picked, chose, _⟩ :=
      RustOwnedPivotSelection.chooseWindow_eq key window.input buffer entries fits.1 live enough
    obtain ⟨front, back, representation, index⟩ := pick_split entries selection.index pivot picked
    have representedFits : (represented front pivot back).length ≤ window.scratch.width := by
      rwa [← representation]
    have representedLower : AncestorLowerBound key ancestor (represented front pivot back) :=
      representation ▸ lower
    obtain ⟨step, executed, choice, layout, frame, released⟩ :=
      partition_call window key ancestor front back pivot buffer fits space vacant (representation ▸ live)
    let recurse := generalEvalAux key smallElement policy minimum window.scratch.width fuel
    let pureOutput := partitionStepOutput key policy recurse ancestor pivot front back
    have regular : StableContract key entries pureOutput := by
      rw [representation]
      exact selected_continuation_contract key smallElement policy minimum window.scratch.width fuel
        ancestor front back pivot representedFits scratch representedLower
    have equivalent : pureOutput =
        generalEvalAux key smallElement policy minimum window.scratch.width (fuel + 1) ancestor entries :=
      stableContract_output_unique key entries _ _ regular
        (generalEvalAux_contract key smallElement policy minimum window.scratch.width (fuel + 1)
          ancestor entries scratch lower room)
    have canRun (w : Pair) (parent : Buffer T) (xs : List T) (a : Option T)
        (sameScratch : w.scratch.width = window.scratch.width)
        (admitted : w.Fits parent) (values : w.input.slice parent.input = liveSlots xs)
        (bounded : xs.length ≤ entries.length) (ready : VacantScratch w parent)
        (guard : AncestorLowerBound key a xs) :
        ∃ result, runAux key smallElement policy fuel a w parent = some result ∧
          w.input.slice result.input = liveSlots (recurse a xs) ∧
          PhysicalFrame w parent result ∧ VacantScratch w result := by
      obtain ⟨result, acted, resultValues, resultFrame, empty⟩ :=
        ih a xs w parent admitted values (bounded.trans_lt scale) (by rw [sameScratch]; omega)
          (by rwa [sameScratch]) ready guard
      rw [sameScratch] at resultValues
      exact ⟨result, acted, resultValues, resultFrame, empty⟩
    have done (result : Buffer T)
        (continued : descend policy (runAux key smallElement policy fuel) window ancestor pivot step = some result) :
        runAux key smallElement policy (fuel + 1) ancestor window buffer = some result := by
      rw [runAux, ite_eq_right large, ite_eq_left space]
      simp only [bind, chose, Option.bind_some, ← index, executed]
      exact continued
    have equalCase
        (chosen : step.branch = .equal ((partition (equalLess (keyLess key)) pivot true front back).numLeft))
        (expected : pureOutput =
          (partition (equalLess (keyLess key)) pivot true front back).left ++
            recurse none (partition (equalLess (keyLess key)) pivot true front back).right)
        (payload : window.input.slice step.buffer.input =
          liveSlots (partition (equalLess (keyLess key)) pivot true front back).output) :
        ∃ result, runAux key smallElement policy (fuel + 1) ancestor window buffer = some result ∧
          window.input.slice result.input = liveSlots pureOutput ∧
          PhysicalFrame window buffer result ∧ VacantScratch window result := by
      let part := partition (equalLess (keyLess key)) pivot true front back
      have leftCount : part.numLeft = part.left.length := partition_numLeft_eq_left_length _ _ _ _ _
      have cooked : window.input.slice step.buffer.input = liveSlots (part.left ++ part.right) :=
        payload
      have count : part.left.length + part.right.length = window.input.width := by
        rw [← List.length_append]
        exact (width_exact window _ step.buffer (frame.fits fits) cooked).symm
      obtain ⟨result, called, contents, movement, clean⟩ :=
        canRun (rightRegion window part.left.length) step.buffer part.right none rfl
          (rightFits _ _ _ (frame.fits fits) (by omega)) (rightLive _ _ _ _ count cooked)
          (by omega) released (ancestorLowerBound_none key _)
      obtain ⟨combined, childFrame⟩ :=
        afterRight window part.left part.right (recurse none part.right) step.buffer result
          (frame.fits fits) count cooked movement contents
      have continuedRun : descend policy (runAux key smallElement policy fuel) window ancestor pivot step =
          some result := by
        unfold descend
        change step.branch = .equal part.numLeft at chosen
        rw [chosen, leftCount]
        exact called
      exact ⟨result, done result continuedRun, expected.symm ▸ combined, frame.trans childFrame, clean⟩
    have stage : ∃ result, runAux key smallElement policy (fuel + 1) ancestor window buffer = some result ∧
        window.input.slice result.input = liveSlots pureOutput ∧
        PhysicalFrame window buffer result ∧ VacantScratch window result := by
      cases asks : ancestorRequestsEqual (keyLess key) ancestor pivot with
      | true =>
        have decided := chooseBranch_ancestor (keyLess key) ancestor pivot front back asks
        apply equalCase (choice.trans decided)
        · simp only [pureOutput, partitionStepOutput, asks, ↓reduceIte]
        · simpa only [RustOwnedQuickSortStep.semanticPartition, RustOwnedQuickSortStep.mode,
            decided, ↓reduceIte] using layout
      | false =>
        let part := partition (keyLess key) pivot false front back
        by_cases noLeft : part.numLeft = 0
        · have decided := chooseBranch_ordinary_zero (keyLess key) ancestor pivot front back asks noLeft
          apply equalCase (choice.trans decided)
          · simp only [pureOutput, partitionStepOutput, asks, Bool.false_eq_true, ↓reduceIte]
            exact ite_eq_left noLeft
          · simpa only [RustOwnedQuickSortStep.semanticPartition, RustOwnedQuickSortStep.mode,
              decided, ↓reduceIte] using layout
        · have decided := chooseBranch_ordinary_split (keyLess key) ancestor pivot front back asks noLeft
          have chosen := choice.trans decided
          have leftCount : part.numLeft = part.left.length := partition_numLeft_eq_left_length _ _ _ _ _
          have cooked : window.input.slice step.buffer.input = liveSlots (part.left ++ part.right) := by
            simpa only [RustOwnedQuickSortStep.semanticPartition, RustOwnedQuickSortStep.mode,
              decided, Bool.false_eq_true, ↓reduceIte, partition_output] using layout
          have count : part.left.length + part.right.length = window.input.width := by
            rw [← List.length_append]
            exact (width_exact window _ step.buffer (frame.fits fits) cooked).symm
          have rightBound := compatible_right_ancestor_lowerBound key pivot front back _
            (policy.compatible pivot)
          have leftBound : AncestorLowerBound key ancestor part.left := by
            have children := sourceChildren_lowerBounds key ancestor (policy.rightAncestor pivot)
              pivot front back (policy.compatible pivot) representedLower
            have actual := sourceChildren_ordinary_split key ancestor (policy.rightAncestor pivot)
              pivot front back asks noLeft
            rw [actual] at children
            exact children ⟨ancestor, part.left⟩ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
          let gotRight := recurse (policy.rightAncestor pivot) part.right
          obtain ⟨right, rightCall, rightSorted, rightMove, cleanRight⟩ :=
            canRun (rightRegion window part.left.length) step.buffer part.right (policy.rightAncestor pivot) rfl
              (rightFits _ _ _ (frame.fits fits) (by omega)) (rightLive _ _ _ _ count cooked)
              (by omega) released rightBound
          obtain ⟨midContents, rightFrame⟩ :=
            afterRight window part.left part.right gotRight step.buffer right (frame.fits fits)
              count cooked rightMove rightSorted
          have rightSize : gotRight.length = part.right.length :=
            (generalEvalAux_perm key smallElement policy minimum window.scratch.width fuel
              (policy.rightAncestor pivot) part.right).length_eq
          have midCount : part.left.length + gotRight.length = window.input.width :=
            rightSize.symm ▸ count
          have midFits := rightFrame.fits (frame.fits fits)
          obtain ⟨result, leftCall, leftSorted, leftMove, cleanLeft⟩ :=
            canRun (leftRegion window part.left.length) right part.left ancestor rfl
              (leftFits _ _ _ midFits (by omega)) (leftLive _ _ _ _ midCount midContents)
              (by omega) cleanRight leftBound
          obtain ⟨combined, leftFrame⟩ :=
            afterLeft window part.left gotRight (recurse ancestor part.left) right result
              midFits midCount midContents leftMove leftSorted
          have continuedRun : descend policy (runAux key smallElement policy fuel) window ancestor pivot step =
              some result := by
            unfold descend
            change step.branch = .split part.numLeft at chosen
            rw [chosen, leftCount]
            change (runAux key smallElement policy fuel (policy.rightAncestor pivot)
              (rightRegion window part.left.length) step.buffer).bind _ = _
            rw [rightCall, Option.bind_some]
            exact leftCall
          have exactPure : pureOutput = recurse ancestor part.left ++ gotRight := by
            simp only [pureOutput, partitionStepOutput, asks, Bool.false_eq_true, ↓reduceIte]
            exact ite_eq_right noLeft
          exact ⟨result, done result continuedRun, exactPure.symm ▸ combined,
            (frame.trans rightFrame).trans leftFrame, cleanLeft⟩
    obtain ⟨result, ran, exact, frames, clean⟩ := stage
    exact ⟨result, ran, equivalent ▸ exact, frames, clean⟩

theorem runWindow_contract (key : T → K) (smallElement : Bool) (policy : PivotRefPolicy T)
    (minimum : Nat) (entries : List T) (window : Pair) (buffer : Buffer T)
    (fits : window.Fits buffer) (live : window.input.slice buffer.input = liveSlots entries)
    (scale : entries.length < RustDriftDriver.scaleBase) (room : entries.length ≤ window.scratch.width)
    (scratch : 48 ≤ window.scratch.width) (vacant : VacantScratch window buffer) :
    let model := RustQuickSortRecursiveGeneral.generalEval key smallElement policy minimum window.scratch.width entries
    ∃ result, runWindow key smallElement policy window buffer = some result ∧
      window.input.slice result.input = liveSlots model ∧ StableContract key entries model ∧
      PhysicalFrame window buffer result ∧ VacantScratch window result := by
  let limit := RustQuickSortFallback.sourceLimit entries.length
  obtain ⟨result, ran, exact, frames, clean⟩ :=
    runAux_contract key smallElement policy minimum limit none entries window buffer fits live scale
      room scratch vacant (ancestorLowerBound_none key entries)
  have budget : RustQuickSortFallback.sourceLimit window.input.width = limit := by
    unfold limit
    rw [width_exact window entries buffer fits live]
  exact ⟨result, by unfold runWindow; rw [budget]; exact ran, exact,
    RustQuickSortRecursiveGeneral.generalEval_contract key smallElement policy minimum window.scratch.width
      entries scratch room, frames, clean⟩

namespace Controls

def observe (fuel capacity : Nat) (ancestor : Option Nat) (entries : List Nat) :
    Option (List (Option Nat)) :=
  let window : Pair := ⟨⟨1, entries.length⟩, ⟨0, capacity⟩⟩
  let buffer := Buffer.ofList (103 :: entries ++ [104]) capacity
  (runAux id true RustQuickSortRecursiveEval.copiedPivotRefPolicy fuel ancestor window buffer).map
    (fun result => projectSlots result.input)

set_option maxRecDepth 10000
set_option maxHeartbeats 18000000

theorem small_branch_precedes_exhaustion :
    observe 0 48 none [6, 1, 6, 0] = some ([103, 0, 1, 6, 6, 104].map some) := by
  decide +kernel

theorem exhausted_large_uses_eager_fallback :
    observe 0 48 none (List.range 37).reverse = some ((103 :: List.range 37 ++ [104]).map some) := by
  decide +kernel

theorem ordinary_recursive_payload :
    observe 3 49 none ((List.range 49).map (fun i => (i * 17) % 49)) =
      some ((103 :: List.range 49 ++ [104]).map some) := by
  decide +kernel

theorem equal_branch_releases_shared_scratch :
    observe 1 48 (some 4) (List.replicate 40 4) = some ((103 :: List.replicate 40 4 ++ [104]).map some) := by
  decide +kernel

theorem positive_budget_rejects_short_scratch :
    observe 1 32 none (List.range 37) = none := by
  decide +kernel

end Controls

end RegexRel.RustOwnedQuickSort
