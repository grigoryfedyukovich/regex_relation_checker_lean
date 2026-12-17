module

public import RegexRel.RustOwnedInsertionSort
public import RegexRel.RustOwnedMergeWindow
public import RegexRel.RustQuickSortRecursiveCanonical

@[expose] public section

namespace RegexRel.RustOwnedSmallSort

open RustOwnedStorage
open RustOwnedWindow (Window Pair)
open RustOwnedInsertionSort (Active runLocal)
open RustStableSmallSort

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

/-- The source selects the seed width. Realize that seed with the checked
insertion primitive, then extend from its actual sorted front. -/
def prepare (less : T → T → Bool) (seed : Nat) (cells : List (Cell T)) :
    Option (Active T) := do
  let initialized ← runLocal less (seed - 1) 1 ⟨cells.take seed, none⟩
  runLocal less (cells.length - seed) seed ⟨initialized.cells ++ cells.drop seed, initialized.temp⟩

private theorem prepare_exact (key : T → K) (seed : Nat) (cells : List (Cell T))
    (entries : List T) (live : projectSlots cells = entries.map some) (span : seed ≤ entries.length) :
    ∃ result, prepare (RustInsertionSort.keyLess key) seed cells = some result ∧
      result.project = RustInsertionSort.Buffer.ofList
        (prepareHalf (RustInsertionSort.keyLess key) seed entries) := by
  let less := RustInsertionSort.keyLess key
  let frontEntries := entries.take seed
  let suffix := entries.drop seed
  have count : cells.length = entries.length := by
    simpa using congrArg List.length live
  have prefixLength : frontEntries.length = seed := List.length_take_of_le span
  have seedSlots : projectSlots (cells.take seed) = frontEntries.map some := by
    simpa only [frontEntries, projectSlots, List.map_take] using congrArg (List.take seed) live
  have restSlots : projectSlots (cells.drop seed) = suffix.map some := by
    simpa only [suffix, projectSlots, List.map_drop] using congrArg (List.drop seed) live
  have sourceSlots : (Active.mk (cells.take seed) none).project =
      RustInsertionSort.Buffer.ofList frontEntries := by
    simp [Active.project, RustInsertionSort.Buffer.ofList, seedSlots]
  obtain ⟨front, first, frontProject⟩ := RustOwnedInsertionSort.local_exact less frontEntries _ sourceSlots
  rw [prefixLength] at first
  have equalSeed : RustInsertionSort.run less frontEntries = seedSort less seed frontEntries :=
    RustQuickSortRecursiveCanonical.stableContract_output_unique key frontEntries _ _
      (insertion_contract key frontEntries) (seedSort_contract key seed frontEntries)
  change front.project = RustInsertionSort.Buffer.ofList (RustInsertionSort.run less frontEntries) at frontProject
  rw [equalSeed] at frontProject
  have nextSlots : (Active.mk (front.cells ++ cells.drop seed) front.temp).project =
      RustInsertionSort.Buffer.ofList (seedSort less seed frontEntries ++ suffix) := by
    have owners : projectSlots front.cells = (seedSort less seed frontEntries).map some :=
      congrArg RustInsertionSort.Buffer.slots frontProject
    have temp : front.temp = none := congrArg RustInsertionSort.Buffer.temp frontProject
    have joined : projectSlots (front.cells ++ cells.drop seed) =
        projectSlots front.cells ++ projectSlots (cells.drop seed) := List.map_append
    simp [Active.project, RustInsertionSort.Buffer.ofList, joined, owners, restSlots, temp]
  obtain ⟨result, ran, exact⟩ := RustOwnedInsertionSort.loop_exact less (seedSort less seed frontEntries)
    suffix _ nextSlots
  rw [seedSort_length, prefixLength] at ran
  have suffixLength : suffix.length = entries.length - seed := List.length_drop
  rw [suffixLength] at ran
  refine ⟨result, ?_, exact⟩
  unfold prepare
  rw [count, first]
  exact ran

def place (window : Window) (before : List (Cell T)) (active : List (Cell T)) :
    List (Cell T) := before.take window.base ++ active ++ before.drop (window.base + window.width)

theorem place_slice (window : Window) (before active : List (Cell T))
    (fits : window.Fits before) (count : active.length = window.width) :
    window.slice (place window before active) = active := by
  have prefixLength : (before.take window.base).length = window.base := by
    unfold Window.Fits at fits
    exact List.length_take_of_le (by omega)
  simp only [Window.slice, place, List.append_assoc]
  have afterPrefix : (before.take window.base ++ (active ++ before.drop (window.base + window.width))).drop
      window.base = active ++ before.drop (window.base + window.width) := by
    simpa only [prefixLength] using
      (List.drop_append_length (l₁ := before.take window.base)
        (l₂ := active ++ before.drop (window.base + window.width)))
  rw [afterPrefix]
  simpa only [count] using
    (List.take_append_length (l₁ := active) (l₂ := before.drop (window.base + window.width)))

theorem place_frames (window : Window) (before active : List (Cell T))
    (fits : window.Fits before) (count : active.length = window.width) :
    (place window before active).length = before.length ∧ window.Exterior before (place window before active) := by
  have prefixLength : (before.take window.base).length = window.base := by
    unfold Window.Fits at fits
    exact List.length_take_of_le (by omega)
  constructor
  · unfold Window.Fits at fits
    simp only [place, List.length_append, List.length_drop, prefixLength, count]
    omega
  · intro i outside
    rcases outside with left | right
    · simp only [place, List.append_assoc]
      rw [List.getElem?_append_left (by rw [prefixLength]; exact left), List.getElem?_take_of_lt left]
    · unfold place
      have endLength : (before.take window.base ++ active).length = window.base + window.width := by
        simp only [List.length_append, prefixLength, count]
      rw [List.getElem?_append_right (by rw [endLength]; exact right), List.getElem?_drop, endLength]
      congr 1
      omega

def mergeRegion (scratch : Window) (count mid : Nat) : Pair :=
  ⟨⟨0, count⟩, ⟨scratch.base, mid⟩⟩

def runWindow (window : Pair) (less : T → T → Bool) (smallElement : Bool)
    (buffer : Buffer T) : Option (Buffer T) :=
  if window.input.base + window.input.width ≤ buffer.input.length then
    if window.input.width < 2 then some buffer
    else if window.input.width + 16 ≤ window.scratch.width ∧
        window.scratch.base + window.scratch.width ≤ buffer.scratch.length then do
      let mid := window.input.width / 2
      let seed := presortedLength smallElement window.input.width
      let active := window.input.slice buffer.input
      let left ← prepare less seed (active.take mid)
      let right ← prepare less seed (active.drop mid)
      if left.temp.isNone && right.temp.isNone then
        let merge ← RustOwnedMergeWindow.runWindow (mergeRegion window.scratch window.input.width mid)
          less mid ⟨left.cells ++ right.cells, buffer.scratch⟩
        pure ⟨place window.input buffer.input merge.buffer.input, merge.buffer.scratch⟩
      else none
    else none
  else none

theorem short_is_read_only (window : Pair) (less : T → T → Bool) (smallElement : Bool)
    (buffer : Buffer T) (fits : window.input.Fits buffer.input) (short : window.input.width < 2) :
    runWindow window less smallElement buffer = some buffer := by
  have inBounds : window.input.base + window.input.width ≤ buffer.input.length := fits
  simp [runWindow, inBounds, short]

theorem insufficient_scratch (window : Pair) (less : T → T → Bool) (smallElement : Bool)
    (buffer : Buffer T) (fits : window.input.Fits buffer.input)
    (nontrivial : 2 ≤ window.input.width) (short : window.scratch.width < window.input.width + 16) :
    runWindow window less smallElement buffer = none := by
  have inBounds : window.input.base + window.input.width ≤ buffer.input.length := fits
  have room : ¬ window.input.width + 16 ≤ window.scratch.width := by omega
  simp [runWindow, inBounds, Nat.not_lt.mpr nontrivial, room]

theorem runWindow_eq_generalModel (key : T → K) (window : Pair) (smallElement : Bool)
    (entries : List T) (buffer : Buffer T) (fits : window.Fits buffer)
    (live : projectSlots (window.input.slice buffer.input) = entries.map some)
    (space : window.input.width + 16 ≤ window.scratch.width)
    (vacant : projectSlots (window.scratch.slice buffer.scratch) =
      List.replicate window.scratch.width none) :
    ∃ result, runWindow window (RustInsertionSort.keyLess key) smallElement buffer = some result ∧
      window.input.slice result.input = RustOwnedPartition.liveSlots
        (generalModel (RustInsertionSort.keyLess key) smallElement entries) ∧
      result.input.length = buffer.input.length ∧ result.scratch.length = buffer.scratch.length ∧
      RustOwnedWindow.Frames window buffer result ∧
      projectSlots (window.scratch.slice result.scratch) = List.replicate window.scratch.width none := by
  let less := RustInsertionSort.keyLess key
  have count : window.input.width = entries.length := by
    simpa [window.input.slice_length _ fits.1] using congrArg List.length live
  by_cases short : window.input.width < 2
  · refine ⟨buffer, short_is_read_only _ _ _ _ fits.1 short, ?_, rfl, rfl,
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩, vacant⟩
    have shortEntries : entries.length < 2 := count ▸ short
    simp only [generalModel, shortEntries, ite_true]
    exact RustOwnedMergeUp.live_of_project _ _ live
  · let mid := window.input.width / 2
    let seed := presortedLength smallElement window.input.width
    let input := window.input.slice buffer.input
    let leftEntries := entries.take mid
    let rightEntries := entries.drop mid
    let left := prepareHalf less seed leftEntries
    let right := prepareHalf less seed rightEntries
    have seedBound := seed_spans_in_bounds smallElement entries (by omega)
    rw [← count] at seedBound
    obtain ⟨preparedLeft, ranLeft, leftExact⟩ := prepare_exact key seed (input.take mid) leftEntries
      (by simpa only [input, leftEntries, projectSlots, List.map_take] using congrArg (List.take mid) live) seedBound.1
    obtain ⟨preparedRight, ranRight, rightExact⟩ := prepare_exact key seed (input.drop mid) rightEntries
      (by simpa only [input, rightEntries, projectSlots, List.map_drop] using congrArg (List.drop mid) live) seedBound.2
    have leftSlots : projectSlots preparedLeft.cells = left.map some :=
      congrArg RustInsertionSort.Buffer.slots leftExact
    have rightSlots : projectSlots preparedRight.cells = right.map some :=
      congrArg RustInsertionSort.Buffer.slots rightExact
    have leftTemp : preparedLeft.temp = none := congrArg RustInsertionSort.Buffer.temp leftExact
    have rightTemp : preparedRight.temp = none := congrArg RustInsertionSort.Buffer.temp rightExact
    have midInside : 0 < mid ∧ mid < entries.length ∧ mid ≤ entries.length - mid := by
      dsimp only [mid]
      omega
    have lsize : left.length = mid := by
      change (prepareHalf less seed (entries.take mid)).length = mid
      rw [prepareHalf_length, List.length_take_of_le midInside.2.1.le]
    have rsize : right.length = entries.length - mid := by
      change (prepareHalf less seed (entries.drop mid)).length = _
      rw [prepareHalf_length, List.length_drop]
    let pre : Buffer T := ⟨preparedLeft.cells ++ preparedRight.cells, buffer.scratch⟩
    let region := mergeRegion window.scratch window.input.width mid
    have preLive : projectSlots pre.input = (left ++ right).map some := by
      change projectSlots (preparedLeft.cells ++ preparedRight.cells) = _
      have slots : projectSlots (preparedLeft.cells ++ preparedRight.cells) =
          projectSlots preparedLeft.cells ++ projectSlots preparedRight.cells := List.map_append
      rw [slots, leftSlots, rightSlots, List.map_append]
    have preCount : pre.input.length = window.input.width := by
      have length := congrArg List.length preLive
      simp only [projectSlots_length, List.length_map, List.length_append, lsize, rsize] at length
      omega
    have regionFits : region.Fits pre := by
      have scratch := fits.2
      change window.scratch.base + window.scratch.width ≤ buffer.scratch.length at scratch
      change 0 + window.input.width ≤ pre.input.length ∧
        window.scratch.base + mid ≤ buffer.scratch.length
      omega
    have regionInput : region.input.slice pre.input = pre.input := by
      change (pre.input.drop 0).take window.input.width = pre.input
      simp [← preCount]
    have regionWidth : region.input.width = (left ++ right).length := by
      change window.input.width = _
      simp only [List.length_append, lsize, rsize]
      omega
    have saveCount : min mid (window.input.width - mid) = mid := Nat.min_eq_left (by omega)
    have regionVacant : projectSlots (region.scratch.slice pre.scratch) = List.replicate mid none := by
      have midLE : mid ≤ window.scratch.width := by omega
      have frontEntries : region.scratch.slice pre.scratch =
          (window.scratch.slice buffer.scratch).take mid := by
        change (buffer.scratch.drop window.scratch.base).take mid =
          ((buffer.scratch.drop window.scratch.base).take window.scratch.width).take mid
        rw [List.take_take, Nat.min_eq_left midLE]
      rw [frontEntries]
      simpa only [projectSlots, List.map_take, List.take_replicate, Nat.min_eq_left midLE] using
        congrArg (List.take mid) vacant
    obtain ⟨merged, ranMerge, _, _, mergedValues, frame, released⟩ :=
      RustOwnedMergeWindow.runWindow_contract region less mid (left ++ right) pre regionFits
        regionWidth (by rw [regionInput, preLive])
        (fun _ => by
          change ((projectSlots (region.scratch.slice pre.scratch)).take
            (min mid (window.input.width - mid))) = List.replicate (min mid (window.input.width - mid)) none
          rw [saveCount, regionVacant, List.take_replicate, Nat.min_self])
    have returnsLeft : (left ++ right).take mid = left := by
      simpa only [lsize] using (List.take_append_length (l₁ := left) (l₂ := right))
    have returnsRight : (left ++ right).drop mid = right := by
      simpa only [lsize] using (List.drop_append_length (l₁ := left) (l₂ := right))
    have joinedCount : (left ++ right).length = window.input.width := regionWidth.symm
    have forward := RustMergeRuns.run_up less mid mid (left ++ right)
      midInside.1 (by rw [joinedCount, count]; exact midInside.2.1)
      (by rw [joinedCount, saveCount]) (by rw [joinedCount, count]; exact midInside.2.2)
    change region.input.slice merged.buffer.input = RustOwnedPartition.liveSlots
      (RustMergeRuns.run less mid mid (left ++ right)).output at mergedValues
    rw [forward, RustMergeRuns.executeUp_output, returnsLeft, returnsRight] at mergedValues
    have realCount : merged.buffer.input.length = window.input.width :=
      frame.inputLength.trans preCount
    have wholeRegion : region.input.slice merged.buffer.input = merged.buffer.input := by
      change (merged.buffer.input.drop 0).take window.input.width = _
      simp [← realCount]
    rw [wholeRegion] at mergedValues
    let result : Buffer T := ⟨place window.input buffer.input merged.buffer.input, merged.buffer.scratch⟩
    have originalFit : window.input.base + window.input.width ≤ buffer.input.length := fits.1
    have scratchFit : window.scratch.base + window.scratch.width ≤ buffer.scratch.length := fits.2
    have hasSpace : window.input.width + 16 ≤ window.scratch.width ∧
        window.scratch.base + window.scratch.width ≤ buffer.scratch.length := ⟨space, scratchFit⟩
    have ran : runWindow window less smallElement buffer = some result := by
      unfold runWindow
      rw [ite_eq_left originalFit, ite_eq_right short, ite_eq_left hasSpace]
      dsimp only
      have first : prepare less seed (input.take mid) = some preparedLeft := ranLeft
      have second : prepare less seed (input.drop mid) = some preparedRight := ranRight
      change (prepare less seed (input.take mid)).bind (fun lp =>
        (prepare less seed (input.drop mid)).bind (fun rp =>
          if lp.temp.isNone && rp.temp.isNone then
            (RustOwnedMergeWindow.runWindow region less mid ⟨lp.cells ++ rp.cells, buffer.scratch⟩).bind
              (fun merged => some (Buffer.mk
                (place window.input buffer.input merged.buffer.input) merged.buffer.scratch))
          else none)) = _
      rw [first, Option.bind_some, second, Option.bind_some, leftTemp, rightTemp]
      change (RustOwnedMergeWindow.runWindow region less mid pre).bind _ = _
      rw [ranMerge]
      rfl
    have frames := place_frames window.input buffer.input merged.buffer.input fits.1 realCount
    refine ⟨result, ran, ?_, frames.1, frame.scratchLength, ⟨frames.2, ?_⟩, ?_⟩
    · change window.input.slice (place window.input buffer.input merged.buffer.input) = _
      rw [place_slice _ _ _ fits.1 realCount, mergedValues]
      have notShort : ¬entries.length < 2 := by omega
      simp [generalModel, notShort, left, right, leftEntries, rightEntries, mid, seed, count, less]
    · intro i outside
      apply frame.exterior.2
      change i < window.scratch.base ∨ window.scratch.base + mid ≤ i
      rcases outside with left | right
      · exact Or.inl left
      · exact Or.inr (by omega)
    · have active : ¬ RustOwnedMergeWindow.refuses region mid := by
        change ¬ (mid = 0 ∨ window.input.width ≤ mid ∨ mid < min mid (window.input.width - mid))
        rw [saveCount]
        omega
      have frontEntries := released active
      change projectSlots ((RustOwnedMergeWindow.scratchPrefix region
        (min mid (window.input.width - mid))).scratch.slice result.scratch) =
        List.replicate (min mid (window.input.width - mid)) none at frontEntries
      rw [saveCount] at frontEntries
      have resultFit : window.scratch.Fits result.scratch := by
        change window.scratch.base + window.scratch.width ≤ merged.buffer.scratch.length
        rw [frame.scratchLength]
        exact scratchFit
      apply List.ext_getElem?
      intro i
      by_cases inside : i < window.scratch.width
      · have afterAt := RustOwnedWindow.read_translate window.scratch result.scratch i inside
        rw [projectSlots_get, afterAt]
        have expected : (List.replicate window.scratch.width (none : Option T))[i]? = some none :=
          List.getElem?_replicate_of_lt inside
        rw [expected]
        by_cases saved : i < mid
        · have cell := congrArg (fun values : List (Option T) => values[i]?) frontEntries
          have indexed := RustOwnedWindow.read_translate
            (RustOwnedMergeWindow.scratchPrefix region mid).scratch result.scratch i saved
          change ((result.scratch.drop window.scratch.base).take mid)[i]? =
            result.scratch[window.scratch.base + i]? at indexed
          change (projectSlots ((result.scratch.drop window.scratch.base).take mid))[i]? =
            (List.replicate mid (none : Option T))[i]? at cell
          rw [projectSlots_get, indexed, List.getElem?_replicate_of_lt saved] at cell
          exact cell
        · have same := frame.exterior.2 (window.scratch.base + i) (Or.inr (by
            change window.scratch.base + mid ≤ window.scratch.base + i
            omega))
          change result.scratch[window.scratch.base + i]? = buffer.scratch[window.scratch.base + i]? at same
          rw [same]
          have cell := congrArg (fun values : List (Option T) => values[i]?) vacant
          simpa only [projectSlots_get, RustOwnedWindow.read_translate window.scratch buffer.scratch i inside,
            expected] using cell
      · have size := window.scratch.slice_length result.scratch resultFit
        rw [List.getElem?_eq_none (by rw [projectSlots_length, size]; omega),
          List.getElem?_eq_none (by rw [List.length_replicate]; omega)]

theorem output_stable (key : T → K) (smallElement : Bool) (entries : List T) :
    StableContract key entries (generalModel (RustInsertionSort.keyLess key) smallElement entries) :=
  generalModel_contract key smallElement entries

theorem quicksort_scratch_admits (width scratch : Nat) (small : width ≤ 32) (room : 48 ≤ scratch) :
    width + 16 ≤ scratch :=
  quicksort_general_scratch_sufficient _ _ small room

namespace Controls

def testInput (length scratch : Nat) : Buffer Nat :=
  ⟨[.live 700] ++ (List.range length).reverse.map Cell.live ++ [.live 900],
    List.replicate scratch (.vacant (some 777))⟩

def observes (length scratch : Nat) (small : Bool) : Bool :=
  let window : Pair := ⟨⟨1, length⟩, ⟨0, scratch⟩⟩
  let buffer := testInput length scratch
  match runWindow window (fun a b => decide (a < b)) small buffer with
  | none => false
  | some result =>
    decide (projectSlots result.input = (700 :: List.range length ++ [900]).map some ∧
      projectSlots result.scratch = List.replicate scratch none)

theorem empty_and_singleton_before_scratch :
    observes 0 0 true = true ∧ observes 1 0 false = true := by decide +kernel

theorem seed_boundary_eight :
    observes 7 23 true = true ∧ observes 8 24 true = true := by decide +kernel

theorem seed_boundary_sixteen :
    observes 15 31 true = true ∧ observes 16 32 true = true ∧ observes 16 32 false = true := by
  decide +kernel

set_option maxRecDepth 5000 in
theorem threshold_boundary :
    observes 31 47 true = true ∧ observes 32 48 true = true ∧ observes 32 48 false = true := by
  decide +kernel

theorem short_scratch_rejects :
    observes 8 23 false = false := rfl

end Controls

end RegexRel.RustOwnedSmallSort
