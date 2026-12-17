module

public import RegexRel.RustOwnedQuickSort
public import RegexRel.RustQuickSortRecursiveCallers

@[expose] public section

namespace RegexRel.RustOwnedLogicalMerge

open RustOwnedStorage RustOwnedPartition
open RustOwnedWindow (Pair)
open RustOwnedQuickSort (leftRegion rightRegion)
open RustOwnedEagerFallback (PhysicalFrame VacantScratch)
open RustDriftScheduler (Run logicalMergeRun)
open RustInsertionSort (keyLess)
open RustLogicalMerge (Action quickLimit)
open RustQuickSortAncestorInvariant (ancestorLowerBound_none)
open RustQuickSortRecursiveEval (PivotRefPolicy)
open RustQuickSortWhole (quickSortFn)

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

/-- The same reserve must accommodate each deferred run at its own call.
Already-sorted runs need only the shorter-half copy space. -/
def Workspace (capacity : Nat) (left right : Run) : Prop :=
  (left.sorted = false → left.length ≤ capacity) ∧
    (right.sorted = false → right.length ≤ capacity) ∧ min left.length right.length ≤ capacity

structure Result (T : Type u) where
  buffer : Buffer T
  descriptor : Run
  requests : List Action

def prepareHalf (key : T → K) (smallElement : Bool) (policy : PivotRefPolicy T)
    (window : Pair) (offset : Nat) (isSorted : Bool) (buffer : Buffer T) :
    Option (Buffer T × List Action) :=
  if isSorted then some (buffer, [])
  else
    let limit := quickLimit window.input.width
    (RustOwnedQuickSort.runAux key smallElement policy limit none window buffer).map fun result =>
      (result, [.quickSort offset window.input.width limit])

def runWindow (key : T → K) (smallElement : Bool) (policy : PivotRefPolicy T)
    (window : Pair) (left right : Run) (buffer : Buffer T) : Option (Result T) :=
  if left.length + right.length = window.input.width then
    if RustLogicalMerge.physical window.scratch.width window.input.width left.sorted right.sorted then do
      let first ← prepareHalf key smallElement policy (leftRegion window left.length) 0 left.sorted buffer
      let second ← prepareHalf key smallElement policy (rightRegion window left.length) left.length right.sorted first.1
      let (descriptor, merged) ← RustOwnedEagerFallback.mergeSorted window (keyLess key) window.input.width
        ⟨left.length, true⟩ ⟨right.length, true⟩ second.1
      some ⟨merged, descriptor, first.2 ++ second.2 ++ [.merge left.length]⟩
    else some ⟨buffer, ⟨window.input.width, false⟩, []⟩
  else none

theorem descriptor_of_success (key : T → K) (smallElement : Bool) (policy : PivotRefPolicy T)
    (window : Pair) (left right : Run) (buffer : Buffer T) (result : Result T)
    (ran : runWindow key smallElement policy window left right buffer = some result) :
    result.descriptor = logicalMergeRun window.scratch.width left right := by
  unfold runWindow at ran
  split at ran
  · rename_i count
    split at ran
    · rename_i physical
      rw [← count] at physical
      have notLazy : ¬ (left.length + right.length ≤ window.scratch.width ∧
          left.sorted = false ∧ right.sorted = false) := by
        intro lazy
        have no := (RustLogicalMerge.physical_eq_false_iff _ _ _ _).mpr lazy
        rw [no] at physical
        contradiction
      unfold logicalMergeRun
      rw [ite_eq_right notLazy]
      obtain ⟨first, _, tail⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨second, _, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨⟨descriptor, after⟩, merged, tail⟩ := Option.bind_eq_some_iff.mp tail
      cases tail
      have exact := RustOwnedEagerFallback.mergeSorted_descriptor window (keyLess key) window.input.width
        ⟨left.length, true⟩ ⟨right.length, true⟩ descriptor second.1 after merged
      have mergedSorted : logicalMergeRun window.scratch.width ⟨left.length, true⟩ ⟨right.length, true⟩ =
          ⟨left.length + right.length, true⟩ := by simp [logicalMergeRun]
      exact exact.2.2.trans mergedSorted
    · rename_i physical
      have no : RustLogicalMerge.physical window.scratch.width (left.length + right.length)
          left.sorted right.sorted = false := by
        rw [count]
        cases flag : RustLogicalMerge.physical window.scratch.width window.input.width left.sorted right.sorted
        · rfl
        · exact False.elim (physical flag)
      have lazy := (RustLogicalMerge.physical_eq_false_iff _ _ _ _).mp no
      cases ran
      rw [logicalMergeRun, ite_eq_left lazy, count]
  · cases ran

theorem lazy_read_only (key : T → K) (smallElement : Bool) (policy : PivotRefPolicy T)
    (window : Pair) (left right : Run) (buffer : Buffer T)
    (count : left.length + right.length = window.input.width)
    (lazy : RustLogicalMerge.physical window.scratch.width window.input.width left.sorted right.sorted = false) :
    runWindow key smallElement policy window left right buffer =
      some ⟨buffer, ⟨window.input.width, false⟩, []⟩ := by
  simp only [runWindow, count, ↓reduceIte, lazy, Bool.false_eq_true]

private theorem prepare_half_exact (key : T → K) (smallElement : Bool) (policy : PivotRefPolicy T)
    (window : Pair) (offset : Nat) (entries : List T) (flag : Bool) (buffer : Buffer T)
    (fits : window.Fits buffer) (live : window.input.slice buffer.input = liveSlots entries)
    (scale : entries.length < RustDriftDriver.scaleBase)
    (room : flag = false → entries.length ≤ window.scratch.width)
    (scratch : 48 ≤ window.scratch.width) (vacant : VacantScratch window buffer) :
    let model := RustLogicalMerge.prepare (quickSortFn key) window.scratch.width flag entries
    let trace := if flag then [] else [Action.quickSort offset entries.length (quickLimit entries.length)]
    ∃ result, prepareHalf key smallElement policy window offset flag buffer = some (result, trace) ∧
      window.input.slice result.input = liveSlots model ∧ model.length = entries.length ∧
      PhysicalFrame window buffer result ∧ VacantScratch window result := by
  have count := RustOwnedQuickSort.width_exact window entries buffer fits live
  cases flag
  case true =>
    exact ⟨buffer, rfl, live, rfl, PhysicalFrame.refl _ _, vacant⟩
  case false =>
    have space := room rfl
    obtain ⟨result, returned, payload, frame, empty⟩ :=
      RustOwnedQuickSort.runAux_contract key smallElement policy 0 (quickLimit entries.length) none
        entries window buffer fits live scale space scratch vacant (ancestorLowerBound_none key entries)
    have canonical := RustQuickSortRecursiveGeneral.generalEvalAux_eq_wholeModel key smallElement policy
      0 window.scratch.width (quickLimit entries.length) none entries scratch
      (ancestorLowerBound_none key entries) space
    rw [canonical] at payload
    refine ⟨result, ?_, ?_, ?_, frame, empty⟩
    · unfold prepareHalf
      simp only [Bool.false_eq_true, ↓reduceIte, count, returned, Option.map_some]
    · simpa only [RustLogicalMerge.prepare_false, RustQuickSortWhole.stableSort_quickSortFn] using payload
    · simp only [RustLogicalMerge.prepare_false, RustQuickSortWhole.stableSort_quickSortFn]
      exact (RustQuickSortWhole.wholeModel_contract key entries).perm.length_eq

theorem runWindow_contract (key : T → K) (smallElement : Bool) (policy : PivotRefPolicy T)
    (window : Pair) (left right : List T) (leftFlag rightFlag : Bool) (buffer : Buffer T)
    (fits : window.Fits buffer) (live : window.input.slice buffer.input = liveSlots (left ++ right))
    (scale : (left ++ right).length < RustDriftDriver.scaleBase)
    (space : Workspace window.scratch.width ⟨left.length, leftFlag⟩ ⟨right.length, rightFlag⟩)
    (scratch : 48 ≤ window.scratch.width) (vacant : VacantScratch window buffer)
    (marked : RustLogicalMergeCorrect.MarkedSorted key left.length leftFlag rightFlag (left ++ right)) :
    let model := RustLogicalMerge.run (keyLess key) (quickSortFn key) window.scratch.width
      left.length leftFlag rightFlag (left ++ right)
    ∃ result, runWindow key smallElement policy window ⟨left.length, leftFlag⟩ ⟨right.length, rightFlag⟩ buffer =
      some result ∧ result.descriptor = ⟨model.length, model.sorted⟩ ∧ result.requests = model.actions ∧
      window.input.slice result.buffer.input = liveSlots model.output ∧
      RustLogicalMergeCorrect.ResultInvariant key window.scratch.width model ∧
      PhysicalFrame window buffer result.buffer ∧ VacantScratch window result.buffer := by
  dsimp only
  let capacity := window.scratch.width
  let less := keyLess key
  let quick := quickSortFn key
  have width : window.input.width = (left ++ right).length :=
    RustOwnedQuickSort.width_exact window _ buffer fits live
  have count : left.length + right.length = window.input.width := by simp [width]
  have mid : left.length ≤ (left ++ right).length := by simp
  have subtract : (left ++ right).length - left.length = right.length := by simp
  have required : min left.length ((left ++ right).length - left.length) ≤ capacity := by rw [subtract]; exact space.2.2
  have invariant := RustLogicalMergeCorrect.run_invariant key quick capacity left.length leftFlag rightFlag
    (left ++ right) mid marked (RustQuickSortWhole.permCalls key _ _ _ _ _)
    (RustQuickSortWhole.sortedCalls key _ _ _ _ _) required
  cases physical : RustLogicalMerge.physical capacity window.input.width leftFlag rightFlag
  case false =>
    have semantic : RustLogicalMerge.physical capacity (left ++ right).length leftFlag rightFlag = false := by
      rwa [← width]
    refine ⟨⟨buffer, ⟨window.input.width, false⟩, []⟩, lazy_read_only _ _ _ _ _ _ _ count physical,
      ?_, ?_, ?_, invariant, PhysicalFrame.refl _ _, vacant⟩
    all_goals rw [RustLogicalMerge.run_lazy _ _ _ _ _ _ _ semantic]
    · rw [width]
    · exact live
  case true =>
    let l := RustLogicalMerge.prepare quick capacity leftFlag left
    let r := RustLogicalMerge.prepare quick capacity rightFlag right
    have semantic : RustLogicalMerge.physical capacity (left ++ right).length leftFlag rightFlag = true := by
      rwa [← width]
    obtain ⟨first, preparedL, valuesL, lengthL, leftFrame, freeL⟩ :=
      prepare_half_exact key smallElement policy (leftRegion window left.length) 0 left leftFlag buffer
        (RustOwnedQuickSort.leftFits _ _ _ fits (by omega)) (RustOwnedQuickSort.leftLive _ _ _ _ count live)
        (mid.trans_lt scale) space.1 scratch vacant
    change l.length = left.length at lengthL
    obtain ⟨leftApplied, outerL⟩ :=
      RustOwnedQuickSort.afterLeft window left right l buffer first fits count live leftFrame valuesL
    have countL : l.length + right.length = window.input.width := by rw [lengthL]; exact count
    have sideR : rightRegion window l.length = rightRegion window left.length := by rw [lengthL]
    have beforeSecond : window.Fits first := outerL.fits fits
    obtain ⟨second, preparedR, valuesR, lengthR, rightFrame, freeR⟩ :=
      prepare_half_exact key smallElement policy (rightRegion window l.length) left.length right rightFlag first
        (RustOwnedQuickSort.rightFits _ _ _ beforeSecond (by omega))
        (RustOwnedQuickSort.rightLive _ _ _ _ countL leftApplied) (by simp only [List.length_append] at scale; omega)
        space.2.1 scratch freeL
    change r.length = right.length at lengthR
    obtain ⟨both, outerR⟩ :=
      RustOwnedQuickSort.afterRight window l right r first second beforeSecond countL leftApplied rightFrame valuesR
    have enough : min l.length r.length ≤ capacity := by rw [lengthL, lengthR]; exact space.2.2
    obtain ⟨after, merged, payload, inputSize, scratchSize, exterior, free⟩ :=
      RustOwnedEagerFallback.mergeSorted_exact window less [] l r [] second (outerR.fits beforeSecond)
        (by simpa only [List.nil_append, List.append_nil] using both) freeR enough
    have prepared : RustLogicalMerge.prepared quick capacity left.length leftFlag rightFlag (left ++ right) =
        l ++ r := by
      simp [RustLogicalMerge.prepared, l, r]
    let actions := RustLogicalMerge.requests (left ++ right).length left.length leftFlag rightFlag
    refine ⟨⟨after, ⟨window.input.width, true⟩, actions⟩, ?_, ?_, ?_, ?_, invariant,
      (outerL.trans outerR).trans ⟨inputSize, scratchSize, exterior⟩, free⟩
    · unfold runWindow
      simp only [count, ↓reduceIte, bind, preparedL, Option.bind_some]
      rw [sideR] at preparedR
      rw [preparedR, Option.bind_some]
      simp only [List.length_nil, Nat.zero_add, lengthL, lengthR, count] at merged
      rw [merged, Option.bind_some]
      dsimp only [capacity] at semantic
      simp [actions, RustLogicalMerge.requests, width, ← List.length_append, semantic, subtract]
    · rw [RustLogicalMerge.run_physical _ _ _ _ _ _ _ semantic, width]
    · rw [RustLogicalMerge.run_physical _ _ _ _ _ _ _ semantic]
    · rw [RustLogicalMerge.run_physical _ _ _ _ _ _ _ semantic]
      simp only [List.nil_append, List.append_nil, lengthL] at payload
      rw [prepared, RustMergeReplay.run_eq]
      exact payload

namespace Controls

def observe (left right : List Nat) (leftFlag rightFlag : Bool) (capacity : Nat) :
    Option (List (Option Nat) × Bool × List Action) :=
  let entries := left ++ right
  let window : Pair := ⟨⟨1, entries.length⟩, ⟨0, capacity⟩⟩
  let initial := Buffer.ofList (97 :: entries ++ [98]) capacity
  (runWindow id true RustQuickSortRecursiveEval.copiedPivotRefPolicy window
    ⟨left.length, leftFlag⟩ ⟨right.length, rightFlag⟩ initial).map fun result =>
      (projectSlots result.buffer.input, result.descriptor.sorted, result.requests)

set_option maxRecDepth 12000
set_option maxHeartbeats 16000000

theorem lazy_both_deferred :
    observe [5, 1] [4, 2] false false 48 = some ([97, 5, 1, 4, 2, 98].map some, false, []) := by
  decide +kernel

theorem physical_left_deferred :
    observe [5, 1] [2, 4] false true 48 =
      some ([97, 1, 2, 4, 5, 98].map some, true, [.quickSort 0 2 (quickLimit 2), .merge 2]) := by
  decide +kernel

theorem physical_right_deferred :
    observe [1, 5] [4, 2] true false 48 =
      some ([97, 1, 2, 4, 5, 98].map some, true, [.quickSort 2 2 (quickLimit 2), .merge 2]) := by
  decide +kernel

theorem physical_both_sorted :
    observe [1, 5] [2, 4] true true 48 =
      some ([97, 1, 2, 4, 5, 98].map some, true, [.merge 2]) := by
  decide +kernel

theorem physical_both_deferred_in_order :
    observe (List.range 25).reverse ((List.range 25).map (fun n => 49 - n)) false false 48 =
      some ((97 :: List.range 50 ++ [98]).map some, true,
        [.quickSort 0 25 (quickLimit 25), .quickSort 25 25 (quickLimit 25), .merge 25]) := by
  decide +kernel

theorem physical_empty_boundary :
    observe [] [2, 4] true true 48 = some ([97, 2, 4, 98].map some, true, [.merge 0]) := by
  decide +kernel

end Controls

end RegexRel.RustOwnedLogicalMerge
