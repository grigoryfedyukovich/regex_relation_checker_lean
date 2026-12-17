module

public import RegexRel.RustDriftWholeWorkspace
public import RegexRel.RustDriftFinalSlice

@[expose] public section

/-!
# Large stable-sort entry through final modeled dispatch

Under successful workspace provision, the ordinary nonzero-size entry
uses the modeled source discovery, root slice and conditional final sort.
Its chosen capacity discharges deferred quicksort and general small-sort
requirements along that execution.
-/

namespace RegexRel.RustStableEntryReplay

open RustDriftDriver RustDriftDiscovery RustDriftRoot RustDriftOuter
open RustDriftRunWindow RustDriftFinalSlice RustDriftQuicksortWorkspace
open RustStableEntryWorkspace RustStableSmallSort

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

theorem complete_entry (key : T → K) (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (entries : List T) (_positiveSize : 0 < elementBytes)
    (large : 20 < entries.length) (fits : entries.length < scaleBase)
    (heap : stackCapacity elementBytes < requested entries.length elementBytes →
      requested entries.length elementBytes ≤ heapCapacity) :
    let scratch := selected entries.length elementBytes heapCapacity
    let eager := decide (entries.length ≤ generalThreshold * 2)
    let result := discover key smallElement eager entries scratch fits initialTreeState entries
      (initial_head key entries scratch)
    let root := finalTree scratch result.finish
    let slice := collapsedOutput key scratch result.finish RustDriftScheduler.rootDepth
    (normalEntry key smallElement elementBytes heapCapacity entries fits =
      finalDispatch key (root.eval key scratch).sorted slice) ∧
      slice.length = entries.length ∧ StableContract key entries
        (normalEntry key smallElement elementBytes heapCapacity entries fits) ∧
      CallsFit key scratch root ∧
      ((root.eval key scratch).sorted = false → slice.length ≤ scratch) ∧
      (∀ length ≤ generalThreshold, length + 16 ≤ scratch) := by
  dsimp only
  let scratch := selected entries.length elementBytes heapCapacity
  let eager := decide (entries.length ≤ generalThreshold * 2)
  let result := discover key smallElement eager entries scratch fits initialTreeState entries
    (initial_head key entries scratch)
  let root := finalTree scratch result.finish
  let slice := collapsedOutput key scratch result.finish RustDriftScheduler.rootDepth
  have workspace := selected_covers_drift entries.length elementBytes heapCapacity heap
  have half : entries.length - entries.length / 2 ≤ scratch :=
    le_trans (Nat.le_max_left _ _) workspace
  have small : generalScratchLength ≤ scratch := le_trans (Nat.le_max_right _ _) workspace
  have short : ¬entries.length < 2 := by omega
  have below : ¬entries.length ≤ 20 := by omega
  have sentinel := result.final_sentinel (by omega)
  have rootSlice : slice = (root.eval key scratch).output :=
    collapsedRoot_output key scratch result.finish sentinel
  have entry : normalEntry key smallElement elementBytes heapCapacity entries fits =
      finalDispatch key (root.eval key scratch).sorted slice := by
    rw [rootSlice]
    simp only [normalEntry, sortModel, ite_eq_right short, ite_eq_right below]
    change driftTreeModel key scratch root = finalDispatch key (root.eval key scratch).sorted
      (root.eval key scratch).output
    cases flag : (root.eval key scratch).sorted <;>
      simp [driftTreeModel, finalizeSegment, finalDispatch, flag]
  have finished := discoveredFinalSlice_contract result (by omega) half
  have calls := RustDriftWholeWorkspace.whole_workspace key smallElement eager entries scratch fits half
  refine ⟨entry, finished.1, ?_, calls.1, ?_, ?_⟩
  · rw [entry]
    exact finished.2
  · intro unsorted
    exact (congrArg List.length rootSlice).trans_le (calls.2 unsorted)
  · intro length hlength
    exact quicksort_general_scratch_sufficient length scratch hlength small

end RegexRel.RustStableEntryReplay
