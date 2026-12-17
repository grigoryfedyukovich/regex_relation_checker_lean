module

public import RegexRel.RustDriftStackRun

@[expose] public section

/-!
# Compose successful entry, deferred scratch, and fixed run-stack replay
-/

namespace RegexRel.RustStableEntryStackReplay

open RustDriftDriver RustDriftDiscovery RustDriftRoot RustDriftOuter
open RustDriftRunWindow RustDriftFinalSlice RustDriftQuicksortWorkspace
open RustStableEntryWorkspace RustStableSmallSort RustStableEntryReplay
open RustDriftStackReplay RustDriftStackRun RustDriftStackSlots

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

theorem complete_entry_with_stack (key : T → K) (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (entries : List T) (positiveSize : 0 < elementBytes)
    (large : 20 < entries.length) (fits : entries.length < scaleBase)
    (heap : stackCapacity elementBytes < requested entries.length elementBytes →
      requested entries.length elementBytes ≤ heapCapacity) :
    let scratch := selected entries.length elementBytes heapCapacity
    let eager := decide (entries.length ≤ generalThreshold * 2)
    let result := discover key smallElement eager entries scratch fits initialTreeState entries
      (initial_head key entries scratch)
    let root := finalTree scratch result.finish
    let slice := collapsedOutput key scratch result.finish RustDriftScheduler.rootDepth
    let initial := List.replicate 66 (none : Option (TreeCell T))
    let ordinary := applyTrace result.trace initial
    let depth := RustDriftScheduler.rootDepth
    let collapsed := collapseTrees scratch depth result.finish.stack result.finish.prev
    (normalEntry key smallElement elementBytes heapCapacity entries fits =
      finalDispatch key (root.eval key scratch).sorted slice) ∧
      StableContract key entries (normalEntry key smallElement elementBytes heapCapacity entries fits) ∧
      CallsFit key scratch root ∧
      ((root.eval key scratch).sorted = false → slice.length ≤ scratch) ∧
      ReadThrough result.trace initial ∧ ReadTrace ordinary depth result.finish.stack ∧
      collapsed.1.length = 1 ∧
      Initialized (pushCell ordinary collapsed depth) (finalStack scratch result.finish) := by
  dsimp only
  obtain ⟨entry, _, stable, calls, finalRoom, _⟩ :=
    complete_entry key smallElement elementBytes heapCapacity entries positiveSize large fits heap
  have storage := discovery_and_root key smallElement
    (decide (entries.length ≤ generalThreshold * 2)) entries
    (selected entries.length elementBytes heapCapacity) fits (by omega)
  exact ⟨entry, stable, calls, finalRoom, storage⟩

end RegexRel.RustStableEntryStackReplay
