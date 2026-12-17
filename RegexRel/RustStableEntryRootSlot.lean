module

public import RegexRel.RustStableEntryStackReplay

@[expose] public section

/-!
# Identify the final root in the exact initialized physical stack slot
-/

namespace RegexRel.RustStableEntryRootSlot

open RustDriftDriver RustDriftDiscovery RustDriftRoot RustDriftOuter
open RustDriftRunWindow RustDriftFinalSlice RustStableEntryWorkspace RustStableSmallSort
open RustDriftStackReplay RustDriftStackRun RustDriftStackSlots RustStableEntryStackReplay

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

theorem final_root_slot (key : T → K) (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (entries : List T) (positiveSize : 0 < elementBytes)
    (large : 20 < entries.length) (fits : entries.length < scaleBase)
    (heap : stackCapacity elementBytes < requested entries.length elementBytes →
      requested entries.length elementBytes ≤ heapCapacity) :
    let scratch := selected entries.length elementBytes heapCapacity
    let eager := decide (entries.length ≤ generalThreshold * 2)
    let discovery := discover key smallElement eager entries scratch fits initialTreeState entries
      (initial_head key entries scratch)
    let root := finalTree scratch discovery.finish
    let depth := RustDriftScheduler.rootDepth
    let collapsed := collapseTrees scratch depth discovery.finish.stack discovery.finish.prev
    let initial := List.replicate 66 (none : Option (TreeCell T))
    let storage := pushCell (applyTrace discovery.trace initial) collapsed depth
    let slice := collapsedOutput key scratch discovery.finish depth
    storage[1]? = some (some ⟨root, depth⟩) ∧ storage.length = 66 ∧
      normalEntry key smallElement elementBytes heapCapacity entries fits =
        finalDispatch key (root.eval key scratch).sorted slice ∧
      StableContract key entries (normalEntry key smallElement elementBytes heapCapacity entries fits) := by
  dsimp only
  obtain ⟨entry, stable, _, _, _, _, remaining, initialized⟩ :=
    complete_entry_with_stack key smallElement elementBytes heapCapacity entries positiveSize large fits heap
  have top := physical_top initialized
  change _ = 1 at remaining
  rw [remaining] at top
  exact ⟨top, initialized.capacity, entry, stable⟩

end RegexRel.RustStableEntryRootSlot
