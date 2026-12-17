module

public import RegexRel.RustStableEntryRootSlot

@[expose] public section

/-!
# Parallel fixed run/depth arrays for the driftsort stack

Stages 65--70 replayed the source scheduler through one 66-slot logical cell
array.  The Rust source keeps the run descriptor and desired depth in parallel
fixed arrays.  This module projects the accepted cell replay to those two
arrays and proves that every active cell is represented at the same physical
index in both projections.  The exact discovery/root replay therefore ends
with the final root run descriptor and root depth together in source slot one.

This is still an initialization/value refinement.  It does not model
`MaybeUninit`, raw-pointer provenance, moves/drops, or unwind restoration.
-/

namespace RegexRel.RustDriftParallelStack

open RustDriftDriver RustDriftDiscovery RustDriftRoot RustDriftOuter
open RustDriftRunWindow RustDriftFinalSlice RustStableEntryWorkspace RustStableSmallSort
open RustDriftStackReplay RustDriftStackRun RustDriftStackSlots RustStableEntryRootSlot

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

abbrev RunSlots := List (Option RustDriftScheduler.Run)
abbrev DepthSlots := List (Option RustDriftScheduler.Depth)

/-- Source-shaped run-descriptor array projected from the accepted physical
cell storage. -/
def runSlots (scratch : Nat) (slots : Slots T) : RunSlots :=
  slots.map (fun slot => slot.map (fun cell => MergeTree.descriptor scratch cell.tree))

/-- Source-shaped desired-depth array projected from the same cell storage. -/
def depthSlots (slots : Slots T) : DepthSlots :=
  slots.map (fun slot => slot.map (fun cell => cell.desiredDepth))

/-- Both source arrays have the fixed 66-cell capacity, and every active stack
cell is present at the same physical index in both arrays. -/
structure ParallelInitialized (scratch : Nat) (runs : RunSlots) (depths : DepthSlots)
    (stack : List (TreeCell T)) : Prop where
  runCapacity : runs.length = 66
  depthCapacity : depths.length = 66
  active : ∀ index cell, index < stack.length → stack.reverse[index]? = some cell →
    runs[index]? = some (some (MergeTree.descriptor scratch cell.tree)) ∧
      depths[index]? = some (some cell.desiredDepth)

/-- Every accepted initialized cell array induces the exact pair of initialized
source run/depth arrays. -/
theorem project_initialized (scratch : Nat) {slots : Slots T} {stack : List (TreeCell T)}
    (initialized : Initialized slots stack) :
    ParallelInitialized scratch (runSlots scratch slots) (depthSlots slots) stack := by
  refine ⟨?_, ?_, ?_⟩
  · simp [runSlots, initialized.capacity]
  · simp [depthSlots, initialized.capacity]
  · intro index cell active hcell
    have hslot := initialized.active index active
    simp only [hcell, Option.map_some] at hslot
    constructor
    · simp [runSlots, List.getElem?_map, hslot]
    · simp [depthSlots, List.getElem?_map, hslot]

/-- Project the exact Stage68 discovery trace and final root push to the two
fixed source arrays.  All active final cells remain initialized in lockstep. -/
theorem discovery_parallel_initialized (key : T → K) (smallElement eager : Bool)
    (entries : List T) (scratch : Nat) (fits : entries.length < scaleBase)
    (positive : 0 < entries.length) :
    let discovery := discover key smallElement eager entries scratch fits initialTreeState entries
      (initial_head key entries scratch)
    let initial := List.replicate 66 (none : Option (TreeCell T))
    let ordinary := applyTrace discovery.trace initial
    let depth := RustDriftScheduler.rootDepth
    let collapsed := collapseTrees scratch depth discovery.finish.stack discovery.finish.prev
    let storage := pushCell ordinary collapsed depth
    ParallelInitialized scratch (runSlots scratch storage) (depthSlots storage)
      (finalStack scratch discovery.finish) := by
  dsimp only
  have replay := discovery_and_root key smallElement eager entries scratch fits positive
  exact project_initialized scratch replay.2.2.2

/-- At the complete stable-entry boundary the exact final root occupies source
slot one in both physical arrays: its run descriptor in the run array and
`rootDepth` in the depth array. -/
theorem final_root_parallel_slots (key : T → K) (smallElement : Bool)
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
    (runSlots scratch storage)[1]? = some (some (MergeTree.descriptor scratch root)) ∧
      (depthSlots storage)[1]? = some (some depth) ∧
      (runSlots scratch storage).length = 66 ∧
      (depthSlots storage).length = 66 ∧
      normalEntry key smallElement elementBytes heapCapacity entries fits =
        finalDispatch key (root.eval key scratch).sorted slice ∧
      StableContract key entries (normalEntry key smallElement elementBytes heapCapacity entries fits) := by
  dsimp only
  obtain ⟨hslot, hcapacity, hentry, hstable⟩ :=
    final_root_slot key smallElement elementBytes heapCapacity entries positiveSize large fits heap
  refine ⟨?_, ?_, ?_, ?_, hentry, hstable⟩
  · rw [runSlots, List.getElem?_map]
    simpa using congrArg
      (fun value : Option (Option (TreeCell T)) =>
        value.map (fun slot => slot.map (fun cell =>
          MergeTree.descriptor (selected entries.length elementBytes heapCapacity) cell.tree)))
      hslot
  · rw [depthSlots, List.getElem?_map]
    simpa using congrArg
      (fun value : Option (Option (TreeCell T)) =>
        value.map (fun slot => slot.map (fun cell => cell.desiredDepth)))
      hslot
  · simpa only [runSlots, List.length_map] using hcapacity
  · simpa only [depthSlots, List.length_map] using hcapacity

end RegexRel.RustDriftParallelStack
