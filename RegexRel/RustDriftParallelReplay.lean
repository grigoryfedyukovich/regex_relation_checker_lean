module

public import RegexRel.RustDriftParallelOps
public import RegexRel.RustQuickSortRecursiveEntry

@[expose] public section

/-!
# Replay the exact scheduler on separate run and depth arrays

The two arrays are updated independently by the numeric operations of Stage90.
This module executes those updates along the existing discovery trace, rather
than defining the final arrays as projections of the final cell storage.  A
simulation theorem proves that the execution agrees with that projection.
Every observed top run/depth pair and the final root slot are then connected to
the accepted scheduler and recursive stable-entry contract.

The trace still supplies the verified scheduler decisions and merge trees.
This is an operational value-array refinement, not a byte-level Rust execution
or a proof about pointer provenance, destructors, or unwinding.
-/

namespace RegexRel.RustDriftParallelReplay

open RustDriftDriver RustDriftOuter RustDriftRoot RustDriftDiscovery
open RustDriftStackReplay RustDriftStackSlots
open RustDriftParallelStack
open RustDriftParallelOps (Arrays project)
open RustStableEntryWorkspace RustStableSmallSort RustDriftFinalSlice

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

/-- Execute the separate run/depth writes along the exact discovery trace. -/
def applyTrace {n scratch : Nat} {start finish : TreeState T} :
    Trace n scratch start finish → Arrays → Arrays
  | .done _, arrays => arrays
  | @Trace.step _ _ _ state _ tree bounds rest, arrays =>
      let depth := stepDepth n scratch state tree bounds
      let collapsed := collapseTrees scratch depth state.stack state.prev
      applyTrace rest (RustDriftParallelOps.push scratch arrays collapsed depth)

/-- Every top observation reads both components of the same active cell. -/
def ReadTrace (scratch : Nat) (arrays : Arrays) (incoming : RustDriftScheduler.Depth) :
    List (TreeCell T) → Prop
  | [] | [_] => True
  | top :: next :: tail =>
      arrays.1[(next :: tail).length]? =
          some (some (MergeTree.descriptor scratch top.tree)) ∧
        arrays.2[(next :: tail).length]? = some (some top.desiredDepth) ∧
        (incoming ≤ top.desiredDepth → ReadTrace scratch arrays incoming (next :: tail))

/-- Read validity is retained at every intermediate pair of arrays. -/
def ReadThrough {n scratch : Nat} {start finish : TreeState T} :
    Trace n scratch start finish → Arrays → Prop
  | .done _, _ => True
  | @Trace.step _ _ _ state _ tree bounds rest, arrays =>
      let depth := stepDepth n scratch state tree bounds
      let collapsed := collapseTrees scratch depth state.stack state.prev
      ReadTrace scratch arrays depth state.stack ∧
        ReadThrough rest (RustDriftParallelOps.push scratch arrays collapsed depth)

/-- Each separate-array update simulates the corresponding cell-array update. -/
theorem applyTrace_project {n scratch : Nat} {start finish : TreeState T}
    (trace : Trace n scratch start finish) (slots : Slots T) :
    applyTrace trace (project scratch slots) =
      project scratch (RustDriftStackRun.applyTrace trace slots) := by
  induction trace generalizing slots with
  | done state => rfl
  | @step state next tree bounds rest ih =>
      let depth := stepDepth n scratch state tree bounds
      let collapsed := collapseTrees scratch depth state.stack state.prev
      change applyTrace rest
          (RustDriftParallelOps.push scratch (project scratch slots) collapsed depth) =
        project scratch
          (RustDriftStackRun.applyTrace rest (pushCell slots collapsed depth))
      rw [← RustDriftParallelOps.project_push]
      exact ih (pushCell slots collapsed depth)

/-- The accepted cell observations yield both initialized component reads. -/
theorem project_readTrace (scratch : Nat) (slots : Slots T)
    (incoming : RustDriftScheduler.Depth) :
    ∀ stack, RustDriftStackReplay.ReadTrace slots incoming stack →
      ReadTrace scratch (project scratch slots) incoming stack := by
  intro stack
  induction stack with
  | nil => intro _; exact True.intro
  | cons top rest ih =>
      cases rest with
      | nil => intro _; exact True.intro
      | cons next tail =>
          intro reads
          change slots[(next :: tail).length]? = some (some top) ∧
            (incoming ≤ top.desiredDepth →
              RustDriftStackReplay.ReadTrace slots incoming (next :: tail)) at reads
          refine ⟨?_, ?_, fun pop => ih (reads.2 pop)⟩
          · change (runSlots scratch slots)[(next :: tail).length]? =
              some (some (MergeTree.descriptor scratch top.tree))
            rw [runSlots, List.getElem?_map]
            exact congrArg
              (fun value : Option (Option (TreeCell T)) =>
                value.map (fun slot => slot.map (fun cell =>
                  MergeTree.descriptor scratch cell.tree)))
              reads.1
          · change (depthSlots slots)[(next :: tail).length]? =
              some (some top.desiredDepth)
            rw [depthSlots, List.getElem?_map]
            exact congrArg
              (fun value : Option (Option (TreeCell T)) =>
                value.map (fun slot => slot.map (fun cell => cell.desiredDepth)))
              reads.1

/-- Simulation transports the read contract through the entire trace. -/
theorem project_readThrough {n scratch : Nat} {start finish : TreeState T}
    (trace : Trace n scratch start finish) (slots : Slots T)
    (reads : RustDriftStackRun.ReadThrough trace slots) :
    ReadThrough trace (project scratch slots) := by
  induction trace generalizing slots with
  | done state => exact True.intro
  | @step state next tree bounds rest ih =>
      let depth := stepDepth n scratch state tree bounds
      let collapsed := collapseTrees scratch depth state.stack state.prev
      change RustDriftStackReplay.ReadTrace slots depth state.stack ∧
        RustDriftStackRun.ReadThrough rest (pushCell slots collapsed depth) at reads
      change ReadTrace scratch (project scratch slots) depth state.stack ∧
        ReadThrough rest
          (RustDriftParallelOps.push scratch (project scratch slots) collapsed depth)
      refine ⟨project_readTrace scratch slots depth state.stack reads.1, ?_⟩
      rw [← RustDriftParallelOps.project_push]
      exact ih (pushCell slots collapsed depth) reads.2

/-- Starting from initialized cells, the independently updated arrays have
valid reads throughout and preserve the final active-prefix representation. -/
theorem follow_trace {n scratch : Nat} {start finish : TreeState T}
    (trace : Trace n scratch start finish) (slots : Slots T)
    (valid : start.Valid scratch) (initialized : Initialized slots start.stack) :
    ReadThrough trace (project scratch slots) ∧
      ParallelInitialized scratch (applyTrace trace (project scratch slots)).1
        (applyTrace trace (project scratch slots)).2 finish.stack := by
  have accepted := RustDriftStackRun.follow_trace trace slots valid initialized
  refine ⟨project_readThrough trace slots accepted.1, ?_⟩
  simp only [applyTrace_project]
  exact RustDriftParallelStack.project_initialized scratch accepted.2

/-- The final collapse does not erase popped slots; the root push overwrites
only the next active index in each array. -/
def finishArrays (scratch : Nat) (arrays : Arrays) (state : TreeState T) : Arrays :=
  RustDriftParallelOps.push scratch arrays
    (collapseTrees scratch RustDriftScheduler.rootDepth state.stack state.prev)
    RustDriftScheduler.rootDepth

theorem finishArrays_project (scratch : Nat) (slots : Slots T) (state : TreeState T) :
    finishArrays scratch (project scratch slots) state =
      project scratch (pushCell slots
        (collapseTrees scratch RustDriftScheduler.rootDepth state.stack state.prev)
        RustDriftScheduler.rootDepth) := by
  exact (RustDriftParallelOps.project_push scratch slots
    (collapseTrees scratch RustDriftScheduler.rootDepth state.stack state.prev)
    RustDriftScheduler.rootDepth).symm

/-- Ordinary replay followed by the root push simulates the complete cell
storage execution, for any initial storage. -/
theorem complete_trace_project {n scratch : Nat} {start finish : TreeState T}
    (trace : Trace n scratch start finish) (slots : Slots T) :
    finishArrays scratch (applyTrace trace (project scratch slots)) finish =
      project scratch (pushCell (RustDriftStackRun.applyTrace trace slots)
        (collapseTrees scratch RustDriftScheduler.rootDepth finish.stack finish.prev)
        RustDriftScheduler.rootDepth) := by
  rw [applyTrace_project, finishArrays_project]

/-- The separate arrays start with exactly the same uninitialized capacity as
the accepted cell replay. -/
theorem empty_project (scratch : Nat) :
    RustDriftParallelOps.empty =
      project scratch (List.replicate 66 (none : Option (TreeCell T))) := by
  simpa using (RustDriftParallelOps.project_empty (T := T) scratch).symm

/-- Every ordinary source discovery read sees an initialized run/depth pair
in the separately updated arrays. -/
theorem discovery_readThrough (key : T → K) (smallElement eager : Bool)
    (entries : List T) (scratch : Nat) (fits : entries.length < scaleBase) :
    let discovery := discover key smallElement eager entries scratch fits initialTreeState entries
      (initial_head key entries scratch)
    ReadThrough discovery.trace RustDriftParallelOps.empty := by
  dsimp only
  rw [empty_project (T := T) scratch]
  exact (follow_trace _ _ (initialTreeState_valid scratch) initial_slots).1

/-- The final collapse reads the same initialized run/depth pairs left by the
last ordinary step; its observations are included in the replay contract. -/
theorem discovery_root_reads (key : T → K) (smallElement eager : Bool)
    (entries : List T) (scratch : Nat) (fits : entries.length < scaleBase)
    (positive : 0 < entries.length) :
    let discovery := discover key smallElement eager entries scratch fits initialTreeState entries
      (initial_head key entries scratch)
    ReadTrace scratch (applyTrace discovery.trace RustDriftParallelOps.empty)
      RustDriftScheduler.rootDepth discovery.finish.stack := by
  dsimp only
  rw [empty_project (T := T) scratch, applyTrace_project]
  exact project_readTrace scratch _ RustDriftScheduler.rootDepth _
    (RustDriftStackRun.discovery_and_root key smallElement eager entries scratch fits positive).2.1

/-- The actual separate-array replay has the same final root slot as Stage89,
and the entry output is the recursive quicksort entry proved in Stage84. -/
theorem final_root_replayed (key : T → K) (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (entries : List T) (positiveSize : 0 < elementBytes)
    (large : 20 < entries.length) (fits : entries.length < scaleBase)
    (heap : stackCapacity elementBytes < requested entries.length elementBytes →
      requested entries.length elementBytes ≤ heapCapacity) :
    let scratch := selected entries.length elementBytes heapCapacity
    let eager := decide (entries.length ≤ generalThreshold * 2)
    let discovery := discover key smallElement eager entries scratch fits initialTreeState entries
      (initial_head key entries scratch)
    let root := finalTree scratch discovery.finish
    let arrays := finishArrays scratch
      (applyTrace discovery.trace RustDriftParallelOps.empty) discovery.finish
    let slice := RustDriftRunWindow.collapsedOutput key scratch discovery.finish
      RustDriftScheduler.rootDepth
    arrays.1[1]? = some (some (MergeTree.descriptor scratch root)) ∧
      arrays.2[1]? = some (some RustDriftScheduler.rootDepth) ∧
      arrays.1.length = 66 ∧ arrays.2.length = 66 ∧
      RustQuickSortRecursiveEntry.recursiveNormalEntry key smallElement elementBytes
          heapCapacity entries fits =
        finalDispatch key (root.eval key scratch).sorted slice ∧
      StableContract key entries
        (RustQuickSortRecursiveEntry.recursiveNormalEntry key smallElement elementBytes
          heapCapacity entries fits) := by
  dsimp only
  simp only [empty_project (T := T) (selected entries.length elementBytes heapCapacity),
    complete_trace_project]
  have accepted := RustDriftParallelStack.final_root_parallel_slots key smallElement
    elementBytes heapCapacity entries positiveSize large fits heap
  dsimp only at accepted
  simp only [RustQuickSortRecursiveEntry.recursiveNormalEntry_eq_normalEntry key smallElement
    elementBytes heapCapacity entries fits heap]
  exact accepted

end RegexRel.RustDriftParallelReplay
