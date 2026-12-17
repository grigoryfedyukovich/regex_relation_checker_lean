module

public import RegexRel.RustQuickSortRecursiveCallers
public import RegexRel.RustStableEntryReplay

@[expose] public section

/-!
# Recursive quicksort through the complete stable entry

Stage83 replaces every successful conditional quicksort call in the outer
merge tree and the final unsorted-root dispatch by the Stage82 general/`Freeze`
recursive evaluator.  This stage consumes those caller equalities at the
ordinary stable-sort entry.

`recursiveSortModel` mirrors the Stage55 source-level driftsort model but
executes the Stage83 recursive merge-tree model.  `recursiveNormalEntry` then
mirrors the Stage62 ordinary entry: length-zero/one inputs return directly,
lengths through twenty use insertion sort, and larger inputs execute the
recursive driftsort model with the entry-selected scratch capacity.

Under the same successful heap/workspace premise already used by `normalEntry`,
the recursive entry is extensionally equal to the accepted canonical entry and
therefore inherits its complete stable contract.  The proof also exposes the
exact discovered root tree, its `CallsFit` invariant, the final whole-run fit,
and the 48-slot general-small-sort minimum.  No earlier specification function
is redefined, so the refinement remains downstream and import-cycle free.
-/

namespace RegexRel.RustQuickSortRecursiveEntry

open RustDriftDriver RustDriftDiscovery RustDriftRoot RustDriftOuter
open RustDriftWholeWorkspace RustDriftQuicksortWorkspace
open RustStableEntryWorkspace RustStableSmallSort
open RustQuickSortRecursiveCallers

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

/-- Source-level driftsort value model with Stage83 recursive quicksort at every
conditional logical-merge call and at the final unsorted root.  The eager
fallback minimum is fixed to the enclosing input's source run minimum; Stage82
proves the resulting stable output is independent of this semantic choice. -/
noncomputable def recursiveSortModel (key : T → K) (smallElement eager : Bool)
    (entries : List T) (scratchLength : Nat)
    (hfit : entries.length < scaleBase) : List T :=
  if entries.length < 2 then entries
  else
    let result := discover key smallElement eager entries scratchLength hfit
      initialTreeState entries (initial_head key entries scratchLength)
    recursiveDriftTreeModel key smallElement (minGoodRunLen entries.length)
      scratchLength (finalTree scratchLength result.finish)

/-- The recursive outer-driver model is exactly the accepted Stage55 model
whenever the source merge workspace and general recursive-small-sort workspace
are available. -/
theorem recursiveSortModel_eq_sortModel (key : T → K) (smallElement eager : Bool)
    (entries : List T) (scratchLength : Nat)
    (hfit : entries.length < scaleBase)
    (hspace : entries.length - entries.length / 2 ≤ scratchLength)
    (hscratch : generalScratchLength ≤ scratchLength) :
    recursiveSortModel key smallElement eager entries scratchLength hfit =
      RustDriftDiscovery.sortModel key smallElement eager entries scratchLength hfit := by
  unfold recursiveSortModel RustDriftDiscovery.sortModel
  split
  · rfl
  · rename_i hlong
    let result := discover key smallElement eager entries scratchLength hfit
      initialTreeState entries (initial_head key entries scratchLength)
    have calls := RustDriftWholeWorkspace.whole_workspace key smallElement eager
      entries scratchLength hfit hspace
    change recursiveDriftTreeModel key smallElement (minGoodRunLen entries.length)
        scratchLength (finalTree scratchLength result.finish) =
      driftTreeModel key scratchLength (finalTree scratchLength result.finish)
    exact recursiveDriftTreeModel_eq key smallElement (minGoodRunLen entries.length)
      scratchLength (finalTree scratchLength result.finish) hscratch calls.1 calls.2

/-- Ordinary stable-sort entry with the recursive Stage83 caller model on the
large-input branch. -/
noncomputable def recursiveNormalEntry (key : T → K) (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (entries : List T)
    (fits : entries.length < scaleBase) : List T :=
  if entries.length < 2 then entries
  else if entries.length ≤ 20 then RustInsertionSort.run (RustInsertionSort.keyLess key) entries
  else
    recursiveSortModel key smallElement
      (decide (entries.length ≤ generalThreshold * 2)) entries
      (selected entries.length elementBytes heapCapacity) fits

/-- On the source large-input branch the recursive entry exposes the exact
recursive driftsort value model selected by the entry. -/
theorem recursiveNormalEntry_large (key : T → K) (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (entries : List T)
    (fits : entries.length < scaleBase) (large : 20 < entries.length) :
    recursiveNormalEntry key smallElement elementBytes heapCapacity entries fits =
      recursiveSortModel key smallElement
        (decide (entries.length ≤ generalThreshold * 2)) entries
        (selected entries.length elementBytes heapCapacity) fits := by
  have hshort : ¬ entries.length < 2 := by omega
  have hsmall : ¬ entries.length ≤ 20 := by omega
  simp [recursiveNormalEntry, hshort, hsmall]

/-- The complete recursive entry is extensionally the accepted Stage62 entry
under exactly the existing successful heap-capacity premise. -/
theorem recursiveNormalEntry_eq_normalEntry (key : T → K) (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (entries : List T)
    (fits : entries.length < scaleBase)
    (heap : stackCapacity elementBytes < requested entries.length elementBytes →
      requested entries.length elementBytes ≤ heapCapacity) :
    recursiveNormalEntry key smallElement elementBytes heapCapacity entries fits =
      normalEntry key smallElement elementBytes heapCapacity entries fits := by
  by_cases hshort : entries.length < 2
  · simp [recursiveNormalEntry, normalEntry, hshort]
  · by_cases hsmall : entries.length ≤ 20
    · simp [recursiveNormalEntry, normalEntry, hshort, hsmall]
    · have workspace := selected_covers_drift entries.length elementBytes heapCapacity heap
      have hspace : entries.length - entries.length / 2 ≤
          selected entries.length elementBytes heapCapacity :=
        le_trans (Nat.le_max_left _ _) workspace
      have hscratch : generalScratchLength ≤
          selected entries.length elementBytes heapCapacity :=
        le_trans (Nat.le_max_right _ _) workspace
      simp only [recursiveNormalEntry, normalEntry, if_neg hshort, if_neg hsmall]
      exact recursiveSortModel_eq_sortModel key smallElement
        (decide (entries.length ≤ generalThreshold * 2)) entries
        (selected entries.length elementBytes heapCapacity) fits hspace hscratch

/-- The full stable-sorting contract transfers directly to the recursively
implemented ordinary entry. -/
theorem recursiveNormalEntry_contract (key : T → K) (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (entries : List T)
    (fits : entries.length < scaleBase)
    (heap : stackCapacity elementBytes < requested entries.length elementBytes →
      requested entries.length elementBytes ≤ heapCapacity) :
    StableContract key entries
      (recursiveNormalEntry key smallElement elementBytes heapCapacity entries fits) := by
  rw [recursiveNormalEntry_eq_normalEntry key smallElement elementBytes heapCapacity
    entries fits heap]
  exact normalEntry_contract key smallElement elementBytes heapCapacity entries fits heap

/-- Complete large-entry decomposition for the recursive caller model.  Besides
identifying the exact recursive root computation, retain the same caller-fit,
final-fit and 48-slot facts used to justify every replacement in Stage83. -/
theorem complete_recursive_entry (key : T → K) (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (entries : List T) (_positiveSize : 0 < elementBytes)
    (large : 20 < entries.length) (fits : entries.length < scaleBase)
    (heap : stackCapacity elementBytes < requested entries.length elementBytes →
      requested entries.length elementBytes ≤ heapCapacity) :
    let scratch := selected entries.length elementBytes heapCapacity
    let eager := decide (entries.length ≤ generalThreshold * 2)
    let result := discover key smallElement eager entries scratch fits initialTreeState entries
      (initial_head key entries scratch)
    let root := finalTree scratch result.finish
    recursiveNormalEntry key smallElement elementBytes heapCapacity entries fits =
        recursiveDriftTreeModel key smallElement (minGoodRunLen entries.length) scratch root ∧
      StableContract key entries
        (recursiveNormalEntry key smallElement elementBytes heapCapacity entries fits) ∧
      CallsFit key scratch root ∧
      ((root.eval key scratch).sorted = false →
        (root.eval key scratch).output.length ≤ scratch) ∧
      generalScratchLength ≤ scratch := by
  dsimp only
  let scratch := selected entries.length elementBytes heapCapacity
  let eager := decide (entries.length ≤ generalThreshold * 2)
  let result := discover key smallElement eager entries scratch fits initialTreeState entries
    (initial_head key entries scratch)
  let root := finalTree scratch result.finish
  have workspace := selected_covers_drift entries.length elementBytes heapCapacity heap
  have half : entries.length - entries.length / 2 ≤ scratch :=
    le_trans (Nat.le_max_left _ _) workspace
  have small : generalScratchLength ≤ scratch :=
    le_trans (Nat.le_max_right _ _) workspace
  have calls := RustDriftWholeWorkspace.whole_workspace key smallElement eager
    entries scratch fits half
  have hshort : ¬ entries.length < 2 := by omega
  have entry : recursiveNormalEntry key smallElement elementBytes heapCapacity entries fits =
      recursiveDriftTreeModel key smallElement (minGoodRunLen entries.length) scratch root := by
    rw [recursiveNormalEntry_large key smallElement elementBytes heapCapacity entries fits large]
    dsimp [scratch, eager, result, root]
    unfold recursiveSortModel
    split
    · contradiction
    · rfl
  exact ⟨entry,
    recursiveNormalEntry_contract key smallElement elementBytes heapCapacity entries fits heap,
    calls.1, calls.2, small⟩

end RegexRel.RustQuickSortRecursiveEntry
