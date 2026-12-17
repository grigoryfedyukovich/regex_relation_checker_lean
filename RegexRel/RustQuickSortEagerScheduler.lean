module

public import RegexRel.RustQuickSortRecursiveResourceEnvelope

@[expose] public section

/-!
# Exact eager-fallback driftsort scheduler

Stage49 proved the `limit == 0` quicksort fallback with a schedule-independent
semantic eager collapse.  By Stage53-55 the repository also contains the exact
source driftsort/powersort discovery loop, desired-depth stack schedule, final
root collapse, and stable list semantics.

This stage connects those two developments for the general/`Freeze` quicksort
path actually used by the stable entry.  `exactEagerDiscovery` runs the accepted
source driver with `eager = true` on the fallback slice itself, so every run
boundary, desired depth, stack collapse, and final tree is the exact scheduler
already proved for driftsort.  The resulting value model is proved to satisfy
the complete stable contract and, by Stage81 stable-output uniqueness, to equal
Stage49's schedule-independent `generalFallbackModel` for every semantic
`minimum` parameter.

Consequently the zero-budget branch of Stage82's recursive general quicksort
can be rewritten to this exact scheduled eager execution without changing its
output.  The old semantic fallback remains useful as a compact proof model, but
it is no longer a scheduler gap on the successful source path.
-/

namespace RegexRel.RustQuickSortEagerScheduler

open RustDriftDriver RustDriftDiscovery RustDriftRoot RustDriftOuter
open RustStableSmallSort
open RustQuickSortRecursiveCanonical

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

/-- Exact source driftsort discovery used by the eager quicksort fallback.  The
whole length is the fallback slice length itself, so `createRunTree` uses the
source `minGoodRunLen entries.length` policy and every desired depth comes from
the already-verified source coordinate calculation. -/
def exactEagerDiscovery (key : T → K) (smallElement : Bool)
    (scratchLength : Nat) (entries : List T)
    (fits : entries.length < scaleBase) :
    Discovery key entries scratchLength (initialTreeState (T := T)) :=
  discover key smallElement true entries scratchLength fits
    (initialTreeState (T := T)) entries
    (initial_head key entries scratchLength)

/-- The eager fallback therefore carries the exact Stage53 driver trace from
initial state through the source powersort scheduler. -/
def exactEagerDiscovery_trace (key : T → K) (smallElement : Bool)
    (scratchLength : Nat) (entries : List T)
    (fits : entries.length < scaleBase) :
    Trace entries.length scratchLength (initialTreeState (T := T))
      (exactEagerDiscovery key smallElement scratchLength entries fits).finish :=
  (exactEagerDiscovery key smallElement scratchLength entries fits).trace

/-- Exact discovery consumes the entire fallback slice. -/
theorem exactEagerDiscovery_complete_source (key : T → K) (smallElement : Bool)
    (scratchLength : Nat) (entries : List T)
    (fits : entries.length < scaleBase) :
    (exactEagerDiscovery key smallElement scratchLength entries fits).finish.source = entries :=
  (exactEagerDiscovery key smallElement scratchLength entries fits).complete_source

/-- On every nonempty fallback slice, the final root tree selected by the exact
zero-depth collapse represents precisely the original fallback slice. -/
theorem exactEagerFinalTree_source (key : T → K) (smallElement : Bool)
    (scratchLength : Nat) (entries : List T)
    (fits : entries.length < scaleBase) (positive : 0 < entries.length) :
    (finalTree scratchLength
      (exactEagerDiscovery key smallElement scratchLength entries fits).finish).source = entries := by
  let result := exactEagerDiscovery key smallElement scratchLength entries fits
  obtain ⟨rest, depth, hsentinel⟩ := result.final_sentinel positive
  exact (finalTree_source scratchLength result.finish rest depth hsentinel).trans
    result.complete_source

/-- Value result of the exact eager powersort/driftsort fallback schedule. -/
def exactEagerFallbackModel (key : T → K) (smallElement : Bool)
    (scratchLength : Nat) (entries : List T)
    (fits : entries.length < scaleBase) : List T :=
  driftTreeModel key scratchLength
    (finalTree scratchLength
      (exactEagerDiscovery key smallElement scratchLength entries fits).finish)

/-- For a genuine quicksort fallback slice (hence length at least two), the
explicit exact-fallback model is definitionally the eager specialization of the
accepted full source driftsort model. -/
theorem exactEagerFallbackModel_eq_sortModel (key : T → K) (smallElement : Bool)
    (scratchLength : Nat) (entries : List T)
    (fits : entries.length < scaleBase) (large : 1 < entries.length) :
    exactEagerFallbackModel key smallElement scratchLength entries fits =
      RustDriftDiscovery.sortModel key smallElement true entries scratchLength fits := by
  have hshort : ¬ entries.length < 2 := by omega
  simp only [exactEagerFallbackModel, exactEagerDiscovery,
    RustDriftDiscovery.sortModel, if_neg hshort]

/-- The exact eager scheduler has the complete stable sorting contract under the
same shorter-half workspace premise used by the accepted driftsort driver. -/
theorem exactEagerFallbackModel_contract (key : T → K) (smallElement : Bool)
    (scratchLength : Nat) (entries : List T)
    (fits : entries.length < scaleBase) (large : 1 < entries.length)
    (space : entries.length - entries.length / 2 ≤ scratchLength) :
    StableContract key entries
      (exactEagerFallbackModel key smallElement scratchLength entries fits) := by
  rw [exactEagerFallbackModel_eq_sortModel key smallElement scratchLength entries fits large]
  exact RustDriftDiscovery.sortModel_contract key smallElement true entries
    scratchLength fits space

/-- Stage49's schedule-independent eager fallback and the exact source scheduler
compute exactly the same stable output.  In particular the old semantic
`minimum` parameter does not affect the source result. -/
theorem exactEagerFallbackModel_eq_generalFallbackModel (key : T → K)
    (smallElement : Bool) (minimum scratchLength : Nat) (entries : List T)
    (fits : entries.length < scaleBase) (large : 1 < entries.length)
    (space : entries.length - entries.length / 2 ≤ scratchLength) :
    exactEagerFallbackModel key smallElement scratchLength entries fits =
      RustQuickSortFallback.generalFallbackModel key smallElement minimum entries := by
  exact stableContract_output_unique key entries
    (exactEagerFallbackModel key smallElement scratchLength entries fits)
    (RustQuickSortFallback.generalFallbackModel key smallElement minimum entries)
    (exactEagerFallbackModel_contract key smallElement scratchLength entries fits large space)
    (RustQuickSortFallback.generalFallbackModel_contract key smallElement minimum entries)

/-- Exact source interpretation of the general/`Freeze` `limit == 0` exit:
control chooses fallback, the exact eager powersort schedule equals the accepted
Stage49 semantic fallback, and that scheduled result satisfies the full stable
contract. -/
theorem quicksort_general_fallback_exit_exact (key : T → K) (smallElement : Bool)
    (minimum scratchLength : Nat) (ancestor : Option T) (pivot : T)
    (front back : List T)
    (large : RustStableSmallSort.generalThreshold <
      (RustQuickSortControl.represented front pivot back).length)
    (fits : (RustQuickSortControl.represented front pivot back).length < scaleBase)
    (space : (RustQuickSortControl.represented front pivot back).length -
        (RustQuickSortControl.represented front pivot back).length / 2 ≤ scratchLength) :
    RustQuickSortControl.control RustStableSmallSort.generalThreshold scratchLength 0
        (RustInsertionSort.keyLess key) ancestor pivot front back = .fallback ∧
      exactEagerFallbackModel key smallElement scratchLength
          (RustQuickSortControl.represented front pivot back) fits =
        RustQuickSortFallback.generalFallbackModel key smallElement minimum
          (RustQuickSortControl.represented front pivot back) ∧
      StableContract key (RustQuickSortControl.represented front pivot back)
        (exactEagerFallbackModel key smallElement scratchLength
          (RustQuickSortControl.represented front pivot back) fits) := by
  have positive : 1 < (RustQuickSortControl.represented front pivot back).length := by
    have threshold : 1 < RustStableSmallSort.generalThreshold := by
      simp [RustStableSmallSort.generalThreshold]
    omega
  refine ⟨?_, ?_, ?_⟩
  · exact RustQuickSortControl.control_fallback RustStableSmallSort.generalThreshold
      scratchLength (RustInsertionSort.keyLess key) ancestor pivot front back (by
        simpa [RustQuickSortControl.represented_length] using large)
  · exact exactEagerFallbackModel_eq_generalFallbackModel key smallElement minimum
      scratchLength (RustQuickSortControl.represented front pivot back) fits positive space
  · exact exactEagerFallbackModel_contract key smallElement scratchLength
      (RustQuickSortControl.represented front pivot back) fits positive space

/-- The exhausted-budget branch of the Stage82 recursive general evaluator is
therefore exactly the source-scheduled eager driftsort fallback on every large,
source-admitted state. -/
theorem generalEvalAux_zero_large_eq_exactEagerFallback (key : T → K)
    (smallElement : Bool) (policy : RustQuickSortRecursiveEval.PivotRefPolicy T)
    (minimum scratchLength : Nat) (ancestor : Option T) (entries : List T)
    (large : RustStableSmallSort.generalThreshold < entries.length)
    (fits : entries.length < scaleBase)
    (space : entries.length - entries.length / 2 ≤ scratchLength) :
    RustQuickSortRecursiveGeneral.generalEvalAux key smallElement policy minimum
        scratchLength 0 ancestor entries =
      exactEagerFallbackModel key smallElement scratchLength entries fits := by
  rw [RustQuickSortRecursiveGeneral.generalEvalAux]
  simp only [if_neg (Nat.not_le.mpr large)]
  symm
  exact exactEagerFallbackModel_eq_generalFallbackModel key smallElement minimum
    scratchLength entries fits (by
      have threshold : 1 < RustStableSmallSort.generalThreshold := by
        simp [RustStableSmallSort.generalThreshold]
      omega) space

end RegexRel.RustQuickSortEagerScheduler
