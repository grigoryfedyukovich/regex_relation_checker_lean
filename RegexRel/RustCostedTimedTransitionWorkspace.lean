module

public import RegexRel.RustCostedTransitionSeedStorage

@[expose] public section

namespace RegexRel.RustCostedTimedTransitionWorkspace

open RustNfaArena (NfaWF)
open RustNfaMatch (Position Trace initial)
open RustNfaClosure (Worklist scan drain)
open RustCostedTimedMatchStorage (positionCells matchReportCellBudget)
open RustCostedClosureScratchStorage (scratchCells)
open RustCostedTimedMatchLivePrefix
open RustCostedLiveTracePrefixSplit (trace_has_live_position_after_consumed_prefix)
open RustCostedTransitionSeedStorage (seed_and_closure_scratch_bounded)

def transitionWorkspaceBudget (states capacity cache : Nat) : Nat :=
  matchReportCellBudget states cache + (2*states+capacity)

/-- The visited-position cache, next key, retained direct targets, marks,
    and pending stack fit one conservative logical cell budget during an
    attempted scalar move from any consumed prefix of the exact run. -/
theorem timed_trace_transition_workspace_bounded {resources graph capacity cache deadline clock start report}
    (wf : NfaWF resources graph) (fit : graph.states.length ≤ capacity)
    (started : RustNfaStep.startSubset graph capacity = some start)
    (consumed remaining : List Scalar)
    (observed : Trace graph capacity cache deadline clock (consumed ++ remaining) (initial start) report)
    (within : consumed.length ≤ report.position.cursor) :
    ∃ reached, Trace graph capacity cache deadline clock remaining reached report ∧
      ∀ (scalar : Scalar) (key seeds : List Nat) (seeded closed : Worklist),
        RustNfaStep.step graph capacity reached.subset scalar = some key →
        RustNfaStep.targets graph capacity scalar reached.subset = some seeds →
        scan capacity seeds (RustNfaClosure.initial graph.states.length) = some seeded →
        drain graph capacity graph.states.length seeded = some closed →
        positionCells reached + key.length + (seeds.length + scratchCells seeded) ≤
          transitionWorkspaceBudget graph.states.length capacity cache ∧
        positionCells reached + key.length + (seeds.length + scratchCells closed) ≤
          transitionWorkspaceBudget graph.states.length capacity cache := by
  obtain ⟨reached,live,rest⟩ :=
    trace_has_live_position_after_consumed_prefix consumed remaining observed (by simpa [initial] using within)
  obtain ⟨seed,exact,canonical,_⟩ := RustNfaStep.start_semantic wf capacity fit
  have startCanonical : RustNfaSubset.Canonical graph.states.length start :=
    (Option.some.inj (exact.symm.trans started)) ▸ canonical
  have position := live_prefix_positions_bounded wf fit startCanonical live
  refine ⟨reached,rest,?_⟩
  intro scalar key seeds seeded closed step targets admitted expanded
  have reportBound := live_prefix_with_pending_key_bounded wf fit started live step
  obtain ⟨seededBound,closedBound⟩ :=
    seed_and_closure_scratch_bounded wf capacity fit scalar reached.subset seeds position.active targets admitted expanded
  exact ⟨Nat.add_le_add reportBound seededBound,Nat.add_le_add reportBound closedBound⟩

end RegexRel.RustCostedTimedTransitionWorkspace
