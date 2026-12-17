module

public import RegexRel.RustCostedTimedTransitionWorkspace

@[expose] public section

namespace RegexRel.RustCostedCompiledArenaWorkspace

open RustAstAdapter (Expr)
open RustNfaArena (Nfa Resources edgeCount)
open RustNfaCompile (SourceAdmissible BuildEnvelope fromExpr from_expr_contract stateCost edgeCost)
open RustNfaLabelBudget (Covers from_expr_labels arena_intervals)
open RustNfaMatch (initial run Report Trace)
open RustSearchExpand (ObservationSupply)
open RustCostedTimedCompiledMatch (runCompiled run_compiled_match_exact)
open RustCostedTimedMatchStorage (positionCells)
open RustCostedClosureScratchStorage (scratchCells)
open RustCostedTimedTransitionWorkspace (transitionWorkspaceBudget timed_trace_transition_workspace_bounded)

def arenaCells (graph : Nfa) : Nat :=
  graph.states.length + edgeCount graph.states +
    2 * RustNfaOutgoing.intervals (RustNfaOutgoing.labels graph.states)

def compiledArenaWorkspaceBudget (states edges width capacity cache : Nat) : Nat :=
  states + edges + 2*(width*edges) + transitionWorkspaceBudget states capacity cache

theorem compiled_arena_cells_bounded (resources : Resources) (source : Expr)
    (admitted : SourceAdmissible resources.wordMax source) (envelope : BuildEnvelope resources [] source)
    (width : Nat) (labels : Covers width source) (graph : Nfa)
    (built : fromExpr resources source = some graph) :
    arenaCells graph ≤ stateCost resources.wordMax source + edgeCost resources.wordMax source +
      2*(width*edgeCost resources.wordMax source) := by
  obtain ⟨expected,exact,_,states,edges,_⟩ := from_expr_contract resources source admitted envelope
  have same : expected = graph := Option.some.inj (exact.symm.trans built)
  subst expected
  have intervals := arena_intervals width graph.states (from_expr_labels width labels built)
  rw [edges] at intervals
  unfold arenaCells
  rw [states,edges]
  omega

theorem admitted_compiled_trace_arena_and_workspace_bound (resources : Resources) (source : Expr)
    (admitted : SourceAdmissible resources.wordMax source) (envelope : BuildEnvelope resources [] source)
    (width : Nat) (labels : Covers width source) (cache deadline : Nat)
    (clock : ObservationSupply) (consumed remaining : List Scalar) (report : Report)
    (observed : runCompiled resources source cache deadline clock (consumed++remaining) = some report)
    (within : consumed.length ≤ report.position.cursor) :
    ∃ (graph : Nfa) (reached : RustNfaMatch.Position),
      fromExpr resources source = some graph ∧
      Trace graph resources.stateSlots cache deadline clock remaining reached report ∧
      ∀ scalar key seeds seeded closed,
        RustNfaStep.step graph resources.stateSlots reached.subset scalar = some key →
        RustNfaStep.targets graph resources.stateSlots scalar reached.subset = some seeds →
        RustNfaClosure.scan resources.stateSlots seeds (RustNfaClosure.initial graph.states.length) = some seeded →
        RustNfaClosure.drain graph resources.stateSlots graph.states.length seeded = some closed →
        arenaCells graph + (positionCells reached + key.length + (seeds.length + scratchCells closed)) ≤
          compiledArenaWorkspaceBudget (stateCost resources.wordMax source)
            (edgeCost resources.wordMax source) width resources.stateSlots cache := by
  obtain ⟨graph,built,wf,states,_,_⟩ := from_expr_contract resources source admitted envelope
  rw [run_compiled_match_exact,built,Option.bind_some] at observed
  obtain ⟨start,started,_,_⟩ := RustNfaStep.start_semantic wf resources.stateSlots wf.stateSlots
  have ran : RustNfaMatch.loop graph resources.stateSlots cache deadline clock (consumed++remaining)
      (initial start) = some report := by simpa [run,started] using observed
  have trace := (RustNfaMatch.loop_trace _ _ _ _ _ _ _ _).mp ran
  obtain ⟨reached,continuation,workspace⟩ :=
    timed_trace_transition_workspace_bounded wf wf.stateSlots started consumed remaining trace within
  have arena := compiled_arena_cells_bounded resources source admitted envelope width labels graph built
  refine ⟨graph,reached,built,continuation,?_⟩
  intro scalar key seeds seeded closed stepped targets scanned drained
  have peak := (workspace scalar key seeds seeded closed stepped targets scanned drained).2
  rw [states] at peak
  exact Nat.add_le_add arena peak

end RegexRel.RustCostedCompiledArenaWorkspace
