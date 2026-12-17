module

public import RegexRel.RustCostedTimedWorkWithInitialClosure
public import RegexRel.RustBinarySearchOrder

@[expose] public section

namespace RegexRel.RustCostedTimedAcceptanceProbes

open RustAstAdapter (Expr)
open RustNfaArena (Nfa Resources)
open RustNfaCompile (SourceAdmissible BuildEnvelope fromExpr from_expr_contract stateCost edgeCost)
open RustNfaMatch (Report initial Trace)
open RustNfaLabelBudget (Covers)
open RustSearchExpand (ObservationSupply)
open RustCostedTimedCompiledMatch (runCompiled admitted_timed_match_report_sound)
open RustCostedTimedPollGapWork (MeteredMoves)
open RustCostedWord (startCost admitted_start_cost_bound letterBudget)
open RustCostedTimedWorkWithInitialClosure (setupBudget compiled_timed_work_with_initial_closure)
open RustCostedCompileAndMatch (compileCost compileBudget compile_cost_contract)

def terminalProbes (graph : Nfa) (report : Report) : List Nat :=
  match report.stop with
  | .decided _ =>
    let subset := report.position.subset
    RustBinarySearch.searchProbes (RustBinarySearchOrder.comparator subset graph.accept) subset.length
  | .timeout | .stateLimit _ => []

/-- A final acceptance test has exactly the binary-search probe trace on
    its canonical subset. Early reports perform no final acceptance test. -/
theorem terminal_probes_stay_in_final_position {resources graph slots cap deadline clock word position report}
    (wellFormed : RustNfaArena.NfaWF resources graph) (space : graph.states.length ≤ slots)
    (trace : Trace graph slots cap deadline clock word position report)
    (ready : RustNfaSubset.Canonical graph.states.length position.subset) :
    (terminalProbes graph report).length ≤ graph.states.length ∧
    ∀ probe ∈ terminalProbes graph report, probe < report.position.subset.length := by
  have canonical := (RustNfaMatch.trace_applied_prefix wellFormed space trace ready).1
  have within := RustCostedTimedMatchStorage.canonical_key_length_le _ _ canonical
  cases outcome : report.stop with
  | timeout => simp [terminalProbes,outcome]
  | stateLimit _ => simp [terminalProbes,outcome]
  | decided _ =>
    unfold terminalProbes
    rw [outcome]
    exact ⟨(RustBinarySearch.searchProbes_length _ _).le.trans
      ((RustBinarySearch.comparisonCount_le_length _).trans within),
      fun _ present => RustBinarySearch.mem_searchProbes_lt _ _ _ present⟩

/-- Count the compiler's metered work, initial closure, timed scalar
    transitions, observation polls, and terminal acceptance comparisons.
    Each component charges its own work unit. -/
theorem compiled_timed_report_work_including_final_probes (resources : Resources) (source : Expr)
    (admitted : SourceAdmissible resources.wordMax source) (envelope : BuildEnvelope resources [] source)
    (width : Nat) (labels : Covers width source) (cache deadline : Nat) (clock : ObservationSupply)
    (word : List Scalar) (report : Report)
    (observed : runCompiled resources source cache deadline clock word = some report) :
    ∃ (graph : Nfa) (start : List Nat) (costs : List Nat),
      (compileCost resources source).result = some graph ∧
      (startCost graph resources.stateSlots).result = some start ∧
      Trace graph resources.stateSlots cache deadline clock word (initial start) report ∧
      MeteredMoves graph resources.stateSlots word (initial start) report costs ∧
      costs.length = report.transitions ∧
      let states := stateCost resources.wordMax source
      let edges := edgeCost resources.wordMax source
      (compileCost resources source).work + ((startCost graph resources.stateSlots).work + costs.sum) +
          report.polls + (terminalProbes graph report).length ≤
        compileBudget resources source + (setupBudget states edges +
          word.length*letterBudget states edges width edges) + word.length + states := by
  obtain ⟨graph,start,costs,compiled,started,trace,moves,count,work⟩ :=
    compiled_timed_work_with_initial_closure resources source admitted envelope width labels cache deadline clock word report observed
  obtain ⟨actual,built,wf,states,edges,_⟩ := from_expr_contract resources source admitted envelope
  have same : graph = actual := Option.some.inj (compiled.symm.trans built)
  subst actual
  obtain ⟨began,begins,canonical,_⟩ := RustNfaStep.start_semantic wf resources.stateSlots wf.stateSlots
  have exactStart : RustNfaStep.startSubset graph resources.stateSlots = some start := by
    have limits : ∀ row ∈ graph.states, row.epsilon.length ≤ RustNfaArena.edgeCount graph.states := by
      intro row listed
      have size := RustCostedCompiledMatching.row_lengths_fit_edge_budget graph.states row listed
      omega
    exact (admitted_start_cost_bound wf resources.stateSlots _ wf.stateSlots limits).1.symm.trans started
  have sameStart := Option.some.inj (begins.symm.trans exactStart)
  have startCanonical : RustNfaSubset.Canonical graph.states.length (initial start).subset :=
    sameStart ▸ canonical
  have probeBound := (terminal_probes_stay_in_final_position wf wf.stateSlots trace startCanonical).1
  have polls := (admitted_timed_match_report_sound resources source admitted envelope
    cache deadline clock word report observed).2.2.1
  obtain ⟨compileResult,compileWork⟩ := compile_cost_contract resources source
  rw [states] at probeBound
  exact ⟨graph,start,costs,compileResult.trans compiled,started,trace,moves,count,
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add compileWork work) polls) probeBound⟩

end RegexRel.RustCostedTimedAcceptanceProbes
