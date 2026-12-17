module

public import RegexRel.RustCostedCompiledTimedWorkSummary

@[expose] public section

namespace RegexRel.RustCostedTimedWorkWithInitialClosure

open RustAstAdapter (Expr)
open RustNfaArena (Nfa Resources edgeCount)
open RustNfaCompile (SourceAdmissible BuildEnvelope fromExpr from_expr_contract stateCost edgeCost)
open RustNfaMatch (Report initial Trace)
open RustNfaLabelBudget (Covers)
open RustNfaStep (startSubset)
open RustSearchExpand (ObservationSupply)
open RustCostedTimedCompiledMatch (runCompiled)
open RustCostedTimedPollGapWork (MeteredMoves)
open RustCostedWord (startCost admitted_start_cost_bound letterBudget)
open RustCostedCompiledMatching (row_lengths_fit_edge_budget)
open RustCostedCompiledTimedWorkSummary (compiled_timed_work_receipt)

def setupBudget (states edges : Nat) : Nat :=
  2*states+2+states*(2+edges)

/-- The initial epsilon closure is charged even when the clock declines
    the first attempted letter. The same costed closure returns the start
    subset supplied to the timed execution. -/
theorem compiled_timed_work_with_initial_closure (resources : Resources) (source : Expr)
    (admitted : SourceAdmissible resources.wordMax source) (envelope : BuildEnvelope resources [] source)
    (width : Nat) (labels : Covers width source) (cache deadline : Nat) (clock : ObservationSupply)
    (word : List Scalar) (report : Report)
    (observed : runCompiled resources source cache deadline clock word = some report) :
    ∃ (graph : Nfa) (start : List Nat) (costs : List Nat),
      fromExpr resources source = some graph ∧
      (startCost graph resources.stateSlots).result = some start ∧
      Trace graph resources.stateSlots cache deadline clock word (initial start) report ∧
      MeteredMoves graph resources.stateSlots word (initial start) report costs ∧
      costs.length = report.transitions ∧
      let states := stateCost resources.wordMax source
      let edges := edgeCost resources.wordMax source
      (startCost graph resources.stateSlots).work + costs.sum ≤
        setupBudget states edges + word.length*letterBudget states edges width edges := by
  obtain ⟨graph,start,costs,compiled,started,trace,moves,count,_,matchingBudget⟩ :=
    compiled_timed_work_receipt resources source admitted envelope width labels cache deadline clock word report observed
  obtain ⟨builtGraph,built,wf,states,edges,_⟩ := from_expr_contract resources source admitted envelope
  have same : graph = builtGraph := Option.some.inj (compiled.symm.trans built)
  subst builtGraph
  have epsilonLimit : ∀ row ∈ graph.states, row.epsilon.length ≤ edgeCount graph.states := by
    intro row present
    have both := row_lengths_fit_edge_budget graph.states row present
    omega
  obtain ⟨exactStart,budget⟩ :=
    admitted_start_cost_bound wf resources.stateSlots (edgeCount graph.states) wf.stateSlots epsilonLimit
  have fixed : (startCost graph resources.stateSlots).work ≤
      setupBudget (stateCost resources.wordMax source) (edgeCost resources.wordMax source) := by
    simpa only [setupBudget,states,edges] using budget
  exact ⟨graph,start,costs,compiled,exactStart.trans started,trace,moves,count,Nat.add_le_add fixed matchingBudget⟩

end RegexRel.RustCostedTimedWorkWithInitialClosure
