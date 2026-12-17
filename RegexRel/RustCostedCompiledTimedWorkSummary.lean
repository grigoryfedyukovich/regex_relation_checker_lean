module

public import RegexRel.RustCostedTimedPollGapWork
public import RegexRel.RustCostedCompiledArenaWorkspace

@[expose] public section

namespace RegexRel.RustCostedCompiledTimedWorkSummary

open RustAstAdapter (Expr)
open RustNfaArena (Nfa Resources edgeCount)
open RustNfaCompile (SourceAdmissible BuildEnvelope fromExpr from_expr_contract stateCost edgeCost)
open RustNfaMatch (Report run initial Trace)
open RustNfaLabelBudget (Covers from_expr_labels)
open RustSearchExpand (ObservationSupply)
open RustCostedTimedCompiledMatch (runCompiled run_compiled_match_exact admitted_timed_match_report_sound)
open RustCostedTimedPollGapWork (MeteredMoves timed_trace_meters_each_attempted_transition metered_moves_length)
open RustCostedWord (letterBudget)
open RustCostedCompiledMatching (row_lengths_fit_edge_budget)

private theorem sum_bounded_by_count (costs : List Nat) (bound : Nat)
    (each : ∀ cost ∈ costs, cost ≤ bound) : costs.sum ≤ costs.length * bound := by
  induction costs with
  | nil => simp
  | cons current rest ih =>
    have head := each current List.mem_cons_self
    have tail := ih (fun entry listed => each entry (List.mem_cons_of_mem _ listed))
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- Compilation's exact graph dimensions bound each transition charged
    by the timed matcher, including a transition refused at the state cap. -/
theorem compiled_timed_work_receipt (resources : Resources) (source : Expr)
    (admitted : SourceAdmissible resources.wordMax source) (envelope : BuildEnvelope resources [] source)
    (width : Nat) (labels : Covers width source) (cache deadline : Nat) (clock : ObservationSupply)
    (word : List Scalar) (report : Report)
    (observed : runCompiled resources source cache deadline clock word = some report) :
    ∃ (graph : Nfa) (start : List Nat) (costs : List Nat),
      fromExpr resources source = some graph ∧
      RustNfaStep.startSubset graph resources.stateSlots = some start ∧
      Trace graph resources.stateSlots cache deadline clock word (initial start) report ∧
      MeteredMoves graph resources.stateSlots word (initial start) report costs ∧
      costs.length = report.transitions ∧
      let budget := letterBudget (stateCost resources.wordMax source)
        (edgeCost resources.wordMax source) width (edgeCost resources.wordMax source)
      (∀ cost ∈ costs, cost ≤ budget) ∧ costs.sum ≤ word.length * budget := by
  have attempts := (admitted_timed_match_report_sound resources source admitted envelope
      cache deadline clock word report observed).2.2.2.1
  obtain ⟨graph,built,wf,states,edges,_⟩ := from_expr_contract resources source admitted envelope
  rw [run_compiled_match_exact,built,Option.bind_some] at observed
  obtain ⟨start,started,canonical,_⟩ := RustNfaStep.start_semantic wf resources.stateSlots wf.stateSlots
  have loopRan : RustNfaMatch.loop graph resources.stateSlots cache deadline clock word (initial start) =
      some report := by simpa [run,started] using observed
  have trace := (RustNfaMatch.loop_trace _ _ _ _ _ _ _ _).mp loopRan
  let maximum := edgeCount graph.states
  have limit := from_expr_labels width labels built
  obtain ⟨costs,metered,each⟩ :=
    timed_trace_meters_each_attempted_transition wf wf.stateSlots trace canonical maximum width maximum
      (fun row present => ⟨by have both := row_lengths_fit_edge_budget graph.states row present; omega,
        limit row present⟩)
      (fun row present => by have both := row_lengths_fit_edge_budget graph.states row present; omega)
  have count : costs.length = report.transitions := by
    have exact := metered_moves_length metered
    simpa [initial] using exact.symm
  have candidateSize := count.trans_le attempts
  refine ⟨graph,start,costs,built,started,trace,metered,count,?_⟩
  dsimp only
  have fixed : ∀ cost ∈ costs,
      cost ≤ letterBudget (stateCost resources.wordMax source)
        (edgeCost resources.wordMax source) width (edgeCost resources.wordMax source) := by
    simpa [maximum,states,edges] using each
  exact ⟨fixed,(sum_bounded_by_count costs _ fixed).trans (Nat.mul_le_mul_right _ candidateSize)⟩

end RegexRel.RustCostedCompiledTimedWorkSummary
