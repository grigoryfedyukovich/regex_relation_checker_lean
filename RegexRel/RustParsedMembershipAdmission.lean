module

public import RegexRel.RustPublicParsedTimedMembership
public import RegexRel.RustSearchResourceEnvelope

@[expose] public section

namespace RegexRel.RustParsedMembershipAdmission

open RustNfaArena (Nfa Resources)
open RustNfaCompile (SourceAdmissible BuildEnvelope fromExpr buildFrom build_requirements stateCost edgeCost)
open RustNfaLabelBudget (Covers)
open RustNfaMatch (Report Trace initial witness)
open RustParserAnchors (eraseAnchors)
open RustPublicParsedMatch (sourceWord)
open RustPublicParsedTimedMembership (Receipt parsed_timed_decision_exact
  parsed_timed_membership_has_compiler_and_report_bounds)
open RustSearchResourceEnvelope (maxLabelWidth label_floor input_fits)
open RustCostedTimedCompiledMatch (run_compiled_match_exact)
open RustCostedCompileAndMatch (compileCost compileBudget)
open RustCostedTimedWorkWithInitialClosure (setupBudget)
open RustCostedTimedAcceptanceProbes (terminalProbes)
open RustCostedWord (startCost letterBudget)
open RustCostedTimedPollGapWork (MeteredMoves)

theorem executed_parsed_membership_supplies_all_compiler_requirements
    {resources policy pattern subject cap deadline clock}
    (receipt : Receipt resources policy pattern subject cap deadline clock) :
    let source := eraseAnchors receipt.parsed.expr
    SourceAdmissible resources.wordMax source ∧ BuildEnvelope resources [] source ∧
      Covers (maxLabelWidth source) source := by
  have actual := receipt.ran
  rw [run_compiled_match_exact] at actual
  obtain ⟨graph,built,_⟩ := Option.bind_eq_some_iff.mp actual
  unfold fromExpr buildFrom at built
  obtain ⟨admitted,_,_,limits⟩ := build_requirements built
  refine ⟨admitted,limits,label_floor _,fun label span present => ?_⟩
  exact (input_fits _ _ admitted (.charSet label span) present).1

theorem checked_parsed_timed_membership_decides_the_actual_subject
    {resources policy pattern subject cap deadline clock}
    (receipt : Receipt resources policy pattern subject cap deadline clock)
    (answer : Bool) (decision : receipt.report.stop = .decided answer) :
    (answer = true ↔ sourceWord subject ∈ receipt.parsed.expr.denote) ∧
      witness (sourceWord subject) receipt.report = if answer then some (sourceWord subject) else none := by
  obtain ⟨admitted,envelope,_⟩ := executed_parsed_membership_supplies_all_compiler_requirements receipt
  exact parsed_timed_decision_exact receipt admitted envelope answer decision

/-- Meter the actual parsed invocation using its own checked build and
    the maximum label width computed from that expression. -/
theorem checked_parsed_timed_membership_has_its_own_resource_bound
    {resources policy pattern subject cap deadline clock}
    (receipt : Receipt resources policy pattern subject cap deadline clock) :
    let source := eraseAnchors receipt.parsed.expr
    let word := sourceWord subject
    let states := stateCost resources.wordMax source
    let edges := edgeCost resources.wordMax source
    ∃ (graph : Nfa) (start : List Nat) (costs : List Nat),
      (compileCost resources source).result = some graph ∧
      (startCost graph resources.stateSlots).result = some start ∧
      Trace graph resources.stateSlots cap deadline clock word (initial start) receipt.report ∧
      MeteredMoves graph resources.stateSlots word (initial start) receipt.report costs ∧
      costs.length = receipt.report.transitions ∧
      (compileCost resources source).work + ((startCost graph resources.stateSlots).work + costs.sum) +
          receipt.report.polls + (terminalProbes graph receipt.report).length ≤
        compileBudget resources source + (setupBudget states edges +
          word.length*letterBudget states edges (maxLabelWidth source) edges) + word.length + states := by
  obtain ⟨admitted,envelope,labels⟩ := executed_parsed_membership_supplies_all_compiler_requirements receipt
  exact parsed_timed_membership_has_compiler_and_report_bounds receipt admitted envelope _ labels

end RegexRel.RustParsedMembershipAdmission
