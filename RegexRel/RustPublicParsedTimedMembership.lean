module

public import RegexRel.RustCostedTimedAcceptanceProbes
public import RegexRel.RustPublicParsedMatch

@[expose] public section

namespace RegexRel.RustPublicParsedTimedMembership

open RustAstAdapter (Expr)
open RustNfaArena (Nfa Resources)
open RustNfaCompile (SourceAdmissible BuildEnvelope stateCost edgeCost)
open RustNfaLabelBudget (Covers)
open RustNfaMatch (Report Trace initial witness)
open RustSearchExpand (ObservationSupply)
open RustParserAnchors (checkedWhole checked_whole_contract eraseAnchors)
open RustParserRecursive (Parsed)
open RustPublicParsedMatch (sourceWord)
open RustCostedTimedCompiledMatch (runCompiled admitted_timed_match_report_sound)
open RustCostedCompileAndMatch (compileCost compileBudget)
open RustCostedTimedWorkWithInitialClosure (setupBudget)
open RustCostedTimedAcceptanceProbes (terminalProbes compiled_timed_report_work_including_final_probes)
open RustCostedWord (startCost letterBudget)
open RustCostedTimedPollGapWork (MeteredMoves)

inductive Error where
  | parser (error : RustParserLeaves.Failure)
  | compilerAdmission

structure Receipt (resources : Resources) (policy : RegexSourceLanguage.Policy) (pattern subject : String)
    (cap deadline : Nat) (clock : ObservationSupply) where
  parsed : Parsed
  parsedExactly : checkedWhole policy pattern = .ok parsed
  report : Report
  ran : runCompiled resources (eraseAnchors parsed.expr) cap deadline clock (sourceWord subject) = some report

/-- Parse the actual pair of strings and run the forward timed membership
    model. An early state or deadline refusal is retained in the report. -/
def run (resources : Resources) (policy : RegexSourceLanguage.Policy) (pattern subject : String)
    (cap deadline : Nat) (clock : ObservationSupply) :
    Except Error (Receipt resources policy pattern subject cap deadline clock) :=
  match parsed : checkedWhole policy pattern with
  | .error error => .error (.parser error)
  | .ok result =>
    match checked : runCompiled resources (eraseAnchors result.expr) cap deadline clock (sourceWord subject) with
    | none => .error .compilerAdmission
    | some report => .ok ⟨result,parsed,report,checked⟩

theorem parsed_timed_decision_exact {resources policy pattern subject cap deadline clock}
    (receipt : Receipt resources policy pattern subject cap deadline clock)
    (admitted : SourceAdmissible resources.wordMax (eraseAnchors receipt.parsed.expr))
    (envelope : BuildEnvelope resources [] (eraseAnchors receipt.parsed.expr))
    (answer : Bool) (decision : receipt.report.stop = .decided answer) :
    (answer = true ↔ sourceWord subject ∈ receipt.parsed.expr.denote) ∧
      witness (sourceWord subject) receipt.report = if answer then some (sourceWord subject) else none := by
  have sound := (admitted_timed_match_report_sound resources _ admitted envelope cap deadline clock
    (sourceWord subject) receipt.report receipt.ran).2.2.2.2 answer decision
  rw [(checked_whole_contract policy pattern receipt.parsed receipt.parsedExactly).2.2] at sound
  exact sound

theorem parsed_timed_membership_has_compiler_and_report_bounds {resources policy pattern subject cap deadline clock}
    (receipt : Receipt resources policy pattern subject cap deadline clock)
    (admitted : SourceAdmissible resources.wordMax (eraseAnchors receipt.parsed.expr))
    (envelope : BuildEnvelope resources [] (eraseAnchors receipt.parsed.expr))
    (width : Nat) (labels : Covers width (eraseAnchors receipt.parsed.expr)) :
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
          word.length*letterBudget states edges width edges) + word.length + states :=
  compiled_timed_report_work_including_final_probes resources _ admitted envelope width labels cap deadline clock
    (sourceWord subject) receipt.report receipt.ran

end RegexRel.RustPublicParsedTimedMembership
