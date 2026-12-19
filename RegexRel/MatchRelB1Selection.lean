module

public import RegexRel.MatchOrient

@[expose] public section
namespace RegexRel.MatchRelB1

open RustOrientation (Orientation Direction)
open RustPublicRoutes (chooseCall)
open RustPublicParsedMatch (Config Answer run sourceWord)

theorem match_selected_call (selection : RegexConfig.Selection)
    (orientation : Orientation) (direction : Direction) :
    let backend := MatchOrient.select selection.backend selection.inner
    chooseCall direction ⟨.matchHelper, .parsedText, .membership, backend, orientation⟩ =
      RustParsedMatchRouteContract.matchCall (MatchOrient.worker selection.backend) := by
  rw [← MatchOrient.selection selection.backend selection.inner]
  exact RustParsedMatchRouteContract.parsed_match_dispatch_uses_its_selected_implementation
    _ orientation direction

theorem match_selected_arguments (config : Config) (selection : RegexConfig.Selection)
    (orientation : Orientation) (policy : RegexSourceLanguage.Policy) (pattern subject : String)
    (result : Answer policy pattern subject)
    (ran : run {config with backend := MatchOrient.select selection.backend selection.inner,
                            orientation := orientation} policy pattern subject = .ok result) :
    RustParserAnchors.checkedWhole policy pattern = .ok result.parsed ∧
      (∃ receipt,
        RustPublicParsedMatch.runAst
          {config with backend := MatchOrient.select selection.backend selection.inner,
                       orientation := orientation}
          (RustParserAnchors.eraseAnchors result.parsed.expr) (sourceWord subject) = some receipt) ∧
      ∀ word, result.receipt.outcome = .found word →
        word = sourceWord subject ∧ word ∈ result.parsed.expr.denote := by
  refine ⟨result.checked, ?_, RustPublicParsedMatch.found_match_returns_exact_subject result⟩
  unfold run at ran
  split at ran
  · contradiction
  next parsed accepted =>
    have same := Except.ok.inj (result.checked.symm.trans accepted)
    subst parsed
    split at ran
    · contradiction
    next receipt done => exact ⟨receipt, done⟩

theorem match_selected_refusal (config : Config) (selection : RegexConfig.Selection)
    (orientation : Orientation) (policy : RegexSourceLanguage.Policy) (pattern subject : String)
    (error : RustParserLeaves.Failure)
    (refused : RustParserAnchors.checkedWhole policy pattern = .error error) :
    run {config with backend := MatchOrient.select selection.backend selection.inner,
                      orientation := orientation} policy pattern subject = .error (.parser error) :=
  RustPublicParsedMatch.failed_match_parse_is_reported _ _ _ _ _ refused

end RegexRel.MatchRelB1
