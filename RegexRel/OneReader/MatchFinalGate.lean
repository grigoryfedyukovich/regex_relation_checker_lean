import RegexRel.OneReader.MatchFinalWorld

/-! Executable conjunction of the actual public Match capture, lowering,
layout and dependency gates. The two additional promotion checks pin the
ordinary error-kind and validator YES constants represented by the caller
and validator frames; the report's promotion is already inside its gate. -/
namespace RegexRel.OneReader.MatchSizeBuilderCalls

open ParserOuter TimedWorker BuilderRecRepeat

def fullMatchCheck (img : Array String) : Bool :=
  MatchRoute.check img &&
  Promotions.check img #[] .matchBackend &&
  Promotions.check img #[] .matchError &&
  Promotions.check img #[] .validationVerdict &&
  parserPublicGate img &&
  errorLeafGate img &&
  UnsupportedReport.check img &&
  SizeRec.check img &&
  BuilderEntry.check img &&
  repeatGate img &&
  RemainingBudget.admitted img &&
  BuildRefusal.gate img &&
  checkNfa img &&
  BuilderDefault.body.check img &&
  TimedWorker.check img &&
  MatchOutcome.admitted img &&
  ReportAssumptions.gate img &&
  MatchValidatorService.check img &&
  NfaMatches.check img &&
  BaseReport.refreshCapture.check img &&
  Refresh.admitted Refresh.text

/-- Boolean admission supplies all the hypotheses of the full Match trace
theorem, without a separate assertion of any first-party result. -/
theorem fullMatchGates_of_check {img : Array String} (accepted : fullMatchCheck img = true) :
    FullMatchGates img := by
  simp only [fullMatchCheck,Bool.and_eq_true,and_assoc] at accepted
  obtain ⟨caller,promoted,_,_,parser,errors,unsupported,size,entry,builder,budget,refusal,
    methods,defaultBody,worker,report,assumptions,validator,matcher,refresh,typed⟩ := accepted
  have checks := checkNfa_sound methods
  exact ⟨caller,promoted,parser,errors,unsupported,size,entry,builder,budget,refusal,
    methods,defaultBody,worker,report,assumptions,validator,
    ⟨matcher,checks.start,checks.step,checks.accept,checks.contains,checks.closure⟩,refresh,typed⟩

theorem fullMatchPromotions_of_check {img : Array String} (accepted : fullMatchCheck img = true) :
    Promotions.check img #[] .matchError = true ∧
      Promotions.check img #[] .validationVerdict = true := by
  simp only [fullMatchCheck,Bool.and_eq_true,and_assoc] at accepted
  exact ⟨accepted.2.2.1,accepted.2.2.2.1⟩

end RegexRel.OneReader.MatchSizeBuilderCalls
