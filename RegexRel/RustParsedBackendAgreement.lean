module

public import RegexRel.RustParsedMembershipAdmission

@[expose] public section

namespace RegexRel.RustParsedBackendAgreement

open RustPublicParsedMatch (Answer Config sourceWord found_match_returns_exact_subject
  exhausted_match_rejects_exact_subject failed_match_parse_is_reported)
open RustParsedMembershipAdmission (checked_parsed_timed_membership_decides_the_actual_subject)
open RustParserAnchors (checkedWhole)
open RustOrientation (Outcome)
open RustNfaMatch (witness)

def definitive : Outcome → Option Bool
  | .found _ => some true
  | .exhausted => some false
  | .timeout | .stateLimit | .unsupported => none

theorem parsed_backends_share_the_exact_pattern {resources policy pattern subject cap deadline clock}
    (ordinary : Answer policy pattern subject)
    (timed : RustPublicParsedTimedMembership.Receipt resources policy pattern subject cap deadline clock) :
    ordinary.parsed = timed.parsed :=
  Except.ok.inj (ordinary.checked.symm.trans timed.parsedExactly)

theorem definitive_parsed_backend_membership {policy pattern subject}
    (ordinary : Answer policy pattern subject) (answer : Bool)
    (returned : definitive ordinary.receipt.outcome = some answer) :
    answer = true ↔ sourceWord subject ∈ ordinary.parsed.expr.denote := by
  cases observed : ordinary.receipt.outcome with
  | found word =>
    have equal : true = answer := Option.some.inj (by simpa only [observed,definitive] using returned)
    subst answer
    obtain ⟨same,member⟩ := found_match_returns_exact_subject ordinary word observed
    exact ⟨fun _ => same ▸ member,fun _ => rfl⟩
  | exhausted =>
    have equal : false = answer := Option.some.inj (by simpa only [observed,definitive] using returned)
    subst answer
    exact ⟨Bool.noConfusion,fun member => (exhausted_match_rejects_exact_subject ordinary observed member).elim⟩
  | timeout | stateLimit | unsupported => simp [observed,definitive] at returned

/-- Every definitive public parsed backend result agrees with the actual
    timed run on the same input. Early stops are left visible in each report. -/
theorem definitive_parsed_backend_agrees_with_timed_membership
    {resources policy pattern subject cap deadline clock}
    (ordinary : Answer policy pattern subject)
    (timed : RustPublicParsedTimedMembership.Receipt resources policy pattern subject cap deadline clock)
    (other timedAnswer : Bool) (computed : definitive ordinary.receipt.outcome = some other)
    (decided : timed.report.stop = .decided timedAnswer) :
    other = timedAnswer ∧
      witness (sourceWord subject) timed.report = if other then some (sourceWord subject) else none := by
  have left := definitive_parsed_backend_membership ordinary other computed
  have same := parsed_backends_share_the_exact_pattern ordinary timed
  rw [same] at left
  obtain ⟨right,exactWitness⟩ := checked_parsed_timed_membership_decides_the_actual_subject timed timedAnswer decided
  have verdict : other = timedAnswer := by
    cases other <;> cases timedAnswer <;> simp_all
  exact ⟨verdict,verdict.symm ▸ exactWitness⟩

theorem invalid_pattern_reports_the_same_parser_failure_in_both_entries
    (config : Config) {resources policy pattern subject cap deadline clock}
    (failure : RustParserLeaves.Failure) (invalid : checkedWhole policy pattern = .error failure) :
    RustPublicParsedMatch.run config policy pattern subject = .error (.parser failure) ∧
      RustPublicParsedTimedMembership.run resources policy pattern subject cap deadline clock = .error (.parser failure) := by
  refine ⟨failed_match_parse_is_reported config policy pattern subject failure invalid,?_⟩
  unfold RustPublicParsedTimedMembership.run
  split
  · rename_i observed selected
    rw [invalid] at selected
    rw [show observed = failure from Except.error.inj selected.symm]
  · rename_i parsed selected
    rw [invalid] at selected
    cases selected

end RegexRel.RustParsedBackendAgreement
