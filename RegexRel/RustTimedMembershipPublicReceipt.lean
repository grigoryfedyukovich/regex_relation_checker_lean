module

public import RegexRel.RustParsedQueryCoherence

@[expose] public section

namespace RegexRel.RustTimedMembershipPublicReceipt

open RustOrientation (Outcome OrderClaim Request Sound match_witness_order)
open RustNfaMatch (Stop)
open RustPublicParsedMatch (sourceWord)
open RustPublicCoherentBinary (Receipt receipt_verdict_sound)
open RustParsedMembershipAdmission (checked_parsed_timed_membership_decides_the_actual_subject)
open RustParsedBackendAgreement (parsed_backends_share_the_exact_pattern)

def publicOutcome (subject : List Scalar) : Stop → Outcome
  | .decided true => .found subject
  | .decided false => .exhausted
  | .timeout => .timeout
  | .stateLimit _ => .stateLimit

theorem timed_outcome_sound {resources policy pattern subject cap deadline clock}
    (result : RustPublicParsedTimedMembership.Receipt resources policy pattern subject cap deadline clock) :
    Sound (Request.membership result.parsed.expr.denote (sourceWord subject)).witnesses
      .orientationSpecific (publicOutcome (sourceWord subject) result.report.stop) := by
  cases replied : result.report.stop with
  | timeout | stateLimit => trivial
  | decided answer =>
    have checked := (checked_parsed_timed_membership_decides_the_actual_subject result answer replied).1
    cases answer with
    | false =>
      intro other admitted
      exact Bool.noConfusion (checked.mpr admitted.2)
    | true =>
      have accepted := checked.mp rfl
      refine ⟨⟨⟨rfl,accepted⟩,?_⟩,?_⟩
      · intro other admitted
        have same : other = sourceWord subject := admitted.1
        rw [same]
      · intro impossible
        cases impossible

/-- Expose the timed model through the common public receipt. Its
    witness-order capability follows from the singleton target. -/
def toPublicReceipt {resources policy pattern subject cap deadline clock}
    (result : RustPublicParsedTimedMembership.Receipt resources policy pattern subject cap deadline clock) :
    Receipt (Request.membership result.parsed.expr.denote (sourceWord subject)).witnesses where
  outcome := publicOutcome (sourceWord subject) result.report.stop
  order := .originalShortlex
  verified := match_witness_order result.parsed.expr.denote (sourceWord subject) _
    (timed_outcome_sound result) _

theorem timed_receipt_preserves_both_resource_exits {resources policy pattern subject cap deadline clock}
    (result : RustPublicParsedTimedMembership.Receipt resources policy pattern subject cap deadline clock) :
    (result.report.stop = .timeout → (toPublicReceipt result).outcome = .timeout) ∧
    (∀ refused, result.report.stop = .stateLimit refused → (toPublicReceipt result).outcome = .stateLimit) := by
  exact ⟨fun stopped => congrArg (publicOutcome _) stopped,fun _ stopped => congrArg (publicOutcome _) stopped⟩

theorem public_timed_and_backend_verdicts_agree
    {resources policy pattern subject cap deadline clock}
    (ordinary : RustPublicParsedMatch.Answer policy pattern subject)
    (timed : RustPublicParsedTimedMembership.Receipt resources policy pattern subject cap deadline clock) :
    let first := RustPublicRoutes.witnessVerdict true ordinary.receipt.outcome
    let second := RustPublicRoutes.witnessVerdict true (toPublicReceipt timed).outcome
    first ≠ .unknown → second ≠ .unknown → first = second := by
  have same := parsed_backends_share_the_exact_pattern ordinary timed
  let first := RustPublicRoutes.witnessVerdict true ordinary.receipt.outcome
  have targets := congrArg (fun parsed : RustParserRecursive.Parsed =>
    (Request.membership parsed.expr.denote (sourceWord subject)).witnesses) same
  have sound := (congrArg (fun target => Policies.Sound (RustPublicRoutes.WitnessProperty target true) first) targets) ▸
    receipt_verdict_sound ordinary.receipt true
  exact Policies.definitive_agreement sound (receipt_verdict_sound (toPublicReceipt timed) true)

end RegexRel.RustTimedMembershipPublicReceipt
