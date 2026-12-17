module

public import RegexRel.RustTimedMembershipPublicReceipt

@[expose] public section

namespace RegexRel.RustParsedMatchRouteContract

open RustPublicRoutes (Call Backend chooseCall witnessVerdict)
open RustPublicMembership (Implementation implementation)
open RustPublicParsedMatch (Config Answer Error run runAst)
open RustOrientation (Outcome Orientation Direction)
open RustTimedMembershipPublicReceipt (toPublicReceipt public_timed_and_backend_verdicts_agree)

def matchCall : Implementation → Call
  | .nfa => .defaultNfaMatch
  | .derivative => .residualMatch .derivative
  | .antimirov => .residualMatch .antimirov

theorem parsed_match_dispatch_uses_its_selected_implementation (backend : Backend)
    (orientation : Orientation) (direction : Direction) :
    chooseCall direction ⟨.matchHelper,.parsedText,.membership,backend,orientation⟩ =
      matchCall (implementation backend) := by
  cases backend with
  | abstraction inner => rfl
  | native engine => cases engine <;> rfl

private theorem receipt_transport_order {a b : Language Scalar} (same : a = b)
    (receipt : RustPublicCoherentBinary.Receipt a) :
    (same ▸ receipt : RustPublicCoherentBinary.Receipt b).order = receipt.order := by
  cases same
  rfl

theorem parsed_match_residual_routes_do_not_require_nfa_admission
    (config : Config) (policy : RegexSourceLanguage.Policy) (pattern subject : String)
    (residual : implementation config.backend ≠ .nfa)
    {parsed : RustParserRecursive.Parsed}
    (accepted : RustParserAnchors.checkedWhole policy pattern = .ok parsed) :
    ∃ answer, run config policy pattern subject = .ok answer ∧
      answer.parsed = parsed ∧ answer.receipt.order = .originalShortlex := by
  unfold run
  split
  next failed read => cases read.symm.trans accepted
  next loaded read =>
    have same : loaded = parsed := Except.ok.inj (read.symm.trans accepted)
    subst loaded
    cases selected : implementation config.backend with
    | nfa => exact (residual selected).elim
    | derivative =>
      simp only [runAst,selected]
      exact ⟨_,rfl,rfl,receipt_transport_order _ _⟩
    | antimirov =>
      simp only [runAst,selected]
      exact ⟨_,rfl,rfl,receipt_transport_order _ _⟩

theorem definitive_parsed_membership_receipts_have_identical_outcomes
    {resources policy pattern subject cap deadline clock}
    (ordinary : Answer policy pattern subject)
    (timed : RustPublicParsedTimedMembership.Receipt resources policy pattern subject cap deadline clock)
    (first : witnessVerdict true ordinary.receipt.outcome ≠ .unknown)
    (second : witnessVerdict true (toPublicReceipt timed).outcome ≠ .unknown) :
    ordinary.receipt.outcome = (toPublicReceipt timed).outcome := by
  have definitive := public_timed_and_backend_verdicts_agree ordinary timed first second
  cases a : ordinary.receipt.outcome with
  | timeout | stateLimit | unsupported => exact (first (by rw [a]; rfl)).elim
  | exhausted =>
    cases b : (toPublicReceipt timed).outcome with
    | timeout | stateLimit | unsupported => exact (second (by rw [b]; rfl)).elim
    | exhausted => rfl
    | found word => rw [a,b] at definitive; contradiction
  | found word =>
    have ordinaryWord := (RustPublicParsedMatch.found_match_returns_exact_subject ordinary word a).1
    cases b : (toPublicReceipt timed).outcome with
    | timeout | stateLimit | unsupported => exact (second (by rw [b]; rfl)).elim
    | exhausted => rw [a,b] at definitive; contradiction
    | found timedWord =>
      have checked := (toPublicReceipt timed).verified
      rw [b] at checked
      have timedSubject : timedWord = RustPublicParsedMatch.sourceWord subject := checked.1.1.1
      exact congrArg Outcome.found (ordinaryWord.trans timedSubject.symm)

end RegexRel.RustParsedMatchRouteContract
