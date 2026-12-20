module

public import RegexRel.RegexWitnessCertificate
public import RegexRel.SourceMatch.Validator

/-! Independent membership replay follows the original graph operands. -/

@[expose] public section
namespace RegexRel.SourceRelation.Validation

open RustSearchMachine
open RustSearchFound (RelationTag)
open RustNfaBackend (BackendReport replayTag)

def validate {query : Query} (profile : Profile query) (report : BackendReport) :
    Except String BackendReport :=
  match report.witness with
  | none => .ok report
  | some text =>
    match replayTag query profile (RustSearchWitness.decode text) with
    | none => .error text
    | some relation => .ok {report with relation := some relation}

theorem validate_exact {query : Query} (profile : Profile query) (report : BackendReport) :
    (validate profile report).toOption = RustNfaBackend.validate profile report := by
  cases h : report.witness with
  | none => simp [validate, RustNfaBackend.validate, h, Except.toOption]
  | some text =>
    cases r : replayTag query profile (RustSearchWitness.decode text) <;>
      simp [validate, RustNfaBackend.validate, h, r, Except.toOption]

theorem includes_replay (left right : RustNfaArena.Nfa) (a : Side left) (b : Side right)
    (word : List Scalar) :
    replayTag (.product .inclusion left right) (a, b) word = some .leftOnly ↔
      word ∈ (eNfa left a).accepts ∧ word ∉ (eNfa right b).accepts := by
  have leftMeaning := RustSearchFound.single_witness_language left a word
  have rightMeaning := RustSearchFound.single_witness_language right b word
  change semanticAccept left a ((eNfa left a).eval word) = true ↔ _ at leftMeaning
  change semanticAccept right b ((eNfa right b).eval word) = true ↔ _ at rightMeaning
  rw [RustNfaBackend.tag_replay_exact,
    RustSearchFound.product_evaluation left right a b .inclusion word]
  simp only [RustSearchFound.acceptanceTag]
  cases ha : semanticAccept left a ((eNfa left a).eval word) <;>
    cases hb : semanticAccept right b ((eNfa right b).eval word) <;> simp_all

theorem verified_original {resources : RustNfaArena.Resources} {request : RegexScalarCodec.QueryInput}
    {built : RegexAbsenceCertificate.Prepared}
    (prepared : RegexAbsenceCertificate.prepare resources request = some built)
    {report accepted : BackendReport} {text : String}
    (present : report.witness = some text)
    (ran : validate built.profile report = .ok accepted) :
    ∃ relation, accepted.witness = some text ∧ accepted.relation = some relation ∧
      RegexWitnessCertificate.TagMeaning request (RustSearchWitness.decode text) relation := by
  unfold validate at ran
  rw [present] at ran
  cases tag : replayTag built.query built.profile (RustSearchWitness.decode text) with
  | none => simp [tag] at ran
  | some relation =>
    simp only [tag, Except.ok.injEq] at ran
    subst accepted
    exact ⟨relation, rfl, rfl,
      RegexWitnessCertificate.prepared_tag_meaning resources request built prepared _ relation tag⟩

end RegexRel.SourceRelation.Validation
