module

public import RegexRel.RustPublicParsedTextDispatch
public import RegexRel.RegexWitnessCertificate

@[expose] public section

namespace RegexRel.RustPublicCertifiedDispatch

open RegexScalarCodec (Input QueryInput Operand decodeInput)
open RegexAbsenceCertificate (counterexampleLanguage absenceVerdict)
open RustNfaArena (Resources)
open RustPublicRoutes (WitnessProperty witnessVerdict)
open RustOrientation (Outcome)

inductive Certificate where
  | witness (budget : RegexWitnessCertificate.Budget) (report : RegexWitnessCertificate.Certificate)
  | absence (budget : RegexAbsenceCertificate.Budget) (report : RegexAbsenceCertificate.Certificate)

inductive Observation (request : QueryInput) where
  | witness (word : List Scalar) (member : word ∈ counterexampleLanguage request)
  | absence (empty : counterexampleLanguage request = ∅)

def Observation.outcome {request : QueryInput} : Observation request → Outcome
  | .witness word _ => .found word
  | .absence _ => .exhausted

structure Checked (expected : List UInt8) where
  input : Input
  bound : decodeInput expected = some input
  observation : Observation input.query

def verify (resources : Resources) (expected : List UInt8) : Certificate → Option (Checked expected)
  | .witness budget report =>
    (RegexWitnessCertificate.verifySearch resources expected budget report).attach.map fun checked =>
      let proof := RegexWitnessCertificate.verify_search_sound resources expected budget report checked.val checked.property
      ⟨checked.val.input,proof.1,.witness checked.val.word proof.2.2.2.2.2.2.2⟩
  | .absence budget report =>
    (RegexAbsenceCertificate.verify resources expected budget report).attach.map fun checked =>
      let proof := RegexAbsenceCertificate.verify_sound resources expected budget report checked.val checked.property
      ⟨checked.val,proof.2.1,.absence proof.2.2.1⟩

def property (request : QueryInput) : Prop :=
  WitnessProperty (counterexampleLanguage request) (!absenceVerdict request)

def Checked.verdict {expected} (checked : Checked expected) : Policies.Verdict :=
  witnessVerdict (!absenceVerdict checked.input.query) checked.observation.outcome

theorem observation_sound {request : QueryInput} (result : Observation request) :
    Policies.Sound (property request) (witnessVerdict (!absenceVerdict request) result.outcome) := by
  cases result with
  | witness word member =>
    cases h : !absenceVerdict request with
    | false =>
      simp only [property,witnessVerdict,Observation.outcome,h,Bool.false_eq_true,ite_false,Policies.Sound,WitnessProperty]
      intro absent
      exact absent word member
    | true =>
      simp only [property,witnessVerdict,Observation.outcome,h,ite_true,Policies.Sound,WitnessProperty]
      exact ⟨word,member⟩
  | absence empty =>
    have absent (word : List Scalar) : word ∉ counterexampleLanguage request := by
      rw [empty]
      intro impossible
      exact impossible
    cases h : !absenceVerdict request with
    | false =>
      simp only [property,witnessVerdict,Observation.outcome,h,Bool.false_eq_true,ite_false,Policies.Sound,WitnessProperty]
      exact absent
    | true =>
      simp only [property,witnessVerdict,Observation.outcome,h,ite_true,Policies.Sound,WitnessProperty]
      rintro ⟨word,member⟩
      exact absent word member

theorem checked_certificate_sound {expected : List UInt8} (result : Checked expected) :
    Policies.Sound (property result.input.query) result.verdict :=
  observation_sound result.observation

theorem certificate_uses_exact_encoding {expected : List UInt8} (result : Checked expected) :
    RegexScalarCodec.encodeInput result.input = expected ∧
      ∀ text ast, Operand.source text ast ∈ result.input.query.operands →
        ∃ parsed, RustParserAnchors.checkedWhole result.input.policy text = .ok parsed ∧ parsed.expr = ast :=
  (RegexScalarCodec.decode_encode_and_input_binding expected result.input).2 result.bound

theorem paired_property (kind : RustSearchMachine.ProductQuery) (left right : Operand) :
    property (.paired kind left right) =
      WitnessProperty (RustMinimizedBackend.OriginalTarget kind left.ast.denote right.ast.denote)
        (decide (kind = .overlap)) := by
  have positive : (!absenceVerdict (.paired kind left right)) = decide (kind = .overlap) := by
    cases kind <;> rfl
  exact congrArg₂ WitnessProperty (RustPublicCoherentBinary.targets_agree kind _ _) positive

theorem direct_and_serialized_definitive_agree {expected : List UInt8} (serialized : Checked expected)
    (kind : RustSearchMachine.ProductQuery) (left right : Operand)
    (sameInput : serialized.input.query = .paired kind left right)
    (direct : RustPublicCoherentBinary.Receipt
      (RustMinimizedBackend.OriginalTarget kind left.ast.denote right.ast.denote)) :
    let decodedVerdict := serialized.verdict
    let directVerdict := witnessVerdict (decide (kind = .overlap)) direct.outcome
    decodedVerdict ≠ .unknown → directVerdict ≠ .unknown → decodedVerdict = directVerdict := by
  have sameProperty := (congrArg property sameInput).trans (paired_property kind left right)
  have sound : Policies.Sound _ serialized.verdict :=
    sameProperty ▸ checked_certificate_sound serialized
  exact Policies.definitive_agreement sound (RustPublicCoherentBinary.receipt_verdict_sound direct _)

end RegexRel.RustPublicCertifiedDispatch
