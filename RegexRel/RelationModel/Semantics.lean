module

public import RegexRel.RegexWitnessCertificate

@[expose] public section

namespace RegexRel.RelationModel

open RegexScalarCodec (QueryInput)
open RegexAbsenceCertificate (Prepared prepare counterexampleLanguage absenceVerdict)
open RustNfaArena (Resources)

/-- Language predicate for the YES verdict of the typed relation query. -/
def Positive : QueryInput → Prop
  | .single operand => operand.ast.denote = (∅ : Set (List Scalar))
  | .paired .inclusion left right => Set.Subset (α := List Scalar) left.ast.denote right.ast.denote
  | .paired .overlap left right => ∃ word, word ∈ left.ast.denote ∧ word ∈ right.ast.denote
  | .paired .equivalence left right => left.ast.denote = right.ast.denote

/-- The polarity of a successful search, indexed by the original query. -/
def witnessVerdict (request : QueryInput) : Bool := !absenceVerdict request

theorem witnessLanguage_inclusion (left right : RegexScalarCodec.Operand) (word : List Scalar) :
    word ∈ counterexampleLanguage (.paired .inclusion left right) ↔
      word ∈ left.ast.denote ∧ word ∉ right.ast.denote := Iff.rfl

theorem witnessLanguage_equivalence (left right : RegexScalarCodec.Operand) (word : List Scalar) :
    word ∈ counterexampleLanguage (.paired .equivalence left right) ↔
      (word ∈ left.ast.denote ∧ word ∉ right.ast.denote) ∨
      (word ∈ right.ast.denote ∧ word ∉ left.ast.denote) := Iff.rfl

theorem absence_verdict_correct (request : QueryInput)
    (absent : counterexampleLanguage request = ∅) :
    absenceVerdict request = true ↔ Positive request := by
  cases request with
  | single operand =>
    exact ⟨fun _ => absent, fun _ => rfl⟩
  | paired kind left right =>
    have forbidden (word : List Scalar)
        (member : word ∈ counterexampleLanguage (.paired kind left right)) : False := by
      rw [absent] at member
      exact member
    cases kind with
    | inclusion =>
      refine ⟨?_, fun _ => rfl⟩
      intro _ word member
      by_contra missing
      exact forbidden word ⟨member, missing⟩
    | overlap =>
      simp only [absenceVerdict, Bool.false_eq_true, Positive, false_iff]
      exact fun ⟨word, leftMem, rightMem⟩ => forbidden word ⟨leftMem, rightMem⟩
    | equivalence =>
      refine ⟨fun _ => Set.Subset.antisymm ?_ ?_, fun _ => rfl⟩
      · intro word member
        by_contra missing
        exact forbidden word (Or.inl ⟨member, missing⟩)
      · intro word member
        by_contra missing
        exact forbidden word (Or.inr ⟨member, missing⟩)

theorem witness_verdict_correct (request : QueryInput) (word : List Scalar)
    (member : word ∈ counterexampleLanguage request) :
    witnessVerdict request = true ↔ Positive request := by
  cases request with
  | single operand =>
    simp only [witnessVerdict, absenceVerdict, Bool.not_true, Bool.false_eq_true, Positive, false_iff]
    intro empty
    change word ∈ (operand.ast.denote : Set (List Scalar)) at member
    rw [empty] at member
    exact member
  | paired kind left right =>
    cases kind with
    | inclusion =>
      simp only [witnessVerdict, absenceVerdict, Bool.not_true, Bool.false_eq_true, Positive, false_iff]
      obtain ⟨belongs, outside⟩ := (witnessLanguage_inclusion left right word).mp member
      exact fun subset => outside (subset belongs)
    | overlap =>
      simp only [witnessVerdict, absenceVerdict, Bool.not_false, Positive, true_iff]
      exact ⟨word, member⟩
    | equivalence =>
      simp only [witnessVerdict, absenceVerdict, Bool.not_true, Bool.false_eq_true, Positive, false_iff]
      intro same
      rcases (witnessLanguage_equivalence left right word).mp member with ⟨hl, hr⟩ | ⟨hr, hl⟩
      · exact hr (same ▸ hl)
      · exact hl (same.symm ▸ hr)

theorem prepared_found_polarity (resources : Resources) (request : QueryInput)
    (built : Prepared) (prepared : prepare resources request = some built) :
    RustNfaBackend.foundVerdict built.query = witnessVerdict request := by
  have h := congrArg Bool.not (RegexAbsenceCertificate.prepare_exact resources request built prepared).2
  simpa only [Bool.not_not, witnessVerdict] using h

theorem replay_acceptance_iff (resources : Resources) (request : QueryInput)
    (built : Prepared) (prepared : prepare resources request = some built) (word : List Scalar) :
    (RustNfaBackend.replayTag built.query built.profile word).isSome = true ↔
      word ∈ counterexampleLanguage request := by
  rw [← (RegexAbsenceCertificate.prepare_exact resources request built prepared).1,
    RustNfaBackend.tag_replay_exact, RustSearchFound.tag_exact]
  rfl

end RegexRel.RelationModel
