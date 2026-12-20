module

public import RegexRel.RelationModel.Release
public import RegexRel.RelationModel.Witness

@[expose] public section
namespace RegexRel.RelationModel

open RegexSourceLanguage (Policy)
open RegexScalarCodec (QueryInput)
open RegexAbsenceCertificate (Prepared prepare)
open RegexWitnessCertificate (TagMeaning)
open RustNfaBackend (BackendReport SoundReport validate replayTag)
open RustNfaArena (Resources)
open RustSearchWitness (decode)
open RustSearchExpand (ObservationSupply)
open RustSearchFound (RelationTag)

variable {p : Policy} {x : Request} {b : Prepared} {cap deadline : Nat}
  {clock : ObservationSupply} {out : BackendReport} {q : QueryInput} {rs : Resources}

/-- Exactly when a particular scalar word can be reported. Requiring minimum
in the entire target set rules out a valid but noncanonical alternative. -/
theorem Complete.word_iff (done : Complete p x b cap deadline clock out) (word : List Scalar) :
    out.witness.map decode = some word ↔
      Fit b.profile cap deadline clock ∧ word ∈ Request.target p x ∧
        ∀ other ∈ Request.target p x, RustSearchOrder.Shortlex word other := by
  have sr := done.witnesses
  cases s : out.status <;> simp only [SoundReport, s] at sr
  · rcases sr with ⟨text,verdict,written,member,minimum,_⟩ | ⟨_,absent,empty⟩
    · have fits := done.definitive.mp (by simp [verdict])
      rw [written, Option.map_some, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨fits,member,minimum⟩
      · exact fun ⟨_,inside,least⟩ => unique_minimum member inside minimum least
    · simp [absent, empty]
  all_goals
    have miss := done.unknown.mp sr.1
    simp [sr.2, miss]

/-- A claimed tag can be checked independently even when several distinct
scalar words would demonstrate a failed inclusion or equivalence. -/
theorem Complete.tag_iff (done : Complete p x b cap deadline clock out)
    (prepared : prepare rs q = some b) (word : List Scalar)
    (written : out.witness.map decode = some word) (tag : RelationTag) :
    out.relation = some tag ↔ TagMeaning q word tag := by
  obtain ⟨text,h,eq⟩ := Option.map_eq_some_iff.mp written
  subst word
  rw [← validate_word_iff rs q b prepared]
  have valid := done.validated
  cases replay : replayTag b.query b.profile (decode text) with
  | none => simp [validate,h,replay] at valid
  | some actual =>
    have same : out.relation = some actual := by
      have eq : {out with relation := some actual} = out := by
        simpa [validate,h,replay] using valid
      exact (congrArg BackendReport.relation eq).symm
    rw [same]

/-- A bidirectional public certificate specification for a single call.
The witness and the direction are checked against the same parsed inputs. -/
theorem certificate_iff (done : Complete p x b cap deadline clock out)
    (prepared : prepare rs q = some b) (word : List Scalar) (tag : RelationTag) :
    (out.witness.map decode = some word ∧ out.relation = some tag) ↔
      Fit b.profile cap deadline clock ∧ word ∈ Request.target p x ∧
      (∀ other ∈ Request.target p x, RustSearchOrder.Shortlex word other) ∧
      TagMeaning q word tag := by
  constructor
  · rintro ⟨written,rel⟩
    obtain ⟨fits,mem,minimal⟩ := (done.word_iff word).mp written
    exact ⟨fits,mem,minimal,(done.tag_iff prepared word written tag).mp rel⟩
  · rintro ⟨fits,mem,minimal,meaning⟩
    have written := (done.word_iff word).mpr ⟨fits,mem,minimal⟩
    exact ⟨written,(done.tag_iff prepared word written tag).mpr meaning⟩

end RegexRel.RelationModel
