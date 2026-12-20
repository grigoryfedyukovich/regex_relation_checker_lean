module

public import RegexRel.SourceRelation.Search
public import RegexRel.SourceRelation.Validation

@[expose] public section
namespace RegexRel.SourceRelation

open RustSearchMachine
open RustNfaBackend (BackendReport foundVerdict)
open RustSearchExpand (ObservationSupply)
open RegexAbsenceCertificate (Prepared)

/-- Decision-bearing projection before independent replay. The found
tag is populated by the validator, which overwrites the backend tag. -/
def beforeValidation {query : Query} (result : RustSearchDriver.Report query) : BackendReport :=
  let nodes := result.after.store.nodes.length
  let transitions := result.after.generated
  match result.reason with
  | .found word => ⟨.decided, some (foundVerdict query), some (RustSearchWitness.encode word), none,
      nodes, transitions⟩
  | .exhausted => ⟨.decided, some (!foundVerdict query), none, none, nodes, transitions⟩
  | .timeoutHead _ | .timeoutExpansion .. => ⟨.timeout, none, none, none, nodes, transitions⟩
  | .stateLimit .. => ⟨.stateLimit, none, none, none, nodes, transitions⟩

/-- Model of the search call and the attempted return from the report witness
validator. An absent outer result is outside the normal machine domain. -/
def attemptPrepared (built : Prepared) (cap deadline : Nat)
    (clock : ObservationSupply) : Option (Except String BackendReport) := do
  let result ← Search.run built.profile cap deadline clock
  pure (Validation.validate built.profile (beforeValidation result))

def analyzePrepared (built : Prepared) (cap deadline : Nat)
    (clock : ObservationSupply) : Option BackendReport :=
  (attemptPrepared built cap deadline clock).bind Except.toOption

theorem validation_projects {query : Query} (profile : Profile query) (result : RustSearchDriver.Report query)
    (valid : ∀ word, result.reason = .found word → word ∈ RustSearchFound.witnessLanguage query profile) :
    Validation.validate profile (beforeValidation result) = .ok (RustNfaBackend.project profile result) := by
  cases key : result.reason with
  | exhausted | timeoutHead | timeoutExpansion | stateLimit =>
      simp [Validation.validate, beforeValidation, RustNfaBackend.project, key]
  | found word =>
    have tagged := RustSearchFound.tag_exact query profile (RustSearchFound.queryEvaluation query profile word)
    have present : ∃ tag, RustNfaBackend.replayTag query profile word = some tag := by
      apply Option.isSome_iff_exists.mp
      rw [RustNfaBackend.tag_replay_exact, tagged]
      exact valid word key
    obtain ⟨tag, replayed⟩ := present
    simp [Validation.validate, beforeValidation, RustNfaBackend.project, key,
      (RustSearchWitness.encode_decode_witness word).1, replayed]

theorem analyzePrepared_exact (built : Prepared) (cap deadline wordLimit : Nat)
    (clock : ObservationSupply) (positive : 0 < cap)
    (fits : cap * RustSearchResources.fanout built.query ≤ wordLimit) :
    analyzePrepared built cap deadline clock =
      (RustSearchDriver.run built.profile cap deadline clock).map (RustNfaBackend.project built.profile) := by
  unfold analyzePrepared attemptPrepared
  rw [Search.run_exact built.profile cap deadline clock positive]
  cases ran : RustSearchDriver.run built.profile cap deadline clock with
  | none => rfl
  | some result =>
    have checked := validation_projects built.profile result (fun word found =>
      (RustSearchFound.run_found_minimum built.profile cap deadline
        (RustSearchResources.fanout built.query) wordLimit clock positive fits
        (RustSearchResources.outgoing_bound built.query) result word ran found).1)
    simp [checked, Except.toOption]

/-- Search limits and the definitive verdict are interpreted relative to the
original request once both graph builds have been justified. -/
theorem analyzed_original (resources : RustNfaArena.Resources) (request : RegexScalarCodec.QueryInput)
    (built : Prepared) (cap deadline wordLimit : Nat) (clock : ObservationSupply)
    (positive : 0 < cap) (fits : cap * RustSearchResources.fanout built.query ≤ wordLimit)
    (prepared : RegexAbsenceCertificate.prepare resources request = some built)
    (report : BackendReport) (ran : analyzePrepared built cap deadline clock = some report) :
    RustNfaBackend.SoundReport (RegexAbsenceCertificate.counterexampleLanguage request)
      (!RegexAbsenceCertificate.absenceVerdict request) report := by
  rw [analyzePrepared_exact built cap deadline wordLimit clock positive fits] at ran
  obtain ⟨result, driven, matched⟩ := Option.map_eq_some_iff.mp ran
  subst report
  obtain ⟨language, verdict⟩ := RegexAbsenceCertificate.prepare_exact resources request built prepared
  rw [← verdict, Bool.not_not]
  exact RustNfaBackend.backend_report_sound built.profile cap deadline wordLimit clock positive fits
    result driven _ language

end RegexRel.SourceRelation
