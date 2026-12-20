module

public import RegexRel.SourceRelation.AnalysisModel
public import RegexRel.SourceRelation.ValidationBridge
public import RegexRel.SourceMatch.NfaMethods

/-!
Artifact-linked validation for the chosen relation witness. The replay reads
the original forward graphs and the exact UTF-8 string in the draft report.
An unavailable artifact or replay is distinct from a completed replay that
rejects the witness. The checked interpreter uses the established packed
representation and partition service.
-/

@[expose] public section
namespace RegexRel.SourceRelation.PinnedValidation

open SourceMatch
open MatchRelA4 (Observation)
open MatchRelG3RawNfa (NativeConfig)
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open RustNfaArena (Nfa Resources)
open RustNfaBackend (BackendReport)
open RustSearchExpand (ObservationSupply)
open RustSearchFound (RelationTag)
open RustSearchMachine (Query Profile ProductQuery)
open RustSearchWitness (encode decode)
open MatchRelA4Linked (methods)

/-- Replay using the NFA pin's checked worker and a packed original graph. -/
def replay (files : NfaPin.Files) (nfa : Nfa) (capacity : Nat) (text : String) : Option Validator.Trace :=
  NfaPin.validate files binary (Edges.packed false) nfa capacity text

theorem replay_exact {files : NfaPin.Files} {p : MatchRelA1MirDecode.Lookup}
    (pin : NfaPin.load files = some p) (nfa : Nfa) (side : RustSearchMachine.Side nfa) (text : String)
    (obs : Observation) (ran : Validator.run methods nfa side.capacity text = some obs) :
    replay files nfa side.capacity text = some (Validator.record text 0 (decode text) obs) := by
  obtain ⟨linked, agrees⟩ :=
    NfaPin.methods_linked pin binary_valid (Edges.packed_valid side.wellFormed false) side.capacity
  unfold replay NfaPin.validate
  rw [linked, Option.bind_some, (Validator.execution_record _ _ _ _).1,
    Validator.run_validate side.wellFormed side.reserved _ agrees,
    ← Validator.run_validate side.wellFormed side.reserved methods
      (MatchRelC3Timed.linked_calls_agree nfa side.capacity), ran]
  rfl

/-- A present outer result means that every requisite NFA replay returned.
A missing inner tag is the completed rejection of the proposed witness. -/
def replayTag (files : NfaPin.Files) : (query : Query) → Profile query → String →
    Option (Option RelationTag)
  | .single nfa, side, text => do
    let trace ← replay files nfa side.capacity text
    pure (if trace.result.exit.bit then some .accepted else none)
  | .product kind left right, (first, second), text => do
    let l ← replay files left first.capacity text
    let r ← replay files right second.capacity text
    pure (RustNfaBackend.binaryTag kind l.result.exit.bit r.result.exit.bit)

theorem replay_tag_exact {files : NfaPin.Files} {p : MatchRelA1MirDecode.Lookup}
    (pin : NfaPin.load files = some p) (query : Query) (profile : Profile query) (text : String) :
    replayTag files query profile text = some (RustNfaBackend.replayTag query profile (decode text)) := by
  cases query with
  | single nfa =>
    obtain ⟨obs, ran, tag⟩ := Validation.pinned_empty_validator_replay nfa profile text
    simp [replayTag, replay_exact pin nfa profile text obs ran, tag, Validator.record]
  | product kind left right =>
    obtain ⟨first, second⟩ := profile
    obtain ⟨l, r, ranLeft, ranRight, tag⟩ :=
      Validation.pinned_binary_validator_replay kind left right first second text
    simp [replayTag, replay_exact pin left first text l ranLeft,
      replay_exact pin right second text r ranRight, tag, Validator.record]

/-- A witness-free result checks the artifact and returns the draft untouched.
Present witnesses are independently replayed and their relation is rederived. -/
def validatePrepared (files : NfaPin.Files) (built : Prepared) (report : BackendReport) :
    Option (Except String BackendReport) :=
  match report.witness with
  | none => (NfaPin.load files).map fun _ => .ok report
  | some text => do
    let tag ← replayTag files built.query built.profile text
    pure (match tag with
      | none => .error text
      | some relation => .ok {report with relation := some relation})

theorem validate_prepared_exact {files : NfaPin.Files} {p : MatchRelA1MirDecode.Lookup}
    (pin : NfaPin.load files = some p) (built : Prepared) (report : BackendReport) :
    validatePrepared files built report = some (Validation.validate built.profile report) := by
  cases h : report.witness with
  | none => simp [validatePrepared, Validation.validate, h, pin]
  | some text =>
    simp [validatePrepared, Validation.validate, h, replay_tag_exact pin built.query built.profile text]
    rfl

theorem validate_prepared_refused {files : NfaPin.Files}
    (rejected : NfaPin.load files = none) (built : Prepared) (report : BackendReport) :
    validatePrepared files built report = none := by
  cases h : report.witness with
  | none => simp [validatePrepared, h, rejected]
  | some text =>
    cases built with
    | mk query profile =>
      cases query with
      | single nfa => simp [validatePrepared, h, replayTag, replay, NfaPin.validator_refusal rejected]
      | product kind left right =>
        obtain ⟨first, second⟩ := profile
        simp [validatePrepared, h, replayTag, replay, NfaPin.validator_refusal rejected]

theorem invalid_witness_exact {files : NfaPin.Files} {p : MatchRelA1MirDecode.Lookup}
    (pin : NfaPin.load files = some p) (built : Prepared) (report : BackendReport) (text : String)
    (present : report.witness = some text)
    (invalid : decode text ∉ RustSearchFound.witnessLanguage built.query built.profile) :
    validatePrepared files built report = some (.error text) := by
  rw [validate_prepared_exact pin, Validation.validate, present]
  have absent : RustNfaBackend.replayTag built.query built.profile (decode text) = none := by
    rw [RustNfaBackend.tag_replay_exact]
    cases h : RustSearchFound.acceptanceTag built.query built.profile
      (RustSearchFound.queryEvaluation built.query built.profile (decode text)) with
    | none => rfl
    | some tag =>
      have flag := RustSearchFound.tag_exact built.query built.profile
        (RustSearchFound.queryEvaluation built.query built.profile (decode text))
      rw [h] at flag
      exact (invalid flag.symm).elim
  simp [absent]

theorem verified_original {files : NfaPin.Files} {p : MatchRelA1MirDecode.Lookup}
    (pin : NfaPin.load files = some p) {resources : Resources} {request : QueryInput} {built : Prepared}
    (prepared : RegexAbsenceCertificate.prepare resources request = some built)
    {draft accepted : BackendReport} {text : String} (present : draft.witness = some text)
    (ran : validatePrepared files built draft = some (.ok accepted)) :
    ∃ relation, accepted.witness = some text ∧ accepted.relation = some relation ∧
      RegexWitnessCertificate.TagMeaning request (decode text) relation := by
  rw [validate_prepared_exact pin] at ran
  exact Validation.verified_original prepared present (Option.some.inj ran)

def attempt (files : NfaPin.Files) (built : Prepared) (cap deadline : Nat)
    (clock : ObservationSupply) : Option (Except String BackendReport) := do
  let result ← Search.run built.profile cap deadline clock
  validatePrepared files built (beforeValidation result)

theorem attempt_exact {files : NfaPin.Files} {p : MatchRelA1MirDecode.Lookup}
    (pin : NfaPin.load files = some p) (built : Prepared) (cap deadline : Nat)
    (clock : ObservationSupply) :
    attempt files built cap deadline clock = attemptPrepared built cap deadline clock := by
  simp [attempt, attemptPrepared, validate_prepared_exact pin]

theorem attempt_projects {files : NfaPin.Files} {p : MatchRelA1MirDecode.Lookup}
    (pin : NfaPin.load files = some p) (built : Prepared) (cap deadline wordLimit : Nat)
    (clock : ObservationSupply) (positive : 0 < cap)
    (fits : cap * RustSearchResources.fanout built.query ≤ wordLimit) :
    attempt files built cap deadline clock =
      (RustSearchDriver.run built.profile cap deadline clock).map
        (fun result => .ok (RustNfaBackend.project built.profile result)) := by
  rw [attempt_exact pin]
  unfold attemptPrepared
  rw [Search.run_exact built.profile cap deadline clock positive]
  cases ran : RustSearchDriver.run built.profile cap deadline clock with
  | none => rfl
  | some result =>
    have validated := validation_projects built.profile result (fun word found =>
      (RustSearchFound.run_found_minimum built.profile cap deadline (RustSearchResources.fanout built.query)
        wordLimit clock positive fits (RustSearchResources.outgoing_bound built.query)
        result word ran found).1)
    simp [validated]

/-- A found word reaches the linked replay in its encoded form. An accepted
return carries the tag of that replay and keeps the selected witness bytes. -/
theorem found_validation {files : NfaPin.Files} {p : MatchRelA1MirDecode.Lookup}
    (pin : NfaPin.load files = some p) {resources : Resources} {request : QueryInput} {built : Prepared}
    (prepared : RegexAbsenceCertificate.prepare resources request = some built)
    (cap deadline : Nat) (clock : ObservationSupply) (result : RustSearchDriver.Report built.query)
    (word : List Scalar) (ran : Search.run built.profile cap deadline clock = some result)
    (found : result.reason = .found word) {accepted : BackendReport}
    (returned : attempt files built cap deadline clock = some (.ok accepted)) :
    ∃ relation, accepted.witness = some (encode word) ∧ accepted.relation = some relation ∧
      replayTag files built.query built.profile (encode word) = some (some relation) ∧
      RegexWitnessCertificate.TagMeaning request word relation := by
  have present : (beforeValidation result).witness = some (encode word) := by
    simp [beforeValidation, found]
  have ranReplay : validatePrepared files built (beforeValidation result) = some (.ok accepted) := by
    simpa [attempt, ran] using returned
  obtain ⟨relation, kept, tag, meaning⟩ := verified_original pin prepared present ranReplay
  refine ⟨relation, kept, tag, ?_, (RustSearchWitness.encode_decode_witness word).1 ▸ meaning⟩
  rw [validatePrepared, present] at ranReplay
  cases h : replayTag files built.query built.profile (encode word) with
  | none => simp [h] at ranReplay
  | some verdict =>
    cases verdict with
    | none => simp [h] at ranReplay
    | some actual =>
      have same : {beforeValidation result with relation := some actual} = accepted := by
        simpa [h, present] using ranReplay
      rw [← same] at tag
      rw [Option.some.inj tag]

def finish (files : NfaPin.Files) (cfg : NativeConfig) (clock : ObservationSupply)
    (built : Prepared) : Option AnalysisReturn :=
  (attempt files built cfg.cap.toNat cfg.deadline.toNat clock).map
    (fun r => match r with | .ok report => .success report | .error text => .invalidWitness text)

theorem finish_exact {files : NfaPin.Files} {p : MatchRelA1MirDecode.Lookup}
    (pin : NfaPin.load files = some p) (cfg : NativeConfig) (clock : ObservationSupply) (built : Prepared) :
    finish files cfg clock built = SourceRelation.finish cfg clock built := by
  simp [finish, SourceRelation.finish, attempt_exact pin]
  rfl

/-- Both stages obtain the analysis text and independent validator from the
same library artifact. The successful and error continuations are preserved. -/
def analyzeBinary (files : NfaPin.Files) (route : Route) (cfg : NativeConfig)
    (kind : ProductQuery) (left right : String) (leftReserve rightReserve : Resources)
    (clock : ObservationSupply) : Option AnalysisReturn := do
  let _ ← NfaPin.load files
  let mir ← String.fromUTF8? files.mir
  if gate mir route cfg then
    match parsePair cfg left right with
    | .error failure => some (.frontend failure)
    | .ok trees => (buildPair kind leftReserve rightReserve trees).bind (finish files cfg clock)
  else none

def analyzeEmpty (files : NfaPin.Files) (route : Route) (cfg : NativeConfig)
    (pattern : String) (reserve : Resources) (clock : ObservationSupply) : Option AnalysisReturn := do
  let _ ← NfaPin.load files
  let mir ← String.fromUTF8? files.mir
  if gate mir route cfg then
    match Parse.run cfg pattern with
    | .error failure => some (.frontend (frontendFailure .regex failure))
    | .ok tree => (buildOne reserve tree).bind (finish files cfg clock)
  else none

theorem binary_exact {files : NfaPin.Files} {p : MatchRelA1MirDecode.Lookup} {mir : String}
    (pin : NfaPin.load files = some p) (mirExact : files.mir = mir.toUTF8)
    (route : Route) (cfg : NativeConfig) (kind : ProductQuery) (left right : String)
    (leftReserve rightReserve : Resources) (clock : ObservationSupply) :
    analyzeBinary files route cfg kind left right leftReserve rightReserve clock =
      SourceRelation.analyzeBinary mir route cfg kind left right leftReserve rightReserve clock := by
  have captured : String.fromUTF8? files.mir = some mir :=
    (MatchJSON.utf8_iff _ _).mpr mirExact
  simp [analyzeBinary, SourceRelation.analyzeBinary, pin, captured, finish_exact pin]
  rfl

theorem empty_exact {files : NfaPin.Files} {p : MatchRelA1MirDecode.Lookup} {mir : String}
    (pin : NfaPin.load files = some p) (mirExact : files.mir = mir.toUTF8)
    (route : Route) (cfg : NativeConfig) (pattern : String) (reserve : Resources)
    (clock : ObservationSupply) :
    analyzeEmpty files route cfg pattern reserve clock =
      SourceRelation.analyzeEmpty mir route cfg pattern reserve clock := by
  have captured : String.fromUTF8? files.mir = some mir :=
    (MatchJSON.utf8_iff _ _).mpr mirExact
  simp [analyzeEmpty, SourceRelation.analyzeEmpty, pin, captured, finish_exact pin]
  rfl

end RegexRel.SourceRelation.PinnedValidation
