module
public import RegexRel.SourceMatch.Fix04.Route

public import RegexRel.SourceRelation.Checked.Workers
public import RegexRel.SourceRelation.Decision
public import RegexRel.SourceRelation.PinnedValidation
public import RegexRel.SourceRelation.SourceBridgeSelector

@[expose] public section
namespace RegexRel.SourceRelation.Checked

open SourceMatch
open Canonical (Context Room preflight)
open RelationModel (Request Complete)
open RegexAbsenceCertificate (Prepared prepare)
open RegexScalarCodec (QueryInput)
open RustNfaBackend (BackendReport)
open RustSearchMachine (Query)
open RustSearchFound (RelationTag)

abbrev Workers := (query : Query) → Worker query

/-- Use the report returned by the selected worker as the input to the
artifact-based witness validator, preserving its error continuation. -/
def finish (workers : Workers) (ctx : Context) (built : Prepared) : Option AnalysisReturn := do
  let found ← workers built.query built.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock
  let checked ← PinnedValidation.validatePrepared ctx.pin.files.builtin.publicFiles.nfa
    built (beforeValidation found)
  pure (match checked with
    | .ok report => .success report
    | .error text => .invalidWitness text)

/-- The canonical selector supplies the receiver for the reviewed frontend,
and the selected worker consumes the resulting prepared graphs. -/
def analyze (workers : Workers) (ctx : Context) (x : Request) : Option AnalysisReturn := do
  let selector ← SourceBridgeSelector.decode SourceMatch.Fix04.runner
  let route ← selector.resolve ctx.route
  if gate ctx.pin.mir route ctx.cfg then
    match x with
    | .empty pattern =>
      match SourceMatch.Parse.run ctx.cfg pattern with
      | .error error => some (.frontend (frontendFailure .regex error))
      | .ok tree => (buildOne ctx.first tree).bind (finish workers ctx)
    | .pair kind left right =>
      match parsePair ctx.cfg left right with
      | .error error => some (.frontend error)
      | .ok trees => (buildPair kind ctx.first ctx.second trees).bind (finish workers ctx)
  else none

/-- Admit the library image once before selecting and running its worker. -/
def analyzePinned (ctx : Context) (x : Request) : Option AnalysisReturn := do
  let image ← Checked.decode ctx.pin.mir
  analyze (fun _ => execute image) ctx x

theorem finish_exact {workers : Workers} (refines : ∀ query, (workers query).Refines)
    (ctx : Context) (built : Prepared) :
    finish workers ctx built = SourceRelation.finish ctx.cfg ctx.clock built := by
  have nfa := SourceMatch.Fix04.ProcessPin.nfa_bound ctx.pin.loaded
  unfold finish SourceRelation.finish attemptPrepared
  rw [refines built.query built.profile _ _ _ ctx.accepted.2.2]
  cases Search.run built.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock with
  | none => rfl
  | some found =>
    simp [PinnedValidation.validate_prepared_exact nfa]
    rfl

theorem analyze_exact {workers : Workers} (refines : ∀ query, (workers query).Refines)
    (ctx : Context) (x : Request) :
    analyze workers ctx x = Canonical.analyze ctx x := by
  have selected := (SourceBridgeSelector.selector_resolves ctx.route).mpr ctx.accepted.1
  have choice : SourceBridgeSelector.canonicalProgram.resolve ctx.route = some ctx.route :=
    selected.trans (congrArg some ctx.accepted.1.symm)
  have returned : finish workers ctx = SourceRelation.finish ctx.cfg ctx.clock :=
    funext (finish_exact refines ctx)
  cases x <;>
    simp only [analyze, SourceBridgeSelector.checked_selector, choice, Bind.bind, Option.bind,
      Canonical.analyze, analyzeEmpty, analyzeBinary, returned] <;> rfl

structure AnalysisResult (workers : Workers) (ctx : Context) (x : Request)
    (q : QueryInput) (built : Prepared) (report : BackendReport) : Prop where
  prepared : preflight ctx x = some built
  returned : analyze workers ctx x = some (.success report)
  complete : Complete ctx.cfg.policy x built ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock report
  certificate : ∀ (word : List Scalar) (tag : RelationTag),
    (report.witness.map RustSearchWitness.decode = some word ∧ report.relation = some tag) ↔
      RelationModel.Fit built.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock ∧
      word ∈ Request.target ctx.cfg.policy x ∧
      (∀ other ∈ Request.target ctx.cfg.policy x, RustSearchOrder.Shortlex word other) ∧
      RegexWitnessCertificate.TagMeaning q word tag
  execution : ∃ actual initial,
    workers built.query built.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock = some actual ∧
    RustSearchDriver.DriverTrace built.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock
      initial 0 actual ∧
    PollPrefix ctx.clock ctx.cfg.deadline.toNat 0 actual.after.observations (Stop.timedOut actual.reason) ∧
    PinnedValidation.validatePrepared ctx.pin.files.builtin.publicFiles.nfa built
      (beforeValidation actual) = some (.ok report)

theorem canonical_analysis_complete {workers : Workers} (refines : ∀ query, (workers query).Refines)
    (ctx : Context) (x : Request) {q : QueryInput} {built : Prepared}
    (same : ctx.second = ctx.first)
    (wide : 1 ≤ ctx.cfg.policy.wordMax) (repeatFits : ctx.cfg.policy.maxRepeat ≤ ctx.cfg.policy.wordMax)
    (read : RelationModel.parse ctx.cfg.policy x = .ok q)
    (compiled : prepare ctx.first q = some built) (room : Room ctx built) :
    ∃ report, AnalysisResult workers ctx x q built report := by
  let report := RelationModel.evaluate built ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock
  obtain ⟨prepared, returned⟩ := Canonical.prepared_execution same read compiled room
  have release : RelationModel.release ctx.cfg.policy ctx.first x ctx.cfg.cap.toNat
      ctx.cfg.deadline.toNat ctx.clock = .ok report :=
    RelationModel.release_ok_iff.mpr ⟨q, built, read, compiled, rfl⟩
  obtain ⟨actualQuery, actualInput, readActual, compiledActual, complete⟩ :=
    RelationModel.release_complete wide repeatFits release
  have sameQuery := Except.ok.inj (readActual.symm.trans read)
  subst actualQuery
  have sameInput := Option.some.inj (compiledActual.symm.trans compiled)
  subst actualInput
  refine ⟨report, prepared, (analyze_exact refines ctx x).trans returned, complete,
    RelationModel.certificate_iff complete compiled, ?_⟩
  obtain ⟨actual, initial, ran, _, _, _, _, trace⟩ :=
    Worker.terminates (refines built.query) built.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
      MatchRelG3CliEndpoint.wordMax ctx.clock ctx.accepted.2.2 room
  have typed := (Worker.typed_exact (refines built.query) built.profile ctx.cfg.cap.toNat
    ctx.cfg.deadline.toNat ctx.clock ctx.accepted.2.2).symm.trans ran
  have projected :=
    validation_projects built.profile actual (fun word found =>
      (Worker.found_minimum (refines built.query) built.profile ctx.cfg.cap.toNat
        ctx.cfg.deadline.toNat ctx.clock ctx.accepted.2.2 actual ran word found).1)
  have stopped := Worker.first_clock_stop (refines built.query) built.profile ctx.cfg.cap.toNat
    ctx.cfg.deadline.toNat ctx.clock ctx.accepted.2.2 actual ran
  refine ⟨actual, initial, ran, trace, stopped, ?_⟩
  rw [PinnedValidation.validate_prepared_exact (SourceMatch.Fix04.ProcessPin.nfa_bound ctx.pin.loaded), projected]
  simp [report, RelationModel.evaluate, typed]

theorem pinned_analysis_complete (ctx : Context) (x : Request) {image : Image}
    (admitted : Checked.decode ctx.pin.mir = some image) {q : QueryInput} {built : Prepared}
    (same : ctx.second = ctx.first)
    (wide : 1 ≤ ctx.cfg.policy.wordMax) (repeatFits : ctx.cfg.policy.maxRepeat ≤ ctx.cfg.policy.wordMax)
    (read : RelationModel.parse ctx.cfg.policy x = .ok q)
    (compiled : prepare ctx.first q = some built) (room : Room ctx built) :
    ∃ report, analyzePinned ctx x = some (.success report) ∧
      AnalysisResult (fun _ => execute image) ctx x q built report := by
  obtain ⟨report, correct⟩ := canonical_analysis_complete (worker_refines admitted) ctx x
    same wide repeatFits read compiled room
  refine ⟨report, ?_, correct⟩
  simpa [analyzePinned, admitted] using correct.returned

theorem includes_analysis_iff {workers : Workers} (refines : ∀ query, (workers query).Refines)
    (ctx : Context) (left right : String) {q : QueryInput} {built : Prepared}
    (same : ctx.second = ctx.first)
    (wide : 1 ≤ ctx.cfg.policy.wordMax) (repeatFits : ctx.cfg.policy.maxRepeat ≤ ctx.cfg.policy.wordMax)
    (read : RelationModel.parse ctx.cfg.policy (.pair .inclusion left right) = .ok q)
    (compiled : prepare ctx.first q = some built) (room : Room ctx built) :
    ∃ report, AnalysisResult workers ctx (.pair .inclusion left right) q built report :=
  canonical_analysis_complete refines ctx _ same wide repeatFits read compiled room

theorem overlap_analysis_iff {workers : Workers} (refines : ∀ query, (workers query).Refines)
    (ctx : Context) (left right : String) {q : QueryInput} {built : Prepared}
    (same : ctx.second = ctx.first)
    (wide : 1 ≤ ctx.cfg.policy.wordMax) (repeatFits : ctx.cfg.policy.maxRepeat ≤ ctx.cfg.policy.wordMax)
    (read : RelationModel.parse ctx.cfg.policy (.pair .overlap left right) = .ok q)
    (compiled : prepare ctx.first q = some built) (room : Room ctx built) :
    ∃ report, AnalysisResult workers ctx (.pair .overlap left right) q built report :=
  canonical_analysis_complete refines ctx _ same wide repeatFits read compiled room

theorem equivalent_analysis_iff {workers : Workers} (refines : ∀ query, (workers query).Refines)
    (ctx : Context) (left right : String) {q : QueryInput} {built : Prepared}
    (same : ctx.second = ctx.first)
    (wide : 1 ≤ ctx.cfg.policy.wordMax) (repeatFits : ctx.cfg.policy.maxRepeat ≤ ctx.cfg.policy.wordMax)
    (read : RelationModel.parse ctx.cfg.policy (.pair .equivalence left right) = .ok q)
    (compiled : prepare ctx.first q = some built) (room : Room ctx built) :
    ∃ report, AnalysisResult workers ctx (.pair .equivalence left right) q built report :=
  canonical_analysis_complete refines ctx _ same wide repeatFits read compiled room

theorem empty_analysis_iff {workers : Workers} (refines : ∀ query, (workers query).Refines)
    (ctx : Context) (pattern : String) {q : QueryInput} {built : Prepared}
    (wide : 1 ≤ ctx.cfg.policy.wordMax) (repeatFits : ctx.cfg.policy.maxRepeat ≤ ctx.cfg.policy.wordMax)
    (read : RelationModel.parse ctx.cfg.policy (.empty pattern) = .ok q)
    (compiled : prepare ctx.first q = some built) (room : Room ctx built) :
    ∃ report, AnalysisResult workers ctx (.empty pattern) q built report := by
  -- A one-operand request uses the first reserve throughout.
  let unaryCtx := {ctx with second := ctx.first}
  have row := canonical_analysis_complete refines unaryCtx (.empty pattern) rfl
    wide repeatFits read compiled room
  obtain ⟨report, outcome⟩ := row
  exact ⟨report, outcome.prepared, outcome.returned, outcome.complete, outcome.certificate, outcome.execution⟩

end RegexRel.SourceRelation.Checked
