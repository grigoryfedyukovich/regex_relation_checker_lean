module

public import RegexRel.SourceRelation.Checked.CallRoute
public import RegexRel.SourceMatch.Trust.IterationRoute

/-!
Use the checked byte iterator at each emitted `Nfa::matches` call of the
relation validators. The validation sites select the original compiled
operands and classify the resulting bits. The caller obtains the draft from
the actual worker and consumes the classified report through its decoded
success or invalid-witness continuation.
-/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.OriginalValidation

open SourceMatch
open RelationModel (Request)
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open RustSearchMachine (Query Profile)
open RustNfaArena (Nfa)
open RustNfaBackend (BackendReport)
open RustSearchFound (RelationTag)

structure Image (mir : String) where
  sites : WitnessReplay.Program mir
  iterator : Trust.IterationRoute.Certificate mir

def decode (mir : String) : Option (Image mir) := do
  return ⟨← WitnessReplay.decode mir, ← Trust.IterationRoute.decode mir⟩

variable {mir : String}

def member (p : Image mir) (g : Nfa) (side : RustSearchMachine.Side g) (text : String) :
    Option Bool :=
  Trust.IterationRoute.replay p.iterator side.capacity g text

theorem member_exact (p : Image mir) (g : Nfa) (side : RustSearchMachine.Side g) (text : String) :
    member p g side text = WitnessReplay.replay p.sites g side text := by
  simp only [member, Trust.IterationRoute.replay_exact, WitnessReplay.replay, Trust.replayFromMatches,
    Trust.certified_matches_control]
  rw [Validator.run_validate side.wellFormed side.reserved _
    (Trust.EdgeRoute.methods_agree p.iterator.edges g side.capacity),
    Validator.run_validate side.wellFormed side.reserved _
      (WitnessReplay.methods_agree p.sites g side.capacity)]

/-- Every admitted membership call returns the bit from the actual byte
iterator and its releases on that graph. -/
theorem member_observed (p : Image mir) (g : Nfa) (side : RustSearchMachine.Side g) (text : String) :
    ∃ o : MatchRelA4.Observation,
      (Trust.IterationRoute.checked p.iterator g side.capacity text).result =
        some (MatchRelA4Matches.resultOf 0 o) ∧
      member p g side text = some o.exit.bit ∧ Validator.Observed text o ∧
      (o.exit.bit = true ↔ RustSearchWitness.decode text ∈
        (RustNfaArena.interpret g side.wellFormed).toMathlib.accepts) := by
  obtain ⟨o, ⟨_, returned, meaning, seen⟩, _⟩ :=
    Trust.checked_canonical_validator_refines_mir p.iterator.validator side.wellFormed side.reserved
      (Trust.EdgeRoute.methods p.iterator.edges)
      (Trust.EdgeRoute.methods_agree p.iterator.edges g side.capacity) text
  rw [← Trust.IterationRoute.checked_matches p.iterator] at returned
  refine ⟨o, returned, ?_, seen, meaning⟩
  rw [member, Trust.IterationRoute.replay, returned]
  simp [MatchRelA4Matches.result_observes]

/-- Candidate site edits can be interpreted here. Only the canonical sites
can be joined to the iterator in an admitted image. -/
def simulate (p : Image mir) (sites : WitnessReplay.Sites) :
    (q : Query) → Profile q → BackendReport → Option WitnessReplay.Trace
  | .single g, side, report => WitnessReplay.unary sites (member p g side) report
  | .product kind l r, (left,right), report =>
    WitnessReplay.binary sites p.sites.product.classifier kind
      (fun arg => match arg with | .left => member p l left | .right => member p r right) report

def execute (p : Image mir) (built : Prepared) (report : BackendReport) :
    Option WitnessReplay.Trace :=
  simulate p p.sites.sites built.query built.profile report

theorem execute_exact (p : Image mir) (built : Prepared) (report : BackendReport) :
    execute p built report = WitnessReplay.execute p.sites built report := by
  rcases built with ⟨q, profile⟩
  cases q with
  | single g =>
    have same := funext (member_exact p g profile)
    simp only [execute, simulate, WitnessReplay.execute, WitnessReplay.simulate, same]
  | product kind l r =>
    rcases profile with ⟨left, right⟩
    have same : (fun arg : Product.Operand => match arg with
          | .left => member p l left
          | .right => member p r right) =
        (fun arg : Product.Operand => match arg with
          | .left => WitnessReplay.replay p.sites l left
          | .right => WitnessReplay.replay p.sites r right) := by
      funext arg text
      cases arg <;> apply member_exact
    simp only [execute, simulate, WitnessReplay.execute, WitnessReplay.simulate, same]
    rfl

def validate (p : Image mir) (built : Prepared) (report : BackendReport) :
    Option (Except String BackendReport) :=
  (execute p built report).map WitnessReplay.Trace.result

theorem validate_exact (p : Image mir) (built : Prepared) (report : BackendReport) :
    validate p built report = WitnessReplay.validatePrepared p.sites built report := by
  rw [validate, execute_exact]
  rfl

theorem validator_substitution (p q : WitnessReplay.Program mir) (built : Prepared)
    (report : BackendReport) :
    WitnessReplay.validatePrepared p built report = WitnessReplay.validatePrepared q built report := by
  rw [WitnessReplay.validate_prepared_exact, WitnessReplay.validate_prepared_exact]

/-- The classified tag reflects the original ordered operands, including
the direction of an Equivalent witness. Failure retains the exact word. -/
def Classification (input : QueryInput) (text : String) (trace : WitnessReplay.Trace) : Prop :=
  let word := RustSearchWitness.decode text
  trace.dropped = trace.refreshed ∧
  (trace.refreshed = true ↔ word ∈ RegexAbsenceCertificate.counterexampleLanguage input) ∧
  (trace.diagnostic.isSome = true ↔ word ∉ RegexAbsenceCertificate.counterexampleLanguage input) ∧
  (trace.result = .error text ↔ word ∉ RegexAbsenceCertificate.counterexampleLanguage input) ∧
  (∀ tag, trace.result.toOption.bind BackendReport.relation = some tag ↔
    RegexWitnessCertificate.TagMeaning input word tag)

theorem classified (p : Image mir) {rs : RustNfaArena.Resources}
    {input : QueryInput} {built : Prepared} {report : BackendReport} {text : String}
    {trace : WitnessReplay.Trace}
    (prepared : RegexAbsenceCertificate.prepare rs input = some built)
    (present : report.witness = some text) (ran : execute p built report = some trace) :
    Classification input text trace := by
  rw [execute_exact] at ran
  exact WitnessReplay.original_replay_iff p.sites prepared present ran


/-- The decoded caller's error continuation returns the original rejected
word, with no successful classification or relation write. -/
theorem invalid_word_return (image : Image mir) {cli : String} {call : CallRoute.Program}
    {rs : RustNfaArena.Resources} {input : QueryInput} {built : Prepared}
    {report : BackendReport} {text : String} {trace : WitnessReplay.Trace}
    (calls : CallRoute.decode mir cli = some call) (x : Request)
    (prepared : RegexAbsenceCertificate.prepare rs input = some built)
    (present : report.witness = some text) (ran : execute image built report = some trace)
    (invalid : RustSearchWitness.decode text ∉ RegexAbsenceCertificate.counterexampleLanguage input) :
    (validate image built report).bind (CallRoute.unwind call x) = some (.invalidWitness text) := by
  have rejected := (classified image prepared present ran).2.2.2.1.mpr invalid
  simp only [validate, ran, Option.map_some, Option.bind_some, rejected, CallRoute.unwind_exact calls]

theorem unary_calls (p : Image mir) (g : Nfa) (side : RustSearchMachine.Side g)
    (report : BackendReport) (text : String) (present : report.witness = some text) :
    ∃ bit, member p g side text = some bit ∧
      execute p ⟨.single g,side⟩ report = some (WitnessReplay.unaryExit report text bit bit) := by
  obtain ⟨bit, got, _, ran⟩ := WitnessReplay.unary_observation p.sites g side report text present
  exact ⟨bit, (member_exact p g side text).trans got, (execute_exact p _ _).trans ran⟩

theorem pair_calls (p : Image mir) (kind : RustSearchMachine.ProductQuery) (l r : Nfa)
    (left : RustSearchMachine.Side l) (right : RustSearchMachine.Side r)
    (report : BackendReport) (text : String) (present : report.witness = some text) :
    ∃ a b, member p l left text = some a ∧ member p r right text = some b ∧
      execute p ⟨.product kind l r,(left,right)⟩ report =
        some (WitnessReplay.pairExit report text .left .right a b
          (RustNfaBackend.binaryTag kind a b)) := by
  obtain ⟨a,b,first,last,_,ran⟩ := WitnessReplay.binary_observation p.sites kind l r left right report text present
  exact ⟨a,b,(member_exact p l left text).trans first,(member_exact p r right text).trans last,
    (execute_exact p _ _).trans ran⟩

def validateRun (p : Image mir) (built : Prepared) (cap : Nat)
    (worker : RustSearchDriver.Report built.query) : Option (Except String BackendReport) := do
  let raw ← WitnessReplay.draft (WitnessReplay.allowance cap) worker
  validate p built raw

theorem validate_run_projects (p : Image mir) (built : Prepared) {image : Checked.Image}
    {cap deadline : Nat} {clock : RustSearchExpand.ObservationSupply}
    {worker : RustSearchDriver.Report built.query}
    (admitted : Checked.decode mir = some image) (positive : 0 < cap)
    (ran : Checked.execute image built.profile cap deadline clock = some worker) :
    validateRun p built cap worker = some (.ok (RustNfaBackend.project built.profile worker)) := by
  simp only [validateRun, validate_exact]
  exact WitnessReplay.validate_run_projects p.sites built admitted positive ran

/-- Replace only the validator in the decoded caller. All call-slot and
continuation checks remain present. -/
def finish (ctx : Canonical.Context) (pg : CommandTrace.Program ctx.pin)
    (p : CallRoute.Program) (image : Image ctx.pin.mir) (viaCLI : Bool)
    (x : Request) (built : Prepared) : Option AnalysisReturn := do
  if CallRoute.workerSlots p viaCLI x ≠ some (CallRoute.operands x) then none else
  let found ← Pipeline.workers pg.pipeline built.query built.profile ctx.cfg.cap.toNat
    ctx.cfg.deadline.toNat ctx.clock
  if CallRoute.reportSlots p x ≠ some (CallRoute.reportArgs x) then none else
  let draft ← CallRoute.draft p (WitnessReplay.allowance ctx.cfg.cap.toNat) found
  if CallRoute.validatorSlots p x ≠ some (CallRoute.validatorArgs x) then none else
  let result ← validate image built draft
  CallRoute.unwind p x result

theorem finish_exact (ctx : Canonical.Context) (pg : CommandTrace.Program ctx.pin)
    (p : CallRoute.Program) (image : Image ctx.pin.mir) (viaCLI : Bool) (x : Request) (built : Prepared) :
    finish ctx pg p image viaCLI x built = CallRoute.finish ctx pg p viaCLI x built := by
  simp only [finish, CallRoute.finish, validate_exact,
    validator_substitution image.sites pg.pipeline.validator]

def runBody (ctx : Canonical.Context) (pg : CommandTrace.Program ctx.pin)
    (p : CallRoute.Program) (image : Image ctx.pin.mir) (viaCLI : Bool)
    (x : Request) : Option AnalysisReturn := do
  let request ← CallRoute.entry p x
  match ← CallRoute.read p pg.pipeline.parser ctx.cfg request with
  | .error error => return .frontend error
  | .ok input =>
    let built ← CallRoute.build p pg.pipeline.base.frontend ctx.first input
    if Resource.prepareCheck ctx.cfg.cap.toNat built then finish ctx pg p image viaCLI request built
    else none

theorem body_exact (ctx : Canonical.Context) (pg : CommandTrace.Program ctx.pin)
    (p : CallRoute.Program) (image : Image ctx.pin.mir) (viaCLI : Bool) (x : Request) :
    runBody ctx pg p image viaCLI x = CallRoute.runBody ctx pg p viaCLI x := by
  simp only [runBody, CallRoute.runBody, finish_exact]
  rfl

def analyze (ctx : Canonical.Context) (pg : CommandTrace.Program ctx.pin)
    (p : CallRoute.Program) (image : Image ctx.pin.mir) (x : Request) : Option AnalysisReturn := do
  if CallRoute.accepts p ctx.route ctx.cfg then
    let input ← CallRoute.dispatch p x
    let result ← runBody ctx pg p image true input
    CallRoute.resume p result
  else none

def direct (ctx : Canonical.Context) (pg : CommandTrace.Program ctx.pin)
    (p : CallRoute.Program) (image : Image ctx.pin.mir) (x : Request) : Option AnalysisReturn := do
  let input ← CallRoute.convenience p x
  runBody ctx pg p image false input

theorem analyze_exact (ctx : Canonical.Context) (pg : CommandTrace.Program ctx.pin)
    (p : CallRoute.Program) (image : Image ctx.pin.mir) (x : Request) :
    analyze ctx pg p image x = CallRoute.analyze ctx pg p x := by
  simp only [analyze, CallRoute.analyze, body_exact]

theorem direct_exact (ctx : Canonical.Context) (pg : CommandTrace.Program ctx.pin)
    (p : CallRoute.Program) (image : Image ctx.pin.mir) (x : Request) :
    direct ctx pg p image x = CallRoute.direct ctx pg p x := by
  simp only [direct, CallRoute.direct, body_exact]

structure Qualified (ctx : Canonical.Context) (pg : CommandTrace.Program ctx.pin)
    (p : CallRoute.Program) (image : Image ctx.pin.mir) (x : Request)
    (input : QueryInput) (built : Prepared) (report : BackendReport) : Prop where
  route : CallRoute.Qualified ctx pg p x input built report (Request.holds ctx.cfg.policy x)
  cli : analyze ctx pg p image x = some (.success report)
  library : direct ctx pg p image x = some (.success report)
  validated : ∃ worker initial validation,
    Pipeline.workers pg.pipeline built.query built.profile ctx.cfg.cap.toNat
      ctx.cfg.deadline.toNat ctx.clock = some worker ∧
    RustSearchDriver.DriverTrace built.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock
      initial 0 worker ∧
    CallRoute.draft p (WitnessReplay.allowance ctx.cfg.cap.toNat) worker =
      some (beforeValidation worker) ∧
    execute image built (beforeValidation worker) = some validation ∧
    validation.result = .ok report ∧
    ∀ text, (beforeValidation worker).witness = some text → Classification input text validation

/-- The four caller routes share this statement. The accepted frontend
binds the original text, and the returned report carries the word from
the same worker state that the checked validator consumed. -/
theorem qualified {ctx : Canonical.Context} {pg : CommandTrace.Program ctx.pin}
    {p : CallRoute.Program} (image : Image ctx.pin.mir) {x : Request}
    {input : QueryInput} {built : Prepared}
    (calls : CallRoute.decode ctx.pin.mir pg.cli = some p)
    (width : Observed.InRange x) (same : ctx.second = ctx.first)
    (source : Trust.Frontend.checked pg.pipeline.base.frontend ctx.cfg ctx.first x = some (input,built)) :
    ∃ report, Qualified ctx pg p image x input built report := by
  obtain ⟨report, route⟩ := CallRoute.qualified calls width same source
  obtain ⟨worker,initial,ran,steps,_,draft,checked⟩ := route.owned
  have replayed : validate image built (beforeValidation worker) = some (.ok report) := by
    rw [validate_exact, validator_substitution image.sites pg.pipeline.validator]
    exact checked
  obtain ⟨validation,run,correct⟩ := Option.map_eq_some_iff.mp replayed
  have prepared := ((Trust.Frontend.checked_iff _ _ _ _ _ _ width).mp source).2.1
  exact ⟨report,route,(analyze_exact ctx pg p image x).trans route.cliCall,
    (direct_exact ctx pg p image x).trans route.directCall,
    worker,initial,validation,ran,steps,draft,run,correct,
    fun _ present => classified image prepared present run⟩

end RegexRel.SourceRelation.Checked.OriginalValidation
