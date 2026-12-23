module

public import RegexRel.Fix04Release
public import RegexRel.SourceMatch.Decision
public import RegexRel.SourceMatch.SizeLayout

/-! Guarded relation analysis and publication.

The composed entries take the build charge from the supplied clock prefix
and choose a graph reserve from the guarded query. Accepted paths reuse
the checked builder, search, validator and report continuations. Their
worker certificates and clock conditions use the reduced deadline.
The report fields and renderer use the caller's original settings.

The refusal conclusions identify the first issue and return it as a
typed value. The build refusal fields are specified by `Guarded.reportOf`.
Linking the guarded composition to the compiled callers, and turning
those typed issues into diagnostics and output traces, require separate
proofs. Search counter preflight, publication budget and compatible
clock readings remain service conditions on accepted paths. -/

@[expose] public section

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

namespace RegexRel.SourceRelation.Checked.GuardRelease

open SourceMatch SourceMatch.Trust
open BuilderDispatch (Memory)
open MatchRelG3RawNfa (NativeConfig)
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open RustNfaBackend (BackendReport project)
open RelationModel (Request)
open ClockSites (Reading)
open JoinedCommand (base)
open MatchRelG3ConfigFile (Services)
open MatchRelG3CliEndpoint (Format)
open CanonicalProcess (Result opts)

variable {pin : Canonical.Capture} {pg : CommandTrace.Program pin} {m : Memory}

def buildMillis (events : List Clock.Event) : Nat :=
  match Clock.readPrefix events with
  | some (head, _) => head.building.millis
  | none => 0

theorem build_millis (t : Clock.Trace) (tail : List Clock.Event) :
    buildMillis (t.events ++ tail) = t.frontend.building.millis := by
  simp only [buildMillis, Clock.Trace.events, List.append_assoc, Clock.readPrefix_events]

theorem read_build_millis (t : Clock.Trace) (tail : List Reading) :
    Guarded.buildTime (ClockSites.readings t ++ tail) = t.frontend.building.millis := by
  unfold Guarded.buildTime
  rw [List.map_append, ClockSites.erase]
  exact build_millis t (tail.map Reading.event)

theorem source_widths {cfg : NativeConfig} {x : Request}
    (scope : Scope.Canonical cfg (Guarded.texts x)) : FrontendStorage.widths x = true := by
  have one {t : String} (mem : t ∈ Guarded.texts x) : SourceMatch.Resource.parserGuard t = true := by
    have bytes := scope.bytes t mem
    have slots := SourceMatch.Resource.scalar_slots_le_bytes t
    apply SourceMatch.Resource.parserGuard_iff.mpr
    apply (Parse.ready_iff t).mpr
    unfold SourceMatch.Resource.scalarSlots at slots
    unfold MatchRelB2MirSafety.sliceLimit
    exact ⟨by omega, by omega⟩
  cases x with
  | empty t => exact one (by simp [Guarded.texts])
  | pair k l r =>
    exact (Bool.and_eq_true _ _).mpr ⟨one (by simp [Guarded.texts]), one (by simp [Guarded.texts])⟩

def resume (p : TextPreparation.Image pg) (bytes : ByteWitness.Image pin.mir pg.cli)
    (cfg worker : NativeConfig) (viaCLI : Bool) (header : ByteArray) (args : List String)
    (x : Request) (q : QueryInput) (b : Prepared) (events : List Clock.Event) :
    Option CanonicalAnalysis.Exit := do
  let seen ← AnalysisSearch.observe pg.pipeline b worker.cap.toNat worker.deadline.toNat events
  let selected := TextEntry.expected viaCLI x
  let _ ← TextEntry.report p.selection selected
  let returned ← AnalysisSearch.finish pg.pipeline.base.image bytes viaCLI header args x
    cfg.settings b worker.cap.toNat seen
  return .returned ⟨selected,q,b⟩ seen returned

def analyze (im : NestedCommand.Image pin) (m : Memory) (p : TextPreparation.Image pg)
    (bytes : ByteWitness.Image pin.mir pg.cli) (route : Route) (cfg : NativeConfig)
    (viaCLI : Bool) (header : ByteArray) (args : List String)
    (x : Request) (events : List Clock.Event) :
    Option (Except Guarded.Issue CanonicalAnalysis.Exit) := do
  let _ ← TextEntry.select p.selection route cfg viaCLI x
  match Guarded.prepare cfg x (buildMillis events) with
  | .error issue => return .error issue
  | .ok ready =>
    let b ← BlockCommand.build im.blocks m p (FrontendStorage.reserve ready.query) ready.query
    guard (Resource.prepareCheck ready.worker.cap.toNat b)
    let returned ← resume p bytes cfg ready.worker viaCLI header args x ready.query b events
    return .ok returned

theorem resume_complete (p : TextPreparation.Image pg) (bytes : ByteWitness.Image pin.mir pg.cli)
    (cfg worker : NativeConfig) (header : ByteArray) (args : List String)
    (x : Request) (q : QueryInput) (b : Prepared) (rs : RustNfaArena.Resources)
    (t : Clock.Trace) (tail : List Clock.Event)
    (positive : 0 < worker.cap.toNat) (safe : Resource.prepareCheck worker.cap.toNat b = true)
    (parsed : RelationModel.parse worker.policy x = .ok q)
    (built : RegexAbsenceCertificate.prepare rs q = some b)
    (valid : t.valid = true) (shape : CommandSchedule.Matches b worker.cap.toNat worker.deadline.toNat t) :
    ∃ seen : Observed.Run b, ∃ reply : BackendReport,
      seen.timed.trace = t ∧ seen.timed.remaining = tail ∧
      AnalysisSearch.Certified pg.pipeline bytes header args x worker q b (t.events ++ tail) seen reply ∧
      resume p bytes cfg worker false header args x q b (t.events ++ tail) =
        some (.returned ⟨TextEntry.expected false x,q,b⟩ seen
          (.direct (.ok (reply,ReportReturn.measuredFields x cfg.settings b reply t.phases)))) ∧
      resume p bytes cfg worker true header args x q b (t.events ++ tail) =
        some (.returned ⟨TextEntry.expected true x,q,b⟩ seen
          (.publish reply (ReportReturn.measuredFields x cfg.settings b reply t.phases) 99)) := by
  obtain ⟨seen,ran,same,unread⟩ := NestedAnalysis.measured pg worker b t tail positive safe valid shape
  let reply := project b.profile seen.timed.worker
  have cert := AnalysisSearch.certified pg.pipeline bytes header args x worker rs positive safe parsed built ran
  have observed := (AnalysisSearch.observe_exact pg.pipeline b _ _ _ safe).symm.trans ran
  have room := Resource.preflight_implies_transition_room worker.cap.toNat b safe
  obtain ⟨direct,cli⟩ := AnalysisSearch.finish_exact pg.pipeline.base.worker bytes header args x
    cfg.settings b positive room observed
  refine ⟨seen,reply,same,unread,cert,?_,?_⟩
  · simp only [resume,ran,TextEntry.report_exact,Bind.bind,Option.bind_some,direct,same] <;> rfl
  · simp only [resume,ran,TextEntry.report_exact,Bind.bind,Option.bind_some,cli,same] <;> rfl

def analysisServices (ready : Guarded.Ready) (t : Clock.Trace) : Prop :=
  let rs := FrontendStorage.reserve ready.query
  Resource.preflight ready.worker.cap.toNat rs ready.query = true ∧ t.valid = true ∧
    ∀ b, RegexAbsenceCertificate.prepare rs ready.query = some b →
      CommandSchedule.Matches b ready.worker.cap.toNat ready.worker.deadline.toNat t

def publicationServices (io : Emit.Service) (l : SourceDelivery.Launch)
    (raw : List Reading) (ready : Guarded.Ready) : Prop :=
  let q := ready.query
  let rs := FrontendStorage.reserve q
  Resource.preflight l.val.cfg.cap.toNat rs q = true ∧
    ∀ b, RegexAbsenceCertificate.prepare rs q = some b →
      BudgetedOutput.budget (base pin io l) NativeStorage.policy l.val.fields.request q b < 2^64 ∧
      CommandSchedule.Admits b ready.worker.cap.toNat ready.worker.deadline.toNat raw

def publish (im : NestedCommand.Image pin) (m : Memory) (p : JoinedCommand.Program pin)
    (mode : CanonicalRender.Mode p.process.command) (io : Emit.Service)
    (l : SourceDelivery.Launch) (argv : List String) (raw : List Reading) :
    Option (Except Guarded.Issue Result) := do
  let ctx := base pin io l
  let x := l.val.fields.request
  match Guarded.prepare l.val.cfg x (Guarded.buildTime raw) with
  | .error issue => return .error issue
  | .ok ready =>
    let (_,b) ← NestedPlanning.choose im m p io l (.ok ready.query)
    let (trace,rest) ← ClockSites.takeRecord p.process.command.clock x ctx.options.json raw
    let .returned returned seen (.publish reply fields 99) ←
      resume p.preparation p.witness l.val.cfg ready.worker true ByteArray.empty argv x ready.query b trace.events
      | none
    let duration ← ClockSites.execute p.process.command.clock x ctx.options.json seen.timed.trace
    let options := opts ctx duration
    let data ← CanonicalRender.frame ⟨p.process.render,mode⟩ ctx.cfg.settings options x returned.built reply fields
    return .ok ⟨x,returned.built,⟨seen,duration,rest⟩,reply,fields,data,
      Emit.play io (CanonicalRender.script mode options reply data)⟩

def run (im : NestedCommand.Image pin) (m : Memory) (p : JoinedCommand.Program pin)
    (mode : CanonicalRender.Mode p.process.command) (svc : Startup.Services) (argv : List String)
    (fs : Services I S) (fmt : Format I S) (io : Emit.Service) (raw : List Reading) :
    Option (Except Guarded.Issue CanonicalProcess.Exit) := do
  match ← CanonicalEntry.run p.process.entry svc argv fs fmt with
  | .error reason =>
    guard raw.isEmpty
    return .ok (.diagnostic (.configuration (Emit.play io (Emit.reject reason.code reason.err))))
  | .ok l =>
    let returned ← publish im m p mode io l argv raw
    return returned.map CanonicalProcess.Exit.ordinary

end RegexRel.SourceRelation.Checked.GuardRelease

namespace RegexRel.SourceRelation.Checked.NestedAnalysis

open SourceMatch SourceMatch.Trust GuardRelease
open BuilderDispatch (Memory)
open MatchRelG3RawNfa (NativeConfig)
open RegexAbsenceCertificate (Prepared)
open RustNfaBackend (BackendReport)
open RelationModel (Request)

variable {pin : Canonical.Capture} {pg : CommandTrace.Program pin} {m : Memory}

/-- The admitted search and both checked caller continuations share one
worker trace. The branch carrying a refusal stops before either worker. -/
theorem full_return_guarded (im : NestedCommand.Image pin) (valid : m.Valid)
    (p : TextPreparation.Image pg) (bytes : ByteWitness.Image pin.mir pg.cli)
    (ctx : Canonical.Context) (x : Request) (header : ByteArray) (args : List String)
    (t : Clock.Trace) (tail : List Clock.Event)
    (scope : Scope.Canonical ctx.cfg (Guarded.texts x)) :
    (Fix04.ProcessPin.load pin.files = some pin.lookup) ∧
    match Guarded.prepare ctx.cfg x t.frontend.building.millis with
    | .error issue =>
      Guarded.FirstOf (Guarded.order ctx.cfg x t.frontend.building.millis) issue ∧
      ∀ caller, GuardRelease.analyze im m p bytes ctx.route ctx.cfg caller header args x (t.events ++ tail) =
        some (.error issue)
    | .ok ready => analysisServices ready t →
      ∃ b : Prepared, ∃ seen : Observed.Run b, ∃ reply : BackendReport,
        RegexAbsenceCertificate.prepare (FrontendStorage.reserve ready.query) ready.query = some b ∧
        FrontendStorage.static (FrontendStorage.reserve ready.query) x ready.query = true ∧
        AnalysisSearch.Certified pg.pipeline bytes header args x ready.worker ready.query b
          (t.events ++ tail) seen reply ∧
        seen.timed.trace = t ∧ seen.timed.remaining = tail ∧
        ready.worker.deadline.toNat = ctx.cfg.deadline.toNat - t.frontend.building.millis ∧
        GuardRelease.analyze im m p bytes ctx.route ctx.cfg false header args x (t.events ++ tail) =
          some (.ok (.returned ⟨TextEntry.expected false x,ready.query,b⟩ seen
            (.direct (.ok (reply,ReportReturn.measuredFields x ctx.cfg.settings b reply t.phases))))) ∧
        GuardRelease.analyze im m p bytes ctx.route ctx.cfg true header args x (t.events ++ tail) =
          some (.ok (.returned ⟨TextEntry.expected true x,ready.query,b⟩ seen
            (.publish reply (ReportReturn.measuredFields x ctx.cfg.settings b reply t.phases) 99))) := by
  refine ⟨pin.loaded,?_⟩
  have selected (caller : Bool) := TextEntry.select_if p.selection ctx.route ctx.cfg caller x
  cases admission : Guarded.prepare ctx.cfg x t.frontend.building.millis with
  | error issue =>
    exact ⟨(Guarded.refusal_first ..).mp admission, fun caller => by
      simp [GuardRelease.analyze, selected caller, ctx.accepted, build_millis, admission]⟩
  | ok ready =>
    intro service
    obtain ⟨source,sizes,remaining⟩ := Guarded.prepare_ok admission
    obtain ⟨_,deadline,cap,policy,_⟩ := Guarded.remaining_some remaining
    have parsed : RelationModel.parse ready.worker.policy x = .ok ready.query := by
      rw [policy]
      exact Guarded.read_model source
    obtain ⟨room,clock,shape⟩ := service
    obtain ⟨b,built,safe⟩ := (Resource.preflight_iff ..).mp room
    have positive : 0 < ready.worker.cap.toNat := by rw [cap]; exact scope.cap.1
    have builtChecked : BlockCommand.build im.blocks m p (FrontendStorage.reserve ready.query) ready.query =
        some b := by
      rwa [BlockCommand.build_exact im.blocks valid, TextPreparation.build_exact]
    obtain ⟨seen,reply,same,unread,cert,direct,cli⟩ :=
      resume_complete p bytes ctx.cfg ready.worker header args x ready.query b
        (FrontendStorage.reserve ready.query) t tail positive safe parsed built clock (shape b built)
    have layouts := Size.static_of_size scope.cap.2 (source_widths scope) (Guarded.sizes_ok sizes)
    refine ⟨b,seen,reply,built,layouts,cert,same,unread,deadline,?_,?_⟩
    · simp [GuardRelease.analyze, selected false, ctx.accepted, build_millis, admission,builtChecked, safe, direct, guard, Bind.bind, Option.bind, pure]
    · simp [GuardRelease.analyze, selected true, ctx.accepted, build_millis, admission,builtChecked, safe, cli, guard, Bind.bind, Option.bind, pure]

end RegexRel.SourceRelation.Checked.NestedAnalysis

namespace RegexRel.SourceRelation.Checked.NestedPublication

open SourceMatch SourceMatch.Trust GuardRelease
open BuilderDispatch (Memory)
open RegexAbsenceCertificate (Prepared)
open RelationModel (Request)
open ClockSites (Reading)
open MatchRelG3ConfigFile (Services)
open MatchRelG3CliEndpoint (Format)
open CanonicalProcess (Result opts)
open JoinedCommand (base)

variable {pin : Canonical.Capture} {m : Memory} {p : JoinedCommand.Program pin}
  {mode : CanonicalRender.Mode p.process.command}
  {svc : Startup.Services} {argv : List String} {fs : Services I S} {fmt : Format I S}
  {io : Emit.Service} {l : SourceDelivery.Launch} {raw : List Reading}

/-- Derive parser widths and builder layouts from the scope and guard
results. Clock compatibility, the worker counters and the output budget
remain obligations of the measured execution. -/
theorem full_return_guarded (im : NestedCommand.Image pin) (valid : m.Valid)
    (entry : CanonicalEntry.run p.process.entry svc argv fs fmt = some (.ok l))
    (scope : Scope.Canonical l.val.cfg (Guarded.texts l.val.fields.request)) :
    (Fix04.ProcessPin.load pin.files = some pin.lookup) ∧
    match Guarded.prepare l.val.cfg l.val.fields.request (Guarded.buildTime raw) with
    | .error issue =>
      Guarded.FirstOf (Guarded.order l.val.cfg l.val.fields.request (Guarded.buildTime raw)) issue ∧
      GuardRelease.run im m p mode svc argv fs fmt io raw = some (.error issue)
    | .ok ready => publicationServices (pin := pin) io l raw ready →
      ∃ a : Result,
        GuardRelease.run im m p mode svc argv fs fmt io raw = some (.ok (.ordinary a)) ∧
        NestedPlanning.plan im m p io l = some (ready.query,a.built) ∧
        FrontendStorage.static (FrontendStorage.reserve ready.query) l.val.fields.request ready.query = true ∧
        raw = ClockSites.readings a.reached.observed.timed.trace ++ a.reached.unread ∧
        ready.worker.deadline.toNat = l.val.cfg.deadline.toNat -
          a.reached.observed.timed.trace.frontend.building.millis ∧
        AnalysisSearch.Certified p.process.command.pipeline p.witness ByteArray.empty argv
          l.val.fields.request ready.worker ready.query a.built a.reached.observed.timed.trace.events
          a.reached.observed a.reply ∧
        resume p.preparation p.witness l.val.cfg ready.worker false ByteArray.empty argv
          l.val.fields.request ready.query a.built a.reached.observed.timed.trace.events =
            some (.returned ⟨TextEntry.expected false l.val.fields.request,ready.query,a.built⟩
              a.reached.observed (.direct (.ok (a.reply,a.fields)))) ∧
        a.fields = ReportReturn.measuredFields l.val.fields.request l.val.cfg.settings a.built a.reply
          a.reached.elapsed.phases ∧
        a.fields.witness.map (·.value) = a.reply.witness ∧
        a.bytes = CanonicalRender.bytes mode.repaired l.val.cfg.settings
          (opts (base pin io l) a.reached.elapsed) l.val.fields.request a.built a.reply ∧
        a.trace = Emit.play io (Publication.script (opts (base pin io l) a.reached.elapsed) a.reply a.bytes) ∧
        (Publication.code (opts (base pin io l) a.reached.elapsed) a.reply ≠ 0 ↔
          MatchCLI.fails l.val.ci.rule (Publication.status a.reply.verdict) = true) := by
  refine ⟨pin.loaded,?_⟩
  let x := l.val.fields.request
  cases admission : Guarded.prepare l.val.cfg l.val.fields.request (Guarded.buildTime raw) with
  | error issue =>
    exact ⟨(Guarded.refusal_first ..).mp admission,
      by simp [GuardRelease.run, entry, publish, admission, x, Except.map]⟩
  | ok ready =>
    intro service
    obtain ⟨source,sizes,remaining⟩ := Guarded.prepare_ok admission
    obtain ⟨_,deadline,cap,policy,_⟩ := Guarded.remaining_some remaining
    have parsed := Guarded.read_model source
    have static := Size.static_of_size scope.cap.2 (source_widths scope) (Guarded.sizes_ok sizes)
    have width := FrontendStorage.inRange static
    obtain ⟨room,service⟩ := service
    obtain ⟨b,built,safe⟩ := (Resource.preflight_iff ..).mp room
    obtain ⟨budget,t,rest,clock,input,shape⟩ := service b built
    have planned := (plan_iff (p := p) im valid).mpr
      (show Fits pin io l ready.query b from ⟨static,parsed,built,safe,budget⟩)
    have legacyRead : TextPreparation.readSource l.val.cfg x = .ok ready.query := by
      have h := (Frontend.read_iff p.process.command.pipeline.base.frontend l.val.cfg x ready.query width).mpr parsed
      rw [← TextPreparation.read_source_pipeline p.preparation l.val.cfg x width] at h
      exact Option.some.inj h
    dsimp only [x] at legacyRead
    have chosen : NestedPlanning.choose im m p io l (.ok ready.query) = some (ready.query,b) := by
      simpa only [NestedPlanning.plan,NestedPlanning.operands_exact im p l width,legacyRead,Option.bind_some]
        using planned
    have positive : 0 < ready.worker.cap.toNat := by rw [cap]; exact scope.cap.1
    have workerSafe : Resource.prepareCheck ready.worker.cap.toNat b = true := by rwa [cap]
    have workerParsed : RelationModel.parse ready.worker.policy x = .ok ready.query := by rwa [policy]
    obtain ⟨seen,reply,same,_,cert,direct,cli⟩ :=
      resume_complete p.preparation p.witness l.val.cfg ready.worker ByteArray.empty argv x
        ready.query b (FrontendStorage.reserve ready.query) t [] positive workerSafe workerParsed built clock shape
    simp only [List.append_nil] at cert direct cli
    have taken := (ClockSites.take_iff p.process.command.sites x l.val.fields.options.json raw t rest).mpr
      ⟨clock,input⟩
    let duration : ClockSites.Result := ⟨t.phases,t.rendering,ClockSites.stageTotals t,t.clock⟩
    have elapsed : ClockSites.execute p.process.command.clock x l.val.fields.options.json t = some duration :=
      ClockSites.execute_exact p.process.command.sites x l.val.fields.options.json t clock
    let options := opts (base pin io l) duration
    let fields := ReportReturn.measuredFields x l.val.cfg.settings b reply t.phases
    let data := CanonicalRender.bytes mode.repaired l.val.cfg.settings options x b reply
    have frame : CanonicalRender.frame ⟨p.process.render,mode⟩ l.val.cfg.settings options x b reply fields =
        some data :=
      CanonicalRender.frame_exact _ _ _ _ _ _ (AnalysisRender.verdict_exact x reply cert.original.witnesses)
        (Clock.valid_clock t clock).2
    let a : Result := ⟨x,b,⟨seen,duration,rest⟩,reply,fields,data,
      Emit.play io (CanonicalRender.script mode options reply data)⟩
    have buildMs : Guarded.buildTime raw = t.frontend.building.millis := by
      rw [input,read_build_millis]
    have reportConfig : (base pin io l).cfg = l.val.cfg := rfl
    have reportFormat : (base pin io l).options.json = l.val.fields.options.json := rfl
    refine ⟨a,?_,planned,static,?_,?_,?_,?_,rfl,?_,rfl,?_,?_⟩
    · dsimp only [x] at taken cli elapsed
      dsimp only [x,options,fields] at frame
      simp only [GuardRelease.run,entry,Bind.bind,Option.bind_some,publish,admission,chosen,
        reportConfig,reportFormat,taken,cli,same,elapsed,frame,pure,Except.map] <;> rfl
    · simpa only [a,same] using input
    · simpa only [a,same,buildMs] using deadline
    · simpa only [a,same] using cert
    · simpa only [a,same] using direct
    · change fields.witness.map (·.value) = reply.witness
      unfold fields ReportReturn.measuredFields
      cases reply.witness <;> rfl
    · exact congrArg (Emit.play io) (CanonicalRender.script_exact mode options reply data)
    · exact MatchCLI.exit_failure _ _

end RegexRel.SourceRelation.Checked.NestedPublication
