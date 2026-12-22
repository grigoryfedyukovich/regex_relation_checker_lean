module

public import RegexRel.SourceRelation.Checked.CanonicalAnalysis
public import RegexRel.SourceRelation.Checked.CanonicalProcess

/-! Execute the checked analysis and continue from its actual publication
return. The allocator obtains the two slot bounds from the request. The
caller supplies no graph, reply, phase values or certificate rows. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.JoinedCommand

open SourceMatch
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open RelationModel (Request)
open ClockSites (Reading)
open CanonicalProcess (Result Exit opts)
open MatchRelG3ConfigFile (Services)
open MatchRelG3CliEndpoint (Format)

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

structure Program (pin : Canonical.Capture) where
  process : CanonicalProcess.Program pin
  preparation : TextPreparation.Image process.command
  witness : ByteWitness.Image pin.mir process.command.cli

def load (pin : Canonical.Capture) (cli : String) : Option (Program pin) := do
  let process ← CanonicalProcess.load pin cli
  let preparation ← TextPreparation.load process.command
  let witness ← ByteWitness.decode pin.mir process.command.cli
  return ⟨process,preparation,witness⟩

variable {pin : Canonical.Capture} {p : Program pin} {mode : CanonicalRender.Mode p.process.command}
  {svc : Startup.Services} {argv : List String} {fs : Services I S} {fmt : Format I S}
  {io : Emit.Service} {l : SourceDelivery.Launch} {raw : List Reading}
  {a : Result} {q : QueryInput} {b : Prepared}

abbrev base (pin : Canonical.Capture) (io : Emit.Service) (l : SourceDelivery.Launch) :=
  SourceDelivery.base pin io l

abbrev context (pin : Canonical.Capture) (io : Emit.Service) (l : SourceDelivery.Launch)
    (q : QueryInput) := QualifiedProcess.allocate (base pin io l) q

abbrev plan (p : Program pin) (io : Emit.Service) (l : SourceDelivery.Launch) :=
  BudgetedOutput.plan (base pin io l) p.process.command.pipeline NativeStorage.policy l.val.fields.request

/-- A resource plan is sufficient for the checked original-text entry.
Its selection, both operand graphs and the parser's returned input are fixed. -/
theorem preparation (h : plan p io l = some (q,b)) :
    Observed.InRange l.val.fields.request ∧ Resource.prepareCheck l.val.cfg.cap.toNat b = true ∧
      TextPreparation.run p.preparation (context pin io l q).route l.val.cfg
        (context pin io l q).first true l.val.fields.request =
        some (.ok ⟨TextEntry.expected true l.val.fields.request,q,b⟩) := by
  have checked := QualifiedProcess.preflight_iff.mp (BudgetedOutput.ready
    (ceiling := BudgetedOutput.work (base pin io l) NativeStorage.policy) h)
  have bounds := QualifiedProcess.allowed_iff.mp checked.2
  have width := FrontendStorage.inRange bounds.1
  exact ⟨width,bounds.2.1,(TextPreparation.checked_ready p.preparation (context pin io l q)
    true _ width rfl _ _).mpr checked.1⟩

def analyze (p : Program pin) (io : Emit.Service) (l : SourceDelivery.Launch) (q : QueryInput)
    (argv : List String) (events : List Clock.Event) :=
  let ctx := context pin io l q
  CanonicalAnalysis.run p.preparation p.witness ctx.route ctx.cfg ctx.first true
    ByteArray.empty argv l.val.fields.request events

theorem search (h : plan p io l = some (q,b)) (events : List Clock.Event) :
    let ctx := context pin io l q
    let x := l.val.fields.request
    CanonicalAnalysis.start p.preparation ctx.route ctx.cfg ctx.first true x events =
      (Observed.inspect p.process.command.pipeline.base.image b l.val.cfg.cap.toNat
        l.val.cfg.deadline.toNat events).map
        (fun seen => CanonicalAnalysis.Reached.searched ⟨TextEntry.expected true x,q,b⟩ seen) := by
  obtain ⟨_,safe,ready⟩ := preparation h
  dsimp only
  erw [CanonicalAnalysis.start,ready]
  simp only [Bind.bind,Option.bind_some,AnalysisSearch.observe_exact _ _ (base pin io l).cfg.cap.toNat (base pin io l).cfg.deadline.toNat events safe]
  change Option.bind (Observed.inspect _ b l.val.cfg.cap.toNat l.val.cfg.deadline.toNat events) _ = _
  cases Observed.inspect p.process.command.pipeline.base.image b l.val.cfg.cap.toNat l.val.cfg.deadline.toNat events <;> rfl

def continueAt (p : Program pin) (mode : CanonicalRender.Mode p.process.command)
    (io : Emit.Service) (l : SourceDelivery.Launch) (q : QueryInput) (argv : List String)
    (raw : List Reading) : Option Result := do
  let ctx := base pin io l
  let x := l.val.fields.request
  let (trace,rest) ← ClockSites.takeRecord p.process.command.clock x ctx.options.json raw
  let .returned ready seen (.publish reply fields 99) ← analyze p io l q argv trace.events | none
  let duration ← ClockSites.execute p.process.command.clock x ctx.options.json seen.timed.trace
  let options := opts ctx duration
  let data ← CanonicalRender.frame ⟨p.process.render,mode⟩ ctx.cfg.settings options x
    ready.built reply fields
  let script := CanonicalRender.script mode options reply data
  return ⟨x,ready.built,⟨seen,duration,rest⟩,reply,fields,data,Emit.play io script⟩

def ordinary (p : Program pin) (mode : CanonicalRender.Mode p.process.command)
    (io : Emit.Service) (l : SourceDelivery.Launch) (argv : List String) (raw : List Reading) :
    Option Result := do
  let (q,_) ← plan p io l
  continueAt p mode io l q argv raw

def run (p : Program pin) (mode : CanonicalRender.Mode p.process.command)
    (svc : Startup.Services) (argv : List String) (fs : Services I S) (fmt : Format I S)
    (io : Emit.Service) (raw : List Reading) : Option Exit := do
  match ← CanonicalEntry.run p.process.entry svc argv fs fmt with
  | .error reason =>
    guard raw.isEmpty
    return .diagnostic (.configuration (Emit.play io (Emit.reject reason.code reason.err)))
  | .ok l =>
    match ordinary p mode io l argv raw with
    | some result => return .ordinary result
    | none =>
      let failure ← CanonicalFailures.frontend p.process.failure l raw
      return .diagnostic (.frontend failure (Emit.play io (failure.script p.process.failure.failure)))

def read (p : Program pin) (mode : CanonicalRender.Mode p.process.command)
    (svc : Startup.Services) (argv : List String) (fs : Services I S) (fmt : Format I S)
    (io : Emit.Service) (raw : ByteArray) : Option Exit := do
  let events ← ClockWire.read raw
  run p mode svc argv fs fmt io events

/-- One checked execution returns the exact same report to the direct and
CLI callers. This includes the path through byte reconstruction, tag
selection, independent validation and the first resource stop. -/
theorem analysis (h : plan p io l = some (q,b)) {events : List Clock.Event}
    {seen : Observed.Run b} (observed : Observed.inspect p.process.command.pipeline.base.image b
      l.val.cfg.cap.toNat l.val.cfg.deadline.toNat events = some seen) (argv : List String) :
    let x := l.val.fields.request
    CanonicalAnalysis.Result p.preparation p.witness (context pin io l q) x ByteArray.empty argv
      events ⟨TextEntry.expected true x,q,b⟩ seen (RustNfaBackend.project b.profile seen.timed.worker) := by
  obtain ⟨width,safe,_⟩ := preparation h
  have started := search h events
  rw [observed] at started
  obtain ⟨reply,res⟩ := CanonicalAnalysis.canonical_analysis_complete p.preparation p.witness (context pin io l q)
    l.val.fields.request true ByteArray.empty argv events width rfl
    (ready := ⟨TextEntry.expected true l.val.fields.request,q,b⟩) (seen := seen) started
  have room := Resource.preflight_implies_transition_room l.val.cfg.cap.toNat b safe
  have finish := (AnalysisSearch.finish_exact p.process.command.pipeline.base.worker p.witness
    ByteArray.empty argv l.val.fields.request l.val.cfg.settings b l.property.2.2 room observed).2
  have same := ReportContinuation.Exit.publish.inj (Option.some.inj
    (res.measured.caller.symm.trans finish))
  cases same.1
  exact res

theorem analyze_none (h : plan p io l = some (q,b)) {events : List Clock.Event}
    (failed : Observed.inspect p.process.command.pipeline.base.image b l.val.cfg.cap.toNat
      l.val.cfg.deadline.toNat events = none) (argv : List String) :
    analyze p io l q argv events = none := by
  have started := search h events
  rw [failed] at started
  simp only [analyze,CanonicalAnalysis.run,started]
  rfl

theorem continuation (h : plan p io l = some (q,b)) :
    continueAt p mode io l q argv raw = (do
      let r ← CanonicalPhases.run p.process.command l.val.fields.request
        (base pin io l).options.json b l.val.cfg.cap.toNat l.val.cfg.deadline.toNat raw
      CanonicalProcess.issue p.process mode (base pin io l) l.val.fields.request b r) := by
  cases taken : ClockSites.takeRecord p.process.command.clock l.val.fields.request
      (base pin io l).options.json raw with
  | none => simp [continueAt,CanonicalPhases.run,taken]
  | some pair =>
    obtain ⟨trace,rest⟩ := pair
    cases observed : Observed.inspect p.process.command.pipeline.base.image b
        l.val.cfg.cap.toNat l.val.cfg.deadline.toNat trace.events with
    | none =>
      simp only [continueAt,CanonicalPhases.run,taken,Bind.bind,Option.bind_some,observed,
        Option.bind_none,analyze_none h observed]
    | some seen =>
      have res := analysis h observed argv
      have returned : analyze p io l q argv trace.events = _ := res.caller
      cases readTime : ClockSites.execute p.process.command.clock l.val.fields.request
          (base pin io l).options.json seen.timed.trace with
      | none =>
        simp only [continueAt,CanonicalPhases.run,taken,Bind.bind,Option.bind_some,observed,
          Option.bind_none,returned,readTime]
      | some duration =>
        have phase : CanonicalPhases.run p.process.command l.val.fields.request
            (base pin io l).options.json b l.val.cfg.cap.toNat l.val.cfg.deadline.toNat raw =
            some ⟨seen,duration,rest⟩ := by
          simp only [CanonicalPhases.run,taken,Bind.bind,Option.bind_some,observed,readTime]
          rfl
        obtain ⟨_,valid,_,branch,_,_,certificate,_⟩ := phase_trace_agrees phase
        have stable := validation_projects b.profile seen.timed.worker (fun word found =>
          (RelationEvidence.found_least certificate found).1)
        have measured := ReportReturn.measured_exact p.process.render.route.rendering.returnCode.returns
          true l.val.fields.request (base pin io l).cfg.settings b seen.timed valid branch stable
        simp only [continueAt,taken,Bind.bind,Option.bind_some,returned,readTime,phase,
          CanonicalProcess.issue,measured]
        rfl

theorem ordinary_exact :
    ordinary p mode io l argv raw = CanonicalProcess.runOrdinary p.process mode io l raw := by
  unfold ordinary CanonicalProcess.runOrdinary
  change (plan p io l >>= _) = (plan p io l >>= _)
  cases h : plan p io l with
  | none => rfl
  | some pair =>
    obtain ⟨input,built⟩ := pair
    exact continuation h

/-- Extensional equality, including failure to admit an input, startup errors,
unsupported reports, and partial writes. -/
theorem run_exact :
    run p mode svc argv fs fmt io raw =
      CanonicalProcess.run p.process mode svc argv fs fmt io raw := by
  simp only [run,CanonicalProcess.run,ordinary_exact]
  congr 1

theorem read_exact (wire : ByteArray) :
    read p mode svc argv fs fmt io wire =
      CanonicalProcess.read p.process mode svc argv fs fmt io wire := by
  simp only [read,CanonicalProcess.read,run_exact]

/-- Exact shared state for the library call and the selected CLI continuation.
Only the clock prefix used for this result is consumed. -/
def Shared (p : Program pin) (io : Emit.Service) (l : SourceDelivery.Launch)
    (argv : List String) (raw : List Reading) (a : Result) : Prop :=
  let t := a.reached.observed.timed.trace
  let x := l.val.fields.request
  ∃ q, plan p io l = some (q,a.built) ∧
    raw = ClockSites.readings t ++ a.reached.unread ∧
    CanonicalAnalysis.Result p.preparation p.witness (context pin io l q) x ByteArray.empty argv
      t.events ⟨TextEntry.expected true x,q,a.built⟩ a.reached.observed a.reply ∧
    analyze p io l q argv t.events = some (.returned
      ⟨TextEntry.expected true x,q,a.built⟩ a.reached.observed (.publish a.reply a.fields 99))

theorem shared (actual : CanonicalProcess.runOrdinary p.process mode io l raw = some a)
    (argv : List String) : Shared p io l argv raw a := by
  obtain ⟨⟨q,b⟩,planned,actual⟩ := Option.bind_eq_some_iff.mp actual
  obtain ⟨reached,phase,issued⟩ := Option.bind_eq_some_iff.mp actual
  obtain ⟨t,taken,worker,_⟩ := CanonicalPhases.components phase
  have cert := BudgetedOutput.certify_run (ceiling := BudgetedOutput.work
    (base pin io l) NativeStorage.policy) planned worker
  have exactIssue := CanonicalProcess.issue_exact (p := p.process) (mode := mode) phase
    cert.meaning.complete.witnesses
  dsimp only at exactIssue
  cases issued.symm.trans exactIssue
  obtain ⟨consumed,valid,empty,_,time,_⟩ := phase_trace_agrees phase
  have both := analysis (p := p) (io := io) (l := l) (q := q) (b := b) planned worker argv
  have events := both.measured.eventPrefix
  rw [empty,List.append_nil] at events
  rw [events] at both
  refine ⟨q,planned,consumed,both,?_⟩
  have same : reached.elapsed.phases = reached.observed.timed.trace.phases :=
    congrArg ClockSites.Result.phases time
  dsimp only
  rw [same]
  exact both.caller

/-- No exit, rendered value, verdict, independent timing or certificate rows
are supplied. This also holds for a service which fails after a strict prefix. -/
theorem complete (entry : CanonicalEntry.run p.process.entry svc argv fs fmt = some (.ok l))
    (compatible : CanonicalProcess.compatible p.process io l raw = true) :
    ∃ a, run p mode svc argv fs fmt io raw = some (.ordinary a) ∧
      CanonicalEntry.Ordinary svc argv l.val.fields ∧
      CanonicalProcess.Agreement p.process mode io l raw a ∧ Shared p io l argv raw a := by
  obtain ⟨a,ordinaryRun⟩ := CanonicalProcess.ordinary_complete (mode := mode) compatible
  rw [run_exact]
  exact ⟨a,CanonicalProcess.ordinary_iff.mpr ⟨l,entry,ordinaryRun⟩,
    (CanonicalEntry.run_ok_iff.mp entry).1,CanonicalProcess.ordinary_agrees ordinaryRun,
    shared ordinaryRun argv⟩

theorem delivered (entry : CanonicalEntry.run p.process.entry svc argv fs fmt = some (.ok l))
    (compatible : CanonicalProcess.compatible p.process io l raw = true)
    (service : ∀ data, io (Emit.body l.val.fields.options.json) data = .delivered) :
    ∃ a, run p mode svc argv fs fmt io raw = some (.ordinary a) ∧
      CanonicalProcess.Agreement p.process mode io l raw a ∧ Shared p io l argv raw a ∧
      a.fields.witness.map (·.value) = a.reply.witness ∧
      Emit.observe a.trace = some ⟨Publication.code (opts (base pin io l) a.reached.elapsed) a.reply,
        a.bytes,ByteArray.empty⟩ ∧
      (Publication.code (opts (base pin io l) a.reached.elapsed) a.reply ≠ 0 ↔
        MatchCLI.fails l.val.ci.rule (Publication.status a.reply.verdict) = true) := by
  obtain ⟨a,actual,_,agrees,same⟩ := complete (mode := mode) entry compatible
  refine ⟨a,actual,agrees,same,CanonicalProcess.witness_fields agrees,?_,CanonicalProcess.policy_code agrees⟩
  rw [agrees.service]
  exact Publication.delivered (service a.bytes)

end RegexRel.SourceRelation.Checked.JoinedCommand
