module

public import RegexRel.SourceRelation.Checked.CanonicalFailures
public import RegexRel.SourceRelation.Checked.CanonicalRender
public import RegexRel.SourceRelation.Checked.ClockWire
public import RegexRel.SourceRelation.Checked.NativeStorage

/-! Ordinary publication is produced from the argument/service selection,
original operand text and a reached prefix of the raw clock stream.
The proof witnesses retained in the result are generated in the execution. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.CanonicalProcess

open SourceMatch
open RegexAbsenceCertificate (Prepared)
open RustNfaBackend (BackendReport)
open RelationModel (Request)
open MatchRelG3CliEndpoint (Format)
open MatchRelG3ConfigFile (Services)

structure Program (pin : Canonical.Capture) where
  failure : CanonicalFailures.Program pin
  render : AnalysisRenderedReport.Image pin.mir failure.entry.command.cli

abbrev Program.entry {pin : Canonical.Capture} (p : Program pin) := p.failure.entry

abbrev Program.command {pin : Canonical.Capture} (p : Program pin) := p.entry.command

def load (pin : Canonical.Capture) (cli : String) : Option (Program pin) := do
  let command ← CommandTrace.load pin cli
  let entry ← CanonicalEntry.load command
  let failure ← CanonicalFailures.load entry
  let image ← AnalysisRenderedReport.decode pin.mir failure.entry.command.cli
  return ⟨failure,image⟩

structure Result where
  request : Request
  built : Prepared
  reached : CanonicalPhases.Reached built
  reply : BackendReport
  fields : AuxRoute.ReportFields
  bytes : ByteArray
  trace : Emit.Trace

abbrev opts (base : Canonical.Context) (t : ClockSites.Result) : Publication.Options :=
  {base.options with phases := t.phases, rendering := t.rendering}

def issue {pin : Canonical.Capture} (p : Program pin) (mode : CanonicalRender.Mode p.command)
    (ctx : Canonical.Context) (x : Request) (b : Prepared)
    (r : CanonicalPhases.Reached b) : Option Result := do
  let .report reply fields ← ReportReturn.measured p.render.route.rendering.returnCode.returns
    true x ctx.cfg.settings b r.observed.timed | none
  let options := opts ctx r.elapsed
  let bytes ← CanonicalRender.frame ⟨p.render,mode⟩ ctx.cfg.settings options x b reply fields
  let trace := Emit.play ctx.io (CanonicalRender.script mode options reply bytes)
  return ⟨x,b,r,reply,fields,bytes,trace⟩

def runOrdinary {pin : Canonical.Capture} (p : Program pin) (mode : CanonicalRender.Mode p.command)
    (io : Emit.Service) (l : SourceDelivery.Launch) (raw : List ClockSites.Reading) : Option Result := do
  let ctx := SourceDelivery.base pin io l
  let x := l.val.fields.request
  let (_,b) ← BudgetedOutput.plan ctx p.command.pipeline NativeStorage.policy x
  let r ← CanonicalPhases.run p.command x ctx.options.json b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat raw
  issue p mode ctx x b r

inductive Exit where
  | diagnostic (result : CanonicalFailures.Exit)
  | ordinary (result : Result)

def run {pin : Canonical.Capture} (p : Program pin) (mode : CanonicalRender.Mode p.command)
    (svc : Startup.Services) (argv : List String) (fs : Services I S) (fmt : Format I S)
    (io : Emit.Service) (raw : List ClockSites.Reading) : Option Exit := do
  match ← CanonicalEntry.run p.entry svc argv fs fmt with
  | .error reason =>
    guard raw.isEmpty
    return .diagnostic (.configuration (Emit.play io (Emit.reject reason.code reason.err)))
  | .ok l =>
    match runOrdinary p mode io l raw with
    | some result => return .ordinary result
    | none =>
      let q ← CanonicalFailures.frontend p.failure l raw
      return .diagnostic (.frontend q (Emit.play io (q.script p.failure.failure)))

def read {pin : Canonical.Capture} (p : Program pin) (mode : CanonicalRender.Mode p.command)
    (svc : Startup.Services) (argv : List String) (fs : Services I S) (fmt : Format I S)
    (io : Emit.Service) (raw : ByteArray) : Option Exit := do
  let events ← ClockWire.read raw
  run p mode svc argv fs fmt io events

variable {pin : Canonical.Capture} {p : Program pin} {mode : CanonicalRender.Mode p.command}
  {svc : Startup.Services} {argv : List String} {fs : Services I S} {fmt : Format I S}
  {io : Emit.Service} {l : SourceDelivery.Launch} {raw : List ClockSites.Reading}
  {a : Result}

theorem ordinary_iff :
    run p mode svc argv fs fmt io raw = some (.ordinary a) ↔
      ∃ l, CanonicalEntry.run p.entry svc argv fs fmt = some (.ok l) ∧
        runOrdinary p mode io l raw = some a := by
  cases start : CanonicalEntry.run p.entry svc argv fs fmt with
  | none => simp [run,start]
  | some entered =>
    cases entered with
    | error reason => cases raw <;> simp [run,start,guard]
    | ok l =>
      cases done : runOrdinary p mode io l raw with
      | none =>
        cases front : CanonicalFailures.frontend p.failure l raw <;>
          simp [run,start,done,front]
      | some actual =>
        simp [run,start,done]

theorem diagnostic_source {reason : CanonicalFailures.Exit}
    (h : run p mode svc argv fs fmt io raw = some (.diagnostic reason)) :
    CanonicalFailures.run p.failure svc argv fs fmt io raw = some reason := by
  cases start : CanonicalEntry.run p.entry svc argv fs fmt with
  | none => simp [run,start] at h
  | some entered =>
    cases entered with
    | error refused =>
      cases raw with
      | nil => simpa [run,CanonicalFailures.run,start,guard] using h
      | cons => simp [run,start,guard] at h
    | ok l =>
      cases done : runOrdinary p mode io l raw with
      | none =>
        cases front : CanonicalFailures.frontend p.failure l raw with
        | none => simp [run,start,done,front] at h
        | some q => simpa [run,start,done,front,CanonicalFailures.run] using h
      | some actual => simp [run,start,done] at h

theorem issue_exact {ctx : Canonical.Context} {x : Request} {b : Prepared}
    {r : CanonicalPhases.Reached b}
    (phase : CanonicalPhases.run p.command x ctx.options.json b ctx.cfg.cap.toNat
      ctx.cfg.deadline.toNat raw = some r)
    (sound : RustNfaBackend.SoundReport (Request.target ctx.cfg.policy x) x.onWitness
      (RustNfaBackend.project b.profile r.observed.timed.worker)) :
    let reply := RustNfaBackend.project b.profile r.observed.timed.worker
    let fields := ReportReturn.measuredFields x ctx.cfg.settings b reply r.elapsed.phases
    let options := opts ctx r.elapsed
    let bytes := CanonicalRender.bytes mode.repaired ctx.cfg.settings options x b reply
    issue p mode ctx x b r =
      some ⟨x,b,r,reply,fields,bytes,Emit.play ctx.io (Publication.script options reply bytes)⟩ := by
  obtain ⟨_,valid,_,branch,elapsed,_,checked,fits⟩ := phase_trace_agrees phase
  have validReply := validation_projects b.profile r.observed.timed.worker (fun word found =>
    (RelationEvidence.found_least checked found).1)
  have measured := ReportReturn.measured_exact p.render.route.rendering.returnCode.returns
    true x ctx.cfg.settings b r.observed.timed valid branch validReply
  have phases : r.elapsed.phases = r.observed.timed.trace.phases := congrArg ClockSites.Result.phases elapsed
  have rendered := CanonicalRender.frame_exact ⟨p.render,mode⟩ ctx.cfg.settings (opts ctx r.elapsed)
    x b _ (AnalysisRender.verdict_exact x _ sound) fits
  unfold issue
  rw [measured]
  simp only [Bind.bind,Option.bind_some,← phases]
  rw [rendered,Option.bind_some,CanonicalRender.script_exact]
  rfl

structure Agreement (p : Program pin) (mode : CanonicalRender.Mode p.command)
    (io : Emit.Service) (l : SourceDelivery.Launch) (raw : List ClockSites.Reading) (r : Result) : Prop where
  request : r.request = l.val.fields.request
  phases : CanonicalPhases.run p.command r.request l.val.fields.options.json r.built
    l.val.cfg.cap.toNat l.val.cfg.deadline.toNat raw = some r.reached
  typed : r.fields = ReportReturn.measuredFields r.request l.val.cfg.settings r.built r.reply
    r.reached.elapsed.phases
  projected : r.reply = RustNfaBackend.project r.built.profile r.reached.observed.timed.worker
  analysis : ∃ q, AnalysisResult (Process.workers p.command.pipeline.base.image)
    (Observed.configure (QualifiedProcess.allocate (SourceDelivery.base pin io l) q)
      r.reached.observed.timed.trace) r.request q r.built r.reply
  bytes : r.bytes = CanonicalRender.bytes mode.repaired l.val.cfg.settings
    (opts (SourceDelivery.base pin io l) r.reached.elapsed) r.request r.built r.reply
  service : r.trace = Emit.play io (Publication.script
    (opts (SourceDelivery.base pin io l) r.reached.elapsed) r.reply r.bytes)

theorem ordinary_agrees (actual : runOrdinary p mode io l raw = some a) :
    Agreement p mode io l raw a := by
  obtain ⟨⟨q,b⟩,planned,actual⟩ := Option.bind_eq_some_iff.mp actual
  obtain ⟨r,phase,issued⟩ := Option.bind_eq_some_iff.mp actual
  obtain ⟨_,_,worker,_⟩ := CanonicalPhases.components phase
  have cert := BudgetedOutput.certify_run (ceiling := BudgetedOutput.work
    (SourceDelivery.base pin io l) NativeStorage.policy) planned worker
  have exactIssue := issue_exact (p := p) (mode := mode) phase cert.meaning.complete.witnesses
  dsimp only at exactIssue
  cases issued.symm.trans exactIssue
  exact ⟨rfl,phase,rfl,rfl,⟨q,cert.meaning⟩,rfl,rfl⟩

/-- Compatibility is checked before report construction or publication.
It depends only on successful preparation and the reached worker's clock
record. No verdict or report is an input. -/
def compatible (p : Program pin) (io : Emit.Service) (l : SourceDelivery.Launch)
    (raw : List ClockSites.Reading) : Bool :=
  let ctx := SourceDelivery.base pin io l
  let x := l.val.fields.request
  match BudgetedOutput.plan ctx p.command.pipeline NativeStorage.policy x with
  | none => false
  | some (_,b) =>
    (CanonicalPhases.run p.command x ctx.options.json b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat raw).isSome

theorem ordinary_complete (ready : compatible p io l raw = true) :
    ∃ a, runOrdinary p mode io l raw = some a := by
  let ctx := SourceDelivery.base pin io l
  let x := l.val.fields.request
  cases plan : BudgetedOutput.plan ctx p.command.pipeline NativeStorage.policy x with
  | none => simp [compatible,ctx,x,plan] at ready
  | some planned =>
    obtain ⟨q,b⟩ := planned
    have phaseInput : (CanonicalPhases.run p.command x ctx.options.json b
        ctx.cfg.cap.toNat ctx.cfg.deadline.toNat raw).isSome = true := by
      simpa [compatible,ctx,x,plan] using ready
    obtain ⟨r,phase⟩ := Option.isSome_iff_exists.mp phaseInput
    obtain ⟨_,_,worker,_⟩ := CanonicalPhases.components phase
    have cert := BudgetedOutput.certify_run (ceiling := BudgetedOutput.work ctx NativeStorage.policy) plan worker
    have rendered := issue_exact (p := p) (mode := mode) phase cert.meaning.complete.witnesses
    dsimp only [ctx,x] at plan phase rendered
    simp only [runOrdinary,plan,Bind.bind,Option.bind_some,phase,rendered]
    exact ⟨_,rfl⟩

theorem witness_fields (h : Agreement p mode io l raw a) :
    a.fields.witness.map (·.value) = a.reply.witness := by
  rw [h.typed,ReportReturn.measuredFields]
  cases a.reply.witness <;> rfl

theorem delivered_order (h : Agreement p mode io l raw a)
    (sent : io (Emit.body l.val.fields.options.json) a.bytes = .delivered) :
    a.trace.events =
      [(.analyze,.delivered),(.render l.val.fields.options.json,.delivered),
       (.write (Emit.body l.val.fields.options.json) a.bytes,.delivered),
       (.policy l.val.ci.rule (Publication.status a.reply.verdict),.delivered)] := by
  rw [h.service]
  simp [Publication.script,Emit.play,Emit.response,Emit.Receipt.fault,Emit.Trace.push,
    opts,SourceDelivery.base,Entry.context,sent]

theorem append_unread (actual : runOrdinary p mode io l raw = some a)
    (tail : List ClockSites.Reading) :
    runOrdinary p mode io l (raw ++ tail) =
      some {a with reached := {a.reached with unread := a.reached.unread ++ tail}} := by
  obtain ⟨⟨q,b⟩,planned,actual⟩ := Option.bind_eq_some_iff.mp actual
  obtain ⟨r,phase,issued⟩ := Option.bind_eq_some_iff.mp actual
  have h := CanonicalPhases.append_unread phase tail
  have next : runOrdinary p mode io l (raw ++ tail) =
      issue p mode (SourceDelivery.base pin io l) l.val.fields.request b
        {r with unread := r.unread ++ tail} := by
    simp only [runOrdinary,planned,Bind.bind,Option.bind_some,h]
  rw [next]
  unfold issue at issued ⊢
  obtain ⟨o,report,issued⟩ := Option.bind_eq_some_iff.mp issued
  rw [report]
  cases o with
  | internal => contradiction
  | report reply fields =>
    obtain ⟨frame,rendered,issued⟩ := Option.bind_eq_some_iff.mp issued
    cases issued
    simp only [Bind.bind,Option.bind_some,rendered]
    rfl

theorem policy_code (_agrees : Agreement p mode io l raw a) :
    Publication.code (opts (SourceDelivery.base pin io l) a.reached.elapsed) a.reply ≠ 0 ↔
      MatchCLI.fails l.val.ci.rule (Publication.status a.reply.verdict) = true :=
  MatchCLI.exit_failure _ _

theorem short_write (agrees : Agreement p mode io l raw a) {n : Nat}
    (short : io (Emit.body l.val.fields.options.json) a.bytes = .short n) (lt : n < a.bytes.size) :
    Emit.observe a.trace = some ⟨Publication.code (opts (SourceDelivery.base pin io l) a.reached.elapsed)
      a.reply,a.bytes.extract 0 n,ByteArray.empty⟩ ∧ a.bytes.extract 0 n ≠ a.bytes := by
  rw [agrees.service]
  exact Publication.short short lt

theorem aborted_write (agrees : Agreement p mode io l raw a) {n : Nat} {fault : Emit.Fault}
    (aborted : io (Emit.body l.val.fields.options.json) a.bytes = .abort fault n) :
    a.trace.stop = .abort fault ∧ Emit.observe a.trace = none ∧
      Emit.stream .stdout a.trace.events = a.bytes.extract 0 n ∧
      Emit.stream .stderr a.trace.events = ByteArray.empty ∧ a.trace.events.length = 3 := by
  rw [agrees.service]
  exact Publication.aborted aborted

end RegexRel.SourceRelation.Checked.CanonicalProcess

namespace RegexRel.SourceRelation.Checked

open SourceMatch
open CanonicalProcess

/-- The same report determines correctness, certificate, format, and policy.
Ordinary delivery has one stdout frame, an empty stderr and the CI result.
The admission uses the actual argv and the independent stream services. -/
theorem canonical_process_sound {pin : Canonical.Capture}
    {p : Program pin} {mode : CanonicalRender.Mode p.command} {svc : Startup.Services}
    {argv : List String} {fs : MatchRelG3ConfigFile.Services I S} {fmt : MatchRelG3CliEndpoint.Format I S}
    {io : Emit.Service} {raw : List ClockSites.Reading} {a : Result}
    (actual : CanonicalProcess.run p mode svc argv fs fmt io raw = some (.ordinary a))
    (delivered : ∀ format, io (Emit.body format) a.bytes = .delivered) :
    ∃ l, CanonicalEntry.run p.entry svc argv fs fmt = some (.ok l) ∧
      CanonicalEntry.Ordinary svc argv l.val.fields ∧
      Agreement p mode io l raw a ∧
      Emit.observe a.trace = some ⟨Publication.code (opts (SourceDelivery.base pin io l)
        a.reached.elapsed) a.reply,a.bytes,ByteArray.empty⟩ ∧
      (Publication.code (opts (SourceDelivery.base pin io l) a.reached.elapsed)
        a.reply ≠ 0 ↔ MatchCLI.fails l.val.ci.rule (Publication.status a.reply.verdict) = true) := by
  obtain ⟨l,start,performed⟩ := ordinary_iff.mp actual
  have agrees := ordinary_agrees performed
  refine ⟨l,start,(CanonicalEntry.run_ok_iff.mp start).1,agrees,?_,policy_code agrees⟩
  rw [agrees.service]
  exact Publication.delivered (delivered l.val.fields.options.json)

/-- Start from ordinary arguments and a compatible raw service trace.
The reply, typed report, FIFO evidence, timings, bytes and exit are
obtained by running the original operands. -/
theorem canonical_process_complete {pin : Canonical.Capture}
    {p : Program pin} {mode : CanonicalRender.Mode p.command} {svc : Startup.Services}
    {argv : List String} {fs : MatchRelG3ConfigFile.Services I S} {fmt : MatchRelG3CliEndpoint.Format I S}
    {io : Emit.Service} {raw : List ClockSites.Reading} {l : SourceDelivery.Launch}
    (entry : CanonicalEntry.run p.entry svc argv fs fmt = some (.ok l))
    (ready : compatible p io l raw = true)
    (sent : ∀ bytes, io (Emit.body l.val.fields.options.json) bytes = .delivered) :
    ∃ a, CanonicalProcess.run p mode svc argv fs fmt io raw = some (.ordinary a) ∧
      CanonicalEntry.Ordinary svc argv l.val.fields ∧ Agreement p mode io l raw a ∧
      a.fields.witness.map (·.value) = a.reply.witness ∧
      a.trace.events =
        [(.analyze,.delivered),(.render l.val.fields.options.json,.delivered),
         (.write (Emit.body l.val.fields.options.json) a.bytes,.delivered),
         (.policy l.val.ci.rule (Publication.status a.reply.verdict),.delivered)] ∧
      Emit.observe a.trace = some ⟨Publication.code (opts (SourceDelivery.base pin io l)
        a.reached.elapsed) a.reply,a.bytes,ByteArray.empty⟩ ∧
      (Publication.code (opts (SourceDelivery.base pin io l) a.reached.elapsed)
        a.reply ≠ 0 ↔ MatchCLI.fails l.val.ci.rule (Publication.status a.reply.verdict) = true) := by
  obtain ⟨a,run⟩ := ordinary_complete (mode := mode) ready
  have agrees := ordinary_agrees run
  refine ⟨a,ordinary_iff.mpr ⟨l,entry,run⟩,(CanonicalEntry.run_ok_iff.mp entry).1,agrees,
    witness_fields agrees,delivered_order agrees (sent a.bytes),?_,policy_code agrees⟩
  rw [agrees.service]
  exact Publication.delivered (sent a.bytes)

end RegexRel.SourceRelation.Checked
