module

public import RegexRel.SourceRelation.Checked.GuardRelease
public import RegexRel.SourceMatch.Trust.LiveForward

/-!
One Fix 04 capture supplies both callers. The nested and command loaders
predate the live site journal and the byte-level witness validator.
The frontend extends the existing frame directly, without a second
FrameMatch load. The command extension checks the operand selectors and
both witness continuations against that command's own CLI text.
-/
@[expose] public section
namespace RegexRel.SourceRelation.Checked.Relation42

open SourceMatch SourceMatch.Trust

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

structure Frontend (pin : Canonical.Capture) where
  live : Live.Certificate pin.files.builtin.publicFiles
  blocks : BlockCommand.Image pin.mir

def Frontend.nested {pin} (f : Frontend pin) : NestedCommand.Image pin :=
  ⟨f.live.parser.frame,f.blocks⟩

structure Command (pin : Canonical.Capture) where
  trace : CommandTrace.Program pin
  preparation : TextPreparation.Image trace
  witness : ByteWitness.Image pin.mir trace.cli

structure Certificate (pin : Canonical.Capture) where
  frontend : Frontend pin
  command : Command pin

variable {pin : Canonical.Capture}

def extendFrame (image : NestedCommand.Image pin) : Option (Frontend pin) := do
  let text := PublicMatchExecution.ImageText image.frames.base.base.charset
  if sites : ParserAllocation.decode text = true then
    if unions : ClassAllocation.decode text = true then
      if operands : ClassAllocationPrefix.decode text = true then
        if publication : ClassPublicationTimeline.decode text = true then
          let parser : SiteMatch.Certificate pin.files.builtin.publicFiles :=
            ⟨image.frames,sites,unions,operands,publication⟩
          let rows := Artifact.rows text
          let scan ← NestingScan.decode rows
          let size ← SizeCheck.decode rows
          let build ← BuildGuard.decode rows
          return ⟨⟨parser,⟨scan,size,build⟩⟩,image.blocks⟩
        else none
      else none
    else none
  else none

def extendCommand (pg : CommandTrace.Program pin) : Option (Command pin) := do
  return ⟨pg,← TextPreparation.load pg,← ByteWitness.decode pin.mir pg.cli⟩

def loadFrontend (pin : Canonical.Capture) : Option (Frontend pin) :=
  (NestedCommand.load pin).bind extendFrame

def loadCommand (pin : Canonical.Capture) (cli : String) : Option (Command pin) :=
  (CommandTrace.load pin cli).bind extendCommand

def certify (pin : Canonical.Capture) : Option (Certificate pin) := do
  let cli ← String.fromUTF8? pin.files.builtin.publicFiles.cli
  return ⟨← loadFrontend pin,← loadCommand pin cli⟩

theorem load_command_bytes {cli : String} {pg : CommandTrace.Program pin}
    (trace : CommandTrace.load pin cli = some pg) :
    String.fromUTF8? pin.files.builtin.publicFiles.cli = some cli := by
  apply (MatchJSON.utf8_iff ..).mpr
  unfold CommandTrace.load at trace
  split at trace
  · assumption
  · contradiction

theorem certify_complete {cli : String} {f : Frontend pin} {c : Command pin}
    (ok : loadFrontend pin = some f) (trace : loadCommand pin cli = some c) :
    certify pin = some ⟨f,c⟩ := by
  obtain ⟨pg,read,_⟩ := Option.bind_eq_some_iff.mp trace
  simp [certify,load_command_bytes read,ok,trace]

theorem certify_iff {c : Certificate pin} :
    certify pin = some c ↔
    ∃ cli, loadFrontend pin = some c.frontend ∧ loadCommand pin cli = some c.command := by
  constructor
  · intro h
    obtain ⟨cli,_,next⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,loaded,rest⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨pg,read,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨cli,loaded,read⟩
  · rintro ⟨cli,ok,trace⟩
    exact certify_complete ok trace

/-- Expose the precise checks beyond the two historical loaders.
The command cannot substitute bytes from a different invocation. -/
theorem legacy_loaders {cli : String} {im : NestedCommand.Image pin} {pg : CommandTrace.Program pin}
    (ok : NestedCommand.load pin = some im) (trace : CommandTrace.load pin cli = some pg) :
    (certify pin).isSome = true ↔
      (extendFrame im).isSome = true ∧ (extendCommand pg).isSome = true := by
  simp only [certify,load_command_bytes trace,loadFrontend,loadCommand,ok,trace,
    Bind.bind,Option.bind_some]
  cases extendFrame im <;> cases extendCommand pg <;> simp [pure]

theorem loaded (c : Certificate pin) :
    Fix04.ProcessPin.load pin.files = some pin.lookup ∧
    pin.files.builtin.publicFiles.nfa.mir = pin.mir.toUTF8 ∧
    pin.files.builtin.publicFiles.cli = c.command.trace.cli.toUTF8 :=
  ⟨pin.loaded,pin.same,c.command.trace.identical⟩

end RegexRel.SourceRelation.Checked.Relation42
/-! Caller selection and return. The measured report retains the settings
received at entry, even when construction reduces the worker deadline. -/
namespace RegexRel.SourceRelation.Checked.Relation42

open SourceMatch SourceMatch.Trust
open BuilderDispatch (Memory)
open MatchRelG3RawNfa (NativeConfig)
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open RustNfaBackend (BackendReport project)
open RelationModel (Request)

set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

variable {pin : Canonical.Capture} {m : Memory} {cfg : NativeConfig} {x : Request}

inductive Caller where
  | library | command
  deriving DecidableEq, Repr

def Caller.viaCLI : Caller → Bool
  | .library => false
  | .command => true

inductive Outcome where
  | diagnostic (failure : FrontendFailure)
  | refused (report : Guarded.BuildReport)
  | report (reply : BackendReport) (fields : AuxRoute.ReportFields)

def side : Guarded.Label → Side
  | .regex => .regex
  | .left => .left
  | .right => .right

def first : Guarded.Issue → Outcome
  | .parse label e => .diagnostic (frontendFailure (side label) e)
  | .build r => .refused (Guarded.reportOf r)

def reject (c : Certificate pin) (caller : Caller) (s : TextEntry.Selected)
    (issue : Guarded.Issue) : Option Outcome := do
  match issue with
  | .parse label e =>
    let .frontend failure ← TextEntry.resume c.command.preparation.selection caller.viaCLI s
      (.frontend (frontendFailure (side label) e)) | none
    return .diagnostic failure
  | .build r =>
    let report := c.frontend.live.guards.build.report r
    let .success reply ← TextEntry.resume c.command.preparation.selection caller.viaCLI s
      (.success report.reply) | none
    return .refused {report with reply}

theorem reject_exact (c : Certificate pin) (caller : Caller) (s : TextEntry.Selected)
    (issue : Guarded.Issue) : reject c caller s issue = some (first issue) := by
  cases issue <;> simp only [reject,TextEntry.resume_exact,BuildGuard.Program.report_eq,
    Bind.bind,Option.bind_some] <;> rfl

theorem select (c : Certificate pin) (caller : Caller)
    (scope : Scope.Canonical cfg (Guarded.texts x)) (ascii : cfg.alphabet = .ascii) :
    TextEntry.select c.command.preparation.selection canonical cfg caller.viaCLI x =
      some (TextEntry.expected caller.viaCLI x) :=
  TextEntry.select_exact _ _ _ _ _ ⟨rfl,ascii,scope.cap.1⟩

/-- The CLI transfers ownership of the report to the publication block.
The library returns its value directly. A mismatched exit is rejected. -/
def handoff (c : Certificate pin) (caller : Caller) (s : TextEntry.Selected)
    (cfg worker : NativeConfig) (b : Prepared) (seen : Observed.Run b) : Option Outcome := do
  let _ ← TextEntry.report c.command.preparation.selection s
  let returned ← AnalysisSearch.finish c.command.trace.pipeline.base.image c.command.witness
    caller.viaCLI ByteArray.empty [] s.request cfg.settings b worker.cap.toNat seen
  match caller, returned with
  | .library, .direct (.ok (reply,fields)) => return .report reply fields
  | .command, .publish reply fields 99 => return .report reply fields
  | _, _ => none

theorem handoff_exact (c : Certificate pin) (cfg worker : NativeConfig) (x : Request)
    {b : Prepared} {seen : Observed.Run b} {events : List Clock.Event}
    (positive : 0 < worker.cap.toNat) (safe : Resource.prepareCheck worker.cap.toNat b = true)
    (ran : AnalysisSearch.observe c.command.trace.pipeline b worker.cap.toNat
      worker.deadline.toNat events = some seen) :
    let reply := project b.profile seen.timed.worker
    ∀ caller, handoff c caller (TextEntry.expected caller.viaCLI x) cfg worker b seen =
      some (.report reply (ReportReturn.measuredFields x cfg.settings b reply seen.timed.trace.phases)) := by
  have observed := (AnalysisSearch.observe_exact c.command.trace.pipeline b _ _ _ safe).symm.trans ran
  have room := Resource.preflight_implies_transition_room worker.cap.toNat b safe
  obtain ⟨direct,cli⟩ := AnalysisSearch.finish_exact c.command.trace.pipeline.base.worker
    c.command.witness ByteArray.empty [] x cfg.settings b positive room observed
  have selected (via : Bool) : (TextEntry.expected via x).request = x := rfl
  intro reply caller
  cases caller <;>
    simp only [handoff,TextEntry.report_exact,selected,Bind.bind,Option.bind_some,Caller.viaCLI,
      direct,cli] <;> rfl

end RegexRel.SourceRelation.Checked.Relation42
