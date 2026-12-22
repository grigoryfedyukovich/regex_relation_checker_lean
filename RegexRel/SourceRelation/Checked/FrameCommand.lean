module

public import RegexRel.SourceRelation.Checked.BlockCommand
public import RegexRel.SourceRelation.Checked.SidedFrames

/-! The frame-based operand stream feeds the block graph builder, actual
analysis search, witness materialization, rendering and publication. The
preliminary resource plan and the diagnostic fallback are unchanged. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.FrameCommand

open SourceMatch SourceMatch.Trust
open BuilderDispatch (Memory)
open RustNfaArena (Resources checkNfa checkNfa_iff)
open RustNfaBackend (Compiled)
open MatchRelG3RawNfa (NativeConfig)
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open RelationModel (Request)
open ClockSites (Reading)
open CanonicalProcess (Result Exit opts)
open MatchRelG3ConfigFile (Services)
open MatchRelG3CliEndpoint (Format)
open JoinedCommand (base context plan Shared)
open CommandSchedule (Admits)

set_option maxHeartbeats 3500000
set_option maxRecDepth 18000


structure Image (pin : Canonical.Capture) where
  frames : FrameMatch.Certificate pin.files.builtin.publicFiles
  blocks : BlockCommand.Image pin.mir

def load (pin : Canonical.Capture) : Option (Image pin) := do
  return ⟨← FrameMatch.certify pin.files.builtin.publicFiles, ← BlockCommand.load pin.mir⟩

variable {pin : Canonical.Capture} {pg : CommandTrace.Program pin}

theorem match_graph (im : Image pin) {m : Memory} (valid : m.Valid)
    (p : TextPreparation.Image pg) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (fam : RecursiveFrames.Family text)
    (side : Side) {tree : RustParserRecursive.Parsed} {rs : Resources} {graph : Compiled}
    (parsed : SidedFrames.parseAt im.frames p cfg side text = some (.ok tree))
    (built : BlockCommand.operand im.blocks m rs tree.expr = some graph) :
    ∃ drops events, FrameMatch.prepare im.frames rs cfg text =
      some (.ok (tree,graph.nfa),drops,events) ∧ RustNfaArena.NfaWF rs graph.nfa := by
  have grammar : RepeatParser.Image pin.mir :=
    (SidedFrames.common_image (pin := pin) im.frames) ▸ (FrameMatch.image im.frames).base
  rw [SidedFrames.parse_at_exact im.frames p cfg side text width fam] at parsed
  rw [FrameMatch.prepare_exact im.frames rs cfg text width fam]
  exact BlockCommand.match_graph im.blocks valid ⟨im.frames.base,p,grammar⟩ cfg text width side parsed built

def prepare (im : Image pin) (m : Memory) (p : TextPreparation.Image pg) (route : Route) (cfg : NativeConfig) (rs : Resources)
    (viaCLI : Bool) (x : Request) : Option (Except FrontendFailure TextPreparation.Ready) := do
  let selected ← TextEntry.select p.selection route cfg viaCLI x
  match ← SidedFrames.read im.frames p cfg selected.request with
  | .error error => return .error error
  | .ok q =>
    let b ← BlockCommand.build im.blocks m p rs q
    guard (Resource.prepareCheck cfg.cap.toNat b)
    return .ok ⟨selected, q, b⟩


theorem prepare_exact (im : Image pin) {m : Memory} (valid : m.Valid)
    (p : TextPreparation.Image pg) (route : Route) (cfg : NativeConfig) (rs : Resources)
    (viaCLI : Bool) (x : Request) (width : Observed.InRange x) (fam : SidedFrames.Admits x) :
    prepare im m p route cfg rs viaCLI x = TextPreparation.run p route cfg rs viaCLI x := by
  simp only [prepare,TextPreparation.run,TextEntry.select_if,BlockCommand.build_exact im.blocks valid]
  split
  · simp only [Bind.bind,Option.bind_some,TextEntry.expected,SidedFrames.read_exact im.frames p cfg x width fam]
    rfl
  · rfl

def start (im : Image pin) (m : Memory) (prep : TextPreparation.Image pg) (route : Route) (cfg : NativeConfig)
    (rs : Resources) (viaCLI : Bool) (x : Request) (events : List Clock.Event) : Option CanonicalAnalysis.Reached := do
  match ← prepare im m prep route cfg rs viaCLI x with
  | .error error =>
    let selected ← TextEntry.select prep.selection route cfg viaCLI x
    let .frontend returned ← TextEntry.resume prep.selection viaCLI selected (.frontend error) | none
    return .frontend returned
  | .ok ready =>
    let seen ← AnalysisSearch.observe pg.pipeline ready.built cfg.cap.toNat cfg.deadline.toNat events
    return .searched ready seen

def analysis (im : Image pin) (m : Memory) (prep : TextPreparation.Image pg) (bytes : ByteWitness.Image pin.mir pg.cli)
    (route : Route) (cfg : NativeConfig) (rs : Resources) (viaCLI : Bool)
    (header : ByteArray) (args : List String) (x : Request) (events : List Clock.Event) : Option CanonicalAnalysis.Exit := do
  match ← start im m prep route cfg rs viaCLI x events with
  | .frontend error => return .frontend error
  | .searched ready seen =>
    let _ ← TextEntry.report prep.selection ready.selection
    let returned ← AnalysisSearch.finish pg.pipeline.base.image bytes viaCLI header args
      ready.selection.request cfg.settings ready.built cfg.cap.toNat seen
    return .returned ready seen returned


theorem analysis_exact (im : Image pin) {m : Memory} (valid : m.Valid)
    (prep : TextPreparation.Image pg) (bytes : ByteWitness.Image pin.mir pg.cli)
    (route : Route) (cfg : NativeConfig) (rs : Resources) (viaCLI : Bool)
    (header : ByteArray) (args : List String) (x : Request) (events : List Clock.Event)
    (width : Observed.InRange x) (fam : SidedFrames.Admits x) :
    analysis im m prep bytes route cfg rs viaCLI header args x events =
      CanonicalAnalysis.run prep bytes route cfg rs viaCLI header args x events := by
  simp only [analysis,start,prepare_exact im valid prep route cfg rs viaCLI x width fam,
    CanonicalAnalysis.run,CanonicalAnalysis.start]
  rfl

def continueAt (im : Image pin) (m : Memory) (p : JoinedCommand.Program pin) (mode : CanonicalRender.Mode p.process.command)
    (io : Emit.Service) (l : SourceDelivery.Launch) (q : QueryInput) (argv : List String)
    (raw : List Reading) : Option Result := do
  let ctx := base pin io l
  let x := l.val.fields.request
  let (trace,rest) ← ClockSites.takeRecord p.process.command.clock x ctx.options.json raw
  let .returned ready seen (.publish reply fields 99) ←
      analysis im m p.preparation p.witness (context pin io l q).route ctx.cfg
        (context pin io l q).first true ByteArray.empty argv x trace.events | none
  let duration ← ClockSites.execute p.process.command.clock x ctx.options.json seen.timed.trace
  let options := opts ctx duration
  let data ← CanonicalRender.frame ⟨p.process.render,mode⟩ ctx.cfg.settings options x
    ready.built reply fields
  let script := CanonicalRender.script mode options reply data
  return ⟨x,ready.built,⟨seen,duration,rest⟩,reply,fields,data,Emit.play io script⟩

def ordinary (im : Image pin) (m : Memory) (p : JoinedCommand.Program pin) (mode : CanonicalRender.Mode p.process.command)
    (io : Emit.Service) (l : SourceDelivery.Launch) (argv : List String) (raw : List Reading) :
    Option Result := do
  let (q,_) ← plan p io l
  continueAt im m p mode io l q argv raw

def run (im : Image pin) (m : Memory) (p : JoinedCommand.Program pin) (mode : CanonicalRender.Mode p.process.command)
    (svc : Startup.Services) (argv : List String) (fs : Services I S) (fmt : Format I S)
    (io : Emit.Service) (raw : List Reading) : Option Exit := do
  match ← CanonicalEntry.run p.process.entry svc argv fs fmt with
  | .error reason =>
    guard raw.isEmpty
    return .diagnostic (.configuration (Emit.play io (Emit.reject reason.code reason.err)))
  | .ok l =>
    match ordinary im m p mode io l argv raw with
    | some result => return .ordinary result
    | none =>
      let failure ← CanonicalFailures.frontend p.process.failure l raw
      return .diagnostic (.frontend failure (Emit.play io (failure.script p.process.failure.failure)))

def read (im : Image pin) (m : Memory) (p : JoinedCommand.Program pin) (mode : CanonicalRender.Mode p.process.command)
    (svc : Startup.Services) (argv : List String) (fs : Services I S) (fmt : Format I S)
    (io : Emit.Service) (raw : ByteArray) : Option Exit := do
  let events ← ClockWire.read raw
  run im m p mode svc argv fs fmt io events

theorem run_exact (im : Image pin) {m : Memory} (valid : m.Valid)
    (p : JoinedCommand.Program pin) (mode : CanonicalRender.Mode p.process.command)
    (svc : Startup.Services) (argv : List String) (fs : Services I S) (fmt : Format I S)
    (io : Emit.Service) (raw : List Reading) {l : SourceDelivery.Launch}
    (entry : CanonicalEntry.run p.process.entry svc argv fs fmt = some (.ok l))
    (width : Observed.InRange l.val.fields.request)
    (fam : SidedFrames.Admits l.val.fields.request) :
    run im m p mode svc argv fs fmt io raw = JoinedCommand.run p mode svc argv fs fmt io raw := by

  simp only [run,JoinedCommand.run,entry,Bind.bind,Option.bind_some,ordinary,continueAt,
    analysis_exact im valid _ _ _ _ _ _ _ _ _ _ width fam,
    JoinedCommand.ordinary,JoinedCommand.continueAt,JoinedCommand.analyze]
  rfl

variable {pin : Canonical.Capture} {p : JoinedCommand.Program pin}
  {mode : CanonicalRender.Mode p.process.command}
  {svc : Startup.Services} {argv : List String} {fs : Services I S} {fmt : Format I S}
  {io : Emit.Service} {l : SourceDelivery.Launch} {raw : List Reading}
  {q : QueryInput} {b : Prepared} {t : Clock.Trace}

theorem published (im : Image pin) {m : Memory} (valid : m.Valid) (entry : CanonicalEntry.run p.process.entry svc argv fs fmt = some (.ok l))
    (width : Observed.InRange l.val.fields.request)
    (fam : SidedFrames.Admits l.val.fields.request)
    (planned : plan p io l = some (q,b))
    (service : Admits b l.val.cfg.cap.toNat l.val.cfg.deadline.toNat raw)
    (sent : ∀ data, io (Emit.body l.val.fields.options.json) data = .delivered) :
    ∃ a, run im m p mode svc argv fs fmt io raw = some (.ordinary a) ∧
      a.built = b ∧ Shared p io l argv raw a ∧
      RelationModel.Complete l.val.cfg.policy l.val.fields.request a.built
        l.val.cfg.cap.toNat l.val.cfg.deadline.toNat a.reached.observed.timed.trace.clock a.reply ∧
      a.fields.witness.map (·.value) = a.reply.witness ∧
      a.bytes = CanonicalRender.bytes mode.repaired l.val.cfg.settings
        (CanonicalProcess.opts (base pin io l) a.reached.elapsed) a.request a.built a.reply ∧
      Emit.observe a.trace = some ⟨Publication.code (CanonicalProcess.opts
        (base pin io l) a.reached.elapsed) a.reply,a.bytes,ByteArray.empty⟩ ∧
      (Publication.code (CanonicalProcess.opts (base pin io l) a.reached.elapsed) a.reply ≠ 0 ↔
        MatchCLI.fails l.val.ci.rule (Publication.status a.reply.verdict) = true) := by
  rw [run_exact im valid p mode svc argv fs fmt io raw entry width fam]
  exact CommandSchedule.published entry planned service sent

end RegexRel.SourceRelation.Checked.FrameCommand
