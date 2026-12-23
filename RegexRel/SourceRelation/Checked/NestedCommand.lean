module

public import RegexRel.SourceRelation.Checked.NestedPlanning

/-! Both caller modes use the new recursive operand execution. On the
ordinary command path the selected parse and its resource-checked graphs
are reused by the actual search. On the diagnostic path the checked
caller consumes the same first sided error, without another parse. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.NestedCommand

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
open JoinedCommand (base context Shared)
open CommandSchedule (Admits)

set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

abbrev Image := FrameCommand.Image

abbrev load := FrameCommand.load

variable {pin : Canonical.Capture} {pg : CommandTrace.Program pin}

theorem match_graph (im : Image pin) {m : Memory} (valid : m.Valid)
    (p : TextPreparation.Image pg) (cfg : NativeConfig) (text : String)
    (side : Side) {tree : RustParserRecursive.Parsed} {rs : Resources} {graph : Compiled}
    (parsed : NestedOperands.parseAt im.frames p cfg side text = some (.ok tree))
    (built : BlockCommand.operand im.blocks m rs tree.expr = some graph) :
    ∃ drops events, NestedMatch.prepare im.frames rs cfg text =
      some (.ok (tree,graph.nfa),drops,events) ∧ RustNfaArena.NfaWF rs graph.nfa := by
  have grammar : RepeatParser.Image pin.mir :=
    (SidedFrames.common_image (pin := pin) im.frames) ▸ (FrameMatch.image im.frames).base
  have width := NestedOperands.reached_width im.frames p cfg side text parsed
  rw [NestedOperands.parse_at_exact im.frames p cfg side text] at parsed
  rw [NestedMatch.prepare_exact im.frames rs cfg text]
  exact BlockCommand.match_graph im.blocks valid ⟨im.frames.base,p,grammar⟩ cfg text width side parsed built

def prepare (im : Image pin) (m : Memory) (p : TextPreparation.Image pg) (route : Route) (cfg : NativeConfig) (rs : Resources)
    (viaCLI : Bool) (x : Request) : Option (Except FrontendFailure TextPreparation.Ready) := do
  let selected ← TextEntry.select p.selection route cfg viaCLI x
  match ← NestedOperands.read im.frames p cfg selected.request with
  | .error error => return .error error
  | .ok q =>
    let b ← BlockCommand.build im.blocks m p rs q
    guard (Resource.prepareCheck cfg.cap.toNat b)
    return .ok ⟨selected, q, b⟩

theorem prepare_exact (im : Image pin) {m : Memory} (valid : m.Valid)
    (p : TextPreparation.Image pg) (route : Route) (cfg : NativeConfig) (rs : Resources)
    (viaCLI : Bool) (x : Request) :
    prepare im m p route cfg rs viaCLI x = TextPreparation.run p route cfg rs viaCLI x := by
  simp only [prepare,TextPreparation.run,TextEntry.select_if,BlockCommand.build_exact im.blocks valid]
  split
  · simp only [Bind.bind,Option.bind_some,TextEntry.expected,NestedOperands.read_exact im.frames p cfg x]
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

/- Recovery boundary. Reconstructed from FrameCommand, JoinedCommand,
NestedPlanning and the retained NestedPublication.consume_exact use. -/
theorem analysis_exact (im : Image pin) {m : Memory} (valid : m.Valid)
    (prep : TextPreparation.Image pg) (bytes : ByteWitness.Image pin.mir pg.cli)
    (route : Route) (cfg : NativeConfig) (rs : Resources) (viaCLI : Bool)
    (header : ByteArray) (args : List String) (x : Request) (events : List Clock.Event) :
    analysis im m prep bytes route cfg rs viaCLI header args x events =
      CanonicalAnalysis.run prep bytes route cfg rs viaCLI header args x events := by
  simp only [analysis,start,prepare_exact im valid prep route cfg rs viaCLI x,
    CanonicalAnalysis.run,CanonicalAnalysis.start]
  rfl

def consume (p : JoinedCommand.Program pin) (io : Emit.Service) (l : SourceDelivery.Launch)
    (q : QueryInput) (b : Prepared) (argv : List String) (events : List Clock.Event) :
    Option CanonicalAnalysis.Exit := do
  let ctx := context pin io l q
  let x := l.val.fields.request
  let seen ← AnalysisSearch.observe p.process.command.pipeline b l.val.cfg.cap.toNat
    l.val.cfg.deadline.toNat events
  let selected := TextEntry.expected true x
  let _ ← TextEntry.report p.preparation.selection selected
  let returned ← AnalysisSearch.finish p.process.command.pipeline.base.image p.witness true
    ByteArray.empty argv selected.request ctx.cfg.settings b ctx.cfg.cap.toNat seen
  return .returned ⟨selected,q,b⟩ seen returned

theorem consume_exact {p : JoinedCommand.Program pin} {io : Emit.Service}
    {l : SourceDelivery.Launch} {q : QueryInput} {b : Prepared}
    (planned : JoinedCommand.plan p io l = some (q,b)) (argv : List String) (events : List Clock.Event) :
    consume p io l q b argv events = JoinedCommand.analyze p io l q argv events := by
  obtain ⟨_,safe,_⟩ := JoinedCommand.preparation planned
  unfold consume JoinedCommand.analyze CanonicalAnalysis.run
  have start := JoinedCommand.search planned events
  dsimp only at start ⊢
  rw [start,AnalysisSearch.observe_exact _ _ _ _ _ safe]
  cases Observed.inspect p.process.command.pipeline.base.image b l.val.cfg.cap.toNat
      l.val.cfg.deadline.toNat events <;> rfl

def continueAt (p : JoinedCommand.Program pin) (mode : CanonicalRender.Mode p.process.command)
    (io : Emit.Service) (l : SourceDelivery.Launch) (q : QueryInput) (b : Prepared) (argv : List String)
    (raw : List Reading) : Option Result := do
  let ctx := base pin io l
  let x := l.val.fields.request
  let (trace,rest) ← ClockSites.takeRecord p.process.command.clock x ctx.options.json raw
  let .returned ready seen (.publish reply fields 99) ←
      consume p io l q b argv trace.events | none
  let duration ← ClockSites.execute p.process.command.clock x ctx.options.json seen.timed.trace
  let options := opts ctx duration
  let data ← CanonicalRender.frame ⟨p.process.render,mode⟩ ctx.cfg.settings options x
    ready.built reply fields
  let script := CanonicalRender.script mode options reply data
  return ⟨x,ready.built,⟨seen,duration,rest⟩,reply,fields,data,Emit.play io script⟩

def ordinary (im : Image pin) (m : Memory) (p : JoinedCommand.Program pin) (mode : CanonicalRender.Mode p.process.command)
    (io : Emit.Service) (l : SourceDelivery.Launch) (argv : List String) (raw : List Reading)
    (parsed : NestedPlanning.Parsed) : Option Result := do
  let (q,b) ← NestedPlanning.choose im m p io l parsed
  continueAt p mode io l q b argv raw

def run (im : Image pin) (m : Memory) (p : JoinedCommand.Program pin) (mode : CanonicalRender.Mode p.process.command)
    (svc : Startup.Services) (argv : List String) (fs : Services I S) (fmt : Format I S)
    (io : Emit.Service) (raw : List Reading) : Option Exit := do
  match ← CanonicalEntry.run p.process.entry svc argv fs fmt with
  | .error reason =>
    guard raw.isEmpty
    return .diagnostic (.configuration (Emit.play io (Emit.reject reason.code reason.err)))
  | .ok l =>
    let parsed ← NestedPlanning.operands im p l
    match ordinary im m p mode io l argv raw parsed with
    | some result => return .ordinary result
    | none =>
      let failure ← NestedPlanning.failure p.process.failure l raw parsed
      return .diagnostic (.frontend failure (Emit.play io (failure.script p.process.failure.failure)))

def read (im : Image pin) (m : Memory) (p : JoinedCommand.Program pin) (mode : CanonicalRender.Mode p.process.command)
    (svc : Startup.Services) (argv : List String) (fs : Services I S) (fmt : Format I S)
    (io : Emit.Service) (raw : ByteArray) : Option Exit := do
  let events ← ClockWire.read raw
  run im m p mode svc argv fs fmt io events

theorem ordinary_exact (im : Image pin) {m : Memory} (valid : m.Valid)
    (p : JoinedCommand.Program pin) (mode : CanonicalRender.Mode p.process.command)
    (io : Emit.Service) (l : SourceDelivery.Launch) (argv : List String) (raw : List Reading) :
    (NestedPlanning.operands im p l).bind (ordinary im m p mode io l argv raw) =
      JoinedCommand.ordinary p mode io l argv raw := by
  unfold JoinedCommand.ordinary
  rw [← NestedPlanning.plan_exact im valid]
  cases parsed : NestedPlanning.operands im p l with
  | none => simp [NestedPlanning.plan,parsed,Bind.bind,Option.bind]
  | some answer =>
    have fromAnswer : NestedPlanning.plan im m p io l = NestedPlanning.choose im m p io l answer := by
      unfold NestedPlanning.plan
      rw [parsed]
      rfl
    rw [fromAnswer]
    simp only [Option.bind_some,ordinary]
    rcases chosen : NestedPlanning.choose im m p io l answer with _ | ⟨q,b⟩
    · rfl
    · have planned : JoinedCommand.plan p io l = some (q,b) :=
        (NestedPlanning.plan_exact im valid p io l).symm.trans (fromAnswer.trans chosen)
      simp only [Bind.bind,Option.bind_some,continueAt,JoinedCommand.continueAt,consume_exact planned]
      rfl

/- End of reconstructed middle. The remaining theorems come from the readback. -/
theorem run_exact (im : Image pin) {m : Memory} (valid : m.Valid)
    (p : JoinedCommand.Program pin) (mode : CanonicalRender.Mode p.process.command)
    (svc : Startup.Services) (argv : List String) (fs : Services I S) (fmt : Format I S)
    (io : Emit.Service) (raw : List Reading) :
    run im m p mode svc argv fs fmt io raw = JoinedCommand.run p mode svc argv fs fmt io raw := by
  unfold run JoinedCommand.run
  rcases CanonicalEntry.run p.process.entry svc argv fs fmt with _ | (reason | l)
  · rfl
  · rfl
  have first := ordinary_exact im valid p mode io l argv raw
  have second := NestedPlanning.failure_exact im p l raw
  simp only [Bind.bind,Option.bind_some,← first,← second]
  cases NestedPlanning.operands im p l <;> rfl

/-- Agreement for all wire inputs, including a malformed clock record,
an unrecognized command, configuration errors, and partial writes. -/
theorem read_exact (im : Image pin) {m : Memory} (valid : m.Valid)
    (p : JoinedCommand.Program pin) (mode : CanonicalRender.Mode p.process.command)
    (svc : Startup.Services) (argv : List String) (fs : Services I S) (fmt : Format I S)
    (io : Emit.Service) (wire : ByteArray) :
    read im m p mode svc argv fs fmt io wire =
      CanonicalProcess.read p.process mode svc argv fs fmt io wire := by
  rw [← JoinedCommand.read_exact (p := p)]
  simp only [read,JoinedCommand.read,run_exact im valid]

variable {pin : Canonical.Capture} {p : JoinedCommand.Program pin}
  {mode : CanonicalRender.Mode p.process.command}
  {svc : Startup.Services} {argv : List String} {fs : Services I S} {fmt : Format I S}
  {io : Emit.Service} {l : SourceDelivery.Launch} {raw : List Reading}
  {q : QueryInput} {b : Prepared} {t : Clock.Trace}

theorem published (im : Image pin) {m : Memory} (valid : m.Valid) (entry : CanonicalEntry.run p.process.entry svc argv fs fmt = some (.ok l))
    (planned : NestedPlanning.plan im m p io l = some (q,b))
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
  rw [run_exact im valid p mode svc argv fs fmt io raw]
  rw [NestedPlanning.plan_exact im valid] at planned
  exact CommandSchedule.published entry planned service sent

end RegexRel.SourceRelation.Checked.NestedCommand
