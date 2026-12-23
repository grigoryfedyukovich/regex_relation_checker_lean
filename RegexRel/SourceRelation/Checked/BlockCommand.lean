module

public import RegexRel.SourceRelation.Checked.CommandSchedule
public import RegexRel.SourceRelation.Checked.BlockParser
public import RegexRel.SourceRelation.Checked.SharedFrontend
public import RegexRel.SourceMatch.Trust.ThompsonBlocks

/-! Replace the compiled operand at both receiver boundaries. The command
below executes the block builder inside canonical analysis. The preliminary
resource plan is still checked independently, as in JoinedCommand. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.BlockCommand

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

structure Image (mir : String) where
  parser : BlockParser.Image mir
  builder : ThompsonBlocks.Image mir

def load (mir : String) : Option (Image mir) := do
  return ⟨← BlockParser.load mir,← ThompsonBlocks.load mir⟩

variable {pin : Canonical.Capture} {pg : CommandTrace.Program pin}

def operand (im : Image mir) (m : Memory) (rs : Resources)
    (e : RustAstAdapter.Expr) : Option Compiled :=
  if RustPublicInput.checkDirectAst rs e = true ∧ RustNfaCompile.BuildEnvelope rs [] e then do
    let graph ← ThompsonBlocks.run im.builder m rs e
    if checked : checkNfa rs graph = true then
      let wf := (checkNfa_iff rs graph).mp checked
      some ⟨graph, ⟨rs, rs.stateSlots, wf, wf.stateSlots⟩⟩
    else none
  else none

theorem operand_exact (im : Image pin.mir) {m : Memory} (valid : m.Valid)
    (p : TextPreparation.Image pg) (rs : Resources) :
    operand im m rs = TextPreparation.operand p rs := by
  funext e
  rw [TextPreparation.operand_exact]
  unfold operand RegexAbsenceCertificate.compileOperand RustNfaBackend.compile
  simp only [ThompsonBlocks.run_exact im.builder valid]

theorem match_graph (im : Image pin.mir) {m : Memory} (valid : m.Valid)
    (p : SharedFrontend.Image pg) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (side : Side) {tree : RustParserRecursive.Parsed}
    {rs : Resources} {graph : Compiled}
    (parsed : TextPreparation.parseAt p.frontend cfg side text = some (.ok tree))
    (built : operand im m rs tree.expr = some graph) :
    ∃ drops events, HintOwnership.prepare p.forward.base p.forward.hint rs cfg text =
      some (.ok (tree,graph.nfa),drops,events) ∧ RustNfaArena.NfaWF rs graph.nfa := by
  apply SharedFrontend.match_graph p cfg text width side parsed
  rwa [← operand_exact im valid p.frontend]

def build (im : Image pin.mir) (m : Memory) (p : TextPreparation.Image pg) (rs : Resources) : QueryInput → Option Prepared
  | .single source => do
    guard (p.selection.calls.entryU[7]? == some 37)
    let graph ← operand im m rs source.ast
    return ⟨.single graph.nfa, graph.side⟩
  | .paired kind left right => do
    let slot := fun index => if index = 75 then some left else if index = 77 then some right else none
    let first ← slot (← p.selection.calls.entryB[20]?)
    let second ← slot (← p.selection.calls.entryB[21]?)
    let l ← operand im m rs first.ast
    let r ← operand im m rs second.ast
    return ⟨.product kind l.nfa r.nfa, (l.side, r.side)⟩

theorem build_exact (im : Image pin.mir) {m : Memory} (valid : m.Valid)
    (p : TextPreparation.Image pg) (rs : Resources) :
    build im m p rs = TextPreparation.build p rs := by
  funext q
  cases q <;> simp only [build,operand_exact im valid p,TextPreparation.build]

def prepare (im : Image pin.mir) (m : Memory) (p : TextPreparation.Image pg) (route : Route) (cfg : NativeConfig) (rs : Resources)
    (viaCLI : Bool) (x : Request) : Option (Except FrontendFailure TextPreparation.Ready) := do
  let selected ← TextEntry.select p.selection route cfg viaCLI x
  match ← BlockParser.read im.parser p cfg selected.request with
  | .error error => return .error error
  | .ok q =>
    let b ← build im m p rs q
    guard (Resource.prepareCheck cfg.cap.toNat b)
    return .ok ⟨selected, q, b⟩

theorem prepare_exact (im : Image pin.mir) {m : Memory} (valid : m.Valid)
    (p : TextPreparation.Image pg) :
    prepare im m p = TextPreparation.run p := by
  funext route cfg rs viaCLI x
  simp only [prepare,build_exact im valid,BlockParser.read_exact,TextPreparation.run]
  rfl

def start (im : Image pin.mir) (m : Memory) (prep : TextPreparation.Image pg) (route : Route) (cfg : NativeConfig)
    (rs : Resources) (viaCLI : Bool) (x : Request) (events : List Clock.Event) : Option CanonicalAnalysis.Reached := do
  match ← prepare im m prep route cfg rs viaCLI x with
  | .error error =>
    let selected ← TextEntry.select prep.selection route cfg viaCLI x
    let .frontend returned ← TextEntry.resume prep.selection viaCLI selected (.frontend error) | none
    return .frontend returned
  | .ok ready =>
    let seen ← AnalysisSearch.observe pg.pipeline ready.built cfg.cap.toNat cfg.deadline.toNat events
    return .searched ready seen

def analysis (im : Image pin.mir) (m : Memory) (prep : TextPreparation.Image pg) (bytes : ByteWitness.Image pin.mir pg.cli)
    (route : Route) (cfg : NativeConfig) (rs : Resources) (viaCLI : Bool)
    (header : ByteArray) (args : List String) (x : Request) (events : List Clock.Event) : Option CanonicalAnalysis.Exit := do
  match ← start im m prep route cfg rs viaCLI x events with
  | .frontend error => return .frontend error
  | .searched ready seen =>
    let _ ← TextEntry.report prep.selection ready.selection
    let returned ← AnalysisSearch.finish pg.pipeline.base.image bytes viaCLI header args
      ready.selection.request cfg.settings ready.built cfg.cap.toNat seen
    return .returned ready seen returned

theorem analysis_exact (im : Image pin.mir) {m : Memory} (valid : m.Valid)
    (prep : TextPreparation.Image pg) (bytes : ByteWitness.Image pin.mir pg.cli) :
    analysis im m prep bytes = CanonicalAnalysis.run prep bytes := by
  funext route cfg rs viaCLI header args x events
  simp only [analysis,start,prepare_exact im valid,CanonicalAnalysis.run,CanonicalAnalysis.start]
  rfl

def continueAt (im : Image pin.mir) (m : Memory) (p : JoinedCommand.Program pin) (mode : CanonicalRender.Mode p.process.command)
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

def ordinary (im : Image pin.mir) (m : Memory) (p : JoinedCommand.Program pin) (mode : CanonicalRender.Mode p.process.command)
    (io : Emit.Service) (l : SourceDelivery.Launch) (argv : List String) (raw : List Reading) :
    Option Result := do
  let (q,_) ← plan p io l
  continueAt im m p mode io l q argv raw

def run (im : Image pin.mir) (m : Memory) (p : JoinedCommand.Program pin) (mode : CanonicalRender.Mode p.process.command)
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

def read (im : Image pin.mir) (m : Memory) (p : JoinedCommand.Program pin) (mode : CanonicalRender.Mode p.process.command)
    (svc : Startup.Services) (argv : List String) (fs : Services I S) (fmt : Format I S)
    (io : Emit.Service) (raw : ByteArray) : Option Exit := do
  let events ← ClockWire.read raw
  run im m p mode svc argv fs fmt io events

theorem run_exact (im : Image pin.mir) {m : Memory} (valid : m.Valid)
    (p : JoinedCommand.Program pin) (mode : CanonicalRender.Mode p.process.command)
    (svc : Startup.Services) (argv : List String) (fs : Services I S) (fmt : Format I S)
    (io : Emit.Service) (raw : List Reading) :
    run im m p mode svc argv fs fmt io raw = JoinedCommand.run p mode svc argv fs fmt io raw := by
  simp only [run,ordinary,continueAt,analysis_exact im valid,JoinedCommand.run,
    JoinedCommand.ordinary,JoinedCommand.continueAt,JoinedCommand.analyze]
  rfl

variable {pin : Canonical.Capture} {p : JoinedCommand.Program pin}
  {mode : CanonicalRender.Mode p.process.command}
  {svc : Startup.Services} {argv : List String} {fs : Services I S} {fmt : Format I S}
  {io : Emit.Service} {l : SourceDelivery.Launch} {raw : List Reading}
  {q : QueryInput} {b : Prepared} {t : Clock.Trace}

theorem published (im : Image pin.mir) {m : Memory} (valid : m.Valid) (entry : CanonicalEntry.run p.process.entry svc argv fs fmt = some (.ok l))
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
  rw [run_exact im valid]
  exact CommandSchedule.published entry planned service sent

end RegexRel.SourceRelation.Checked.BlockCommand
