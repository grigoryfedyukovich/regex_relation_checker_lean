module
public import RegexRel.SourceMatch.Guarded
public import RegexRel.SourceMatch.Fix04.Route
public import RegexRel.MatchRelG3Admitted
public import RegexRel.RelationModel.Release
public import RegexRel.SourceMatch.Trust.NestedOwnership
public import RegexRel.SourceMatch.Trust.NestedMatch
public import RegexRel.SourceMatch.Trust.LeafReachedParser
public import RegexRel.SourceRelation.Checked.NestedAnalysis
public import RegexRel.SourceRelation.Checked.NestedPublication
public import RegexRel.SourceMatch.Trust.JournalMatch
public import RegexRel.SourceMatch.Trust.OnlinePair
public import RegexRel.SourceMatch.Trust.OnlinePairRollback

/-!
# Guarded entry points for Fix 04

The two specification entries use natural-number policies. The other eight
entries expose the actual versioned pin inherited from the execution
certificate. Each successful operand carries the cap check and the
comparison law for a worker charged for elapsed construction time. The
reference 4.1 equations retain their original service hypotheses. No
claim about executing a refusal or deriving the service hypotheses is
made here.
-/
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace RegexRel.SourceMatch.Trust.FrameMatch

theorem fix04_loaded {files : PublicPin.Files} (c : Certificate files) :
    ∃ lookup, Fix04.PublicPin.load files = some lookup :=
  ⟨_, (ForwardMatch.route c.base).base.shared.outer.core.exec.base.report.pinned⟩

end RegexRel.SourceMatch.Trust.FrameMatch

namespace RegexRel.MatchRelG3Admitted

open MatchRelG3Domain (Receipt Certified Admissible)
open MatchRelG3Concrete (process)
open MatchRelG3CliEndpoint (Input Format platform target)
open MatchRelG3ConfigFile (Services)
open MatchConfig (Job request)
open MatchOrient (Run)
open MatchSource (Samples)
open RustPublicParsedMatch (sourceWord)
open RegexConfig (Selection)
open RegexRel.SourceMatch (Guarded)

theorem match_release_complete_fix04 (input : Input) (services : Services I S) (format : Format I S)
    (states edges : Nat) (u : Run) (samples : Samples)
    (guarded : ∀ c, MatchConfig.resolveJob (input.job services states edges) = .ok c →
      let req := MatchConfig.request (input.job services states edges) c
      Guarded.Model req.policy [input.pattern] req.cap req.deadline u.t.buildMs) :
    (∀ c, MatchConfig.resolveJob (input.job services states edges) = .ok c →
      let req := MatchConfig.request (input.job services states edges) c
      ∀ t ∈ [input.pattern], decide (RegexRel.SourceMatch.Nesting.deepest t ≤ 128) = true ∧
        ∀ tree, ParserSites.parse req.policy t = .ok tree →
          decide (RustNfaCompile.stateCost req.policy.wordMax tree.expr ≤ req.cap) = true ∧
          Guarded.Budget req.deadline u.t.buildMs) ∧
    (let j := input.job services states edges
      let ext := input.errorText services format
      let sel := input.options.selection
      Admissible ext j ↔ ∃! r, Certified ext j sel u samples r ∧ Answer j r u samples ∧
        ∀ layout old argv, process input services format states edges u samples layout old argv =
          MatchRelG3Process.published j sel u r input.options.json) := by
  exact ⟨fun c success => Guarded.model (guarded c success), match_release_complete input services format states edges u samples⟩

end RegexRel.MatchRelG3Admitted

namespace RegexRel.RelationModel

open RegexSourceLanguage (Policy)
open RegexScalarCodec (QueryInput)
open RustNfaArena (Resources)
open RegexAbsenceCertificate (Prepared prepare counterexampleLanguage)
open RustNfaBackend (BackendReport SoundReport project foundVerdict)
open RustSearchExpand (ObservationSupply)
open RustSearchResources (Definitive fanout keyBudget)
open RustSearchWitness (decode)
open RegexRel.SourceMatch (Guarded)

theorem release_complete_fix04 {p : Policy} {res : Resources} {x : Request}
    {cap deadline buildMs : Nat} {clock : ObservationSupply} {out : BackendReport}
    (wide : 1 ≤ p.wordMax) (repeatFits : p.maxRepeat ≤ p.wordMax)
    (ran : release p res x cap (deadline - buildMs) clock = .ok out)
    (guarded : Guarded.Model p (Guarded.texts x) cap deadline buildMs) :
    (∀ t ∈ Guarded.texts x, decide (RegexRel.SourceMatch.Nesting.deepest t ≤ 128) = true ∧
      ∀ tree, ParserSites.parse p t = .ok tree →
        decide (RustNfaCompile.stateCost p.wordMax tree.expr ≤ cap) = true ∧
        Guarded.Budget deadline buildMs) ∧
    (∃ q b, parse p x = .ok q ∧ prepare res q = some b ∧
        Complete p x b cap (deadline - buildMs) clock out) := by
  exact ⟨Guarded.model guarded, release_complete wide repeatFits ran⟩

end RegexRel.RelationModel

namespace RegexRel.SourceMatch.Trust.NestedOwnership

open NestedFrames (Answer Trace Receipt)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelB2MirEndpoint (defaultAddress)
open RustParserRecursive (Parsed)
open MatchRelA4Unsupported (FrontendError)
open ReleaseOrigins (Mark)
open RegexRel.SourceMatch (Guarded)
variable {mir : String} {files : PublicPin.Files}

theorem entry_fix04 (c : FrameMatch.Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64)
    (guarded : Guarded.Inputs cfg [text] 0) :
    (∃ lookup, RegexRel.SourceMatch.Fix04.PublicPin.load files = some lookup) ∧
    Guarded.Cleared cfg [text] 0 ∧
    (∃ r, NestedMatch.entry c cfg text = some r ∧ r.frame.outer.output = Parse.run cfg text ∧
        Cleanup r ∧
        PublicMatchExecution.parse c.base.base.recursive c.base.base.parserExit
          (PublicMatchExecution.parser c.base.base) cfg text = some r.visible) := by
  exact ⟨FrameMatch.fix04_loaded c, Guarded.cleared guarded, entry c cfg text width⟩

end RegexRel.SourceMatch.Trust.NestedOwnership

namespace RegexRel.SourceMatch.Trust.NestedMatch

open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Lift (Wire)
open MatchRelB2MirEndpoint (defaultAddress)
open RustNfaArena (Resources)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open PublicMatchExecution (Result Analysis)
open FrameMatch (Certificate image)
open NestedFrames (Receipt)
open RegexRel.SourceMatch (Guarded)
variable {files : PublicPin.Files}

theorem full_return_fix04 (c : Certificate files) {rs : Resources} {time : Public.Time}
    {cfg : NativeConfig} {pattern input : String} (domain : Public.Domain rs time cfg pattern input)
    (guarded : Guarded.Inputs cfg [pattern] time.measured.buildMs) :
    (∃ lookup, RegexRel.SourceMatch.Fix04.PublicPin.load files = some lookup) ∧
    Guarded.Cleared cfg [pattern] time.measured.buildMs ∧
    (execute c rs time cfg pattern input = Public.analyze files rs time cfg pattern input ∧
        Public.Result files.nfa rs time cfg pattern input (execute c rs time cfg pattern input)) := by
  exact ⟨FrameMatch.fix04_loaded c, Guarded.cleared guarded, full_return c domain⟩

end RegexRel.SourceMatch.Trust.NestedMatch

namespace RegexRel.SourceMatch.Trust.LeafReachedParser

open LeafResidualCalls (bodyNumber releaseSites)
open MatchRelA4Unsupported (FrontendError)
open MatchRelG3RawNfa (NativeConfig)
open ParserReleases (Routine Program Value Block)
open PublicMatchExecution (ImageText)
open RustParserRecursive (Parsed)
open RegexRel.SourceMatch (Guarded)
variable {files : PublicPin.Files} {mir inlineMir : String}

theorem full_return_fix04 (c : FrameMatch.Certificate files) (checked : Certificate c inlineMir)
    {rs : RustNfaArena.Resources} {time : Public.Time} {cfg : NativeConfig} {pattern input : String}
    (domain : Public.Domain rs time cfg pattern input)
    (guarded : Guarded.Inputs cfg [pattern] time.measured.buildMs) :
    (∃ lookup, RegexRel.SourceMatch.Fix04.PublicPin.load files = some lookup) ∧
    Guarded.Cleared cfg [pattern] time.measured.buildMs ∧
    (NestedMatch.execute c rs time cfg pattern input = Public.analyze files rs time cfg pattern input ∧
        Public.Result files.nfa rs time cfg pattern input (NestedMatch.execute c rs time cfg pattern input) ∧
        ∃ (width : pattern.utf8ByteSize < 2^64) (r : NestedFrames.Receipt),
          NestedMatch.entry c cfg pattern = some r ∧ r.frame.outer.output = Parse.run cfg pattern ∧
            Evidence c checked cfg pattern width r) := by
  exact ⟨FrameMatch.fix04_loaded c, Guarded.cleared guarded, full_return c checked domain⟩

end RegexRel.SourceMatch.Trust.LeafReachedParser

namespace RegexRel.SourceRelation.Checked.NestedAnalysis

open SourceMatch SourceMatch.Trust
open BuilderDispatch (Memory)
open RelationModel (Request)
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open MatchRelG3RawNfa (NativeConfig)
open RustNfaBackend (BackendReport)
open RelationEvidence (inputFor)
open NestedCommand (prepare analysis)
open CommandSchedule (Matches)
open RegexRel.SourceMatch (Guarded)
variable {pin : Canonical.Capture} {pg : CommandTrace.Program pin} {m : Memory}

theorem full_return_fix04 (im : NestedCommand.Image pin) (valid : m.Valid)
    (p : TextPreparation.Image pg) (bytes : ByteWitness.Image pin.mir pg.cli)
    (ctx : Canonical.Context) (x : Request) (header : ByteArray) (args : List String)
    (t : Clock.Trace) (tail : List Clock.Event) (width : Observed.InRange x)
    (pinned : ctx.pin = pin) (service : Services ctx x t)
    (guarded : Guarded.Inputs ctx.cfg (Guarded.texts x) t.frontend.building.millis) :
    (RegexRel.SourceMatch.Fix04.ProcessPin.load pin.files = some pin.lookup) ∧
    Guarded.Cleared ctx.cfg (Guarded.texts x) t.frontend.building.millis ∧
    (match TextPreparation.readSource ctx.cfg x with
      | .error error => ∀ caller, analysis im m p bytes ctx.route ctx.cfg ctx.first caller header args x
          (t.events ++ tail) = some (.frontend error)
      | .ok q => ∃ b seen reply, Returned im m p bytes ctx x header args t tail q b seen reply) := by
  exact ⟨pin.loaded, Guarded.cleared guarded, full_return im valid p bytes ctx x header args t tail width pinned service⟩

end RegexRel.SourceRelation.Checked.NestedAnalysis

namespace RegexRel.SourceRelation.Checked.NestedPublication

open SourceMatch SourceMatch.Trust
open BuilderDispatch (Memory)
open RelationModel (Request)
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open ClockSites (Reading)
open MatchRelG3ConfigFile (Services)
open MatchRelG3CliEndpoint (Format)
open CanonicalProcess (Result Exit opts)
open JoinedCommand (base context)
open CommandSchedule (Admits)
open NestedCommand (analysis)
open QualifiedProcess (need)
open RegexRel.SourceMatch (Guarded)
variable {pin : Canonical.Capture} {m : Memory} {p : JoinedCommand.Program pin}
  {mode : CanonicalRender.Mode p.process.command}
  {svc : Startup.Services} {argv : List String} {fs : Services I S} {fmt : Format I S}
  {io : Emit.Service} {l : SourceDelivery.Launch} {raw : List Reading}
  {q : QueryInput} {b : Prepared}

theorem full_return_fix04 (im : NestedCommand.Image pin) (valid : m.Valid)
    (entry : CanonicalEntry.run p.process.entry svc argv fs fmt = some (.ok l))
    (width : Observed.InRange l.val.fields.request)
    (guarded : Guarded.Inputs l.val.cfg (Guarded.texts l.val.fields.request) (Guarded.buildTime raw)) :
    (RegexRel.SourceMatch.Fix04.ProcessPin.load pin.files = some pin.lookup) ∧
    Guarded.Cleared l.val.cfg (Guarded.texts l.val.fields.request) (Guarded.buildTime raw) ∧
    (match TextPreparation.readSource l.val.cfg l.val.fields.request with
      | .error e => ∀ elapsed, FailureTrace.ObservedTime e raw elapsed →
          let plan : FailureTrace.Plan := ⟨l.val,e,elapsed⟩
          NestedCommand.run im m p mode svc argv fs fmt io raw =
            some (.diagnostic (.frontend plan (plan.produce io).trace)) ∧
            Diagnostics.FirstFailure l.val.cfg l.val.fields.request e ∧
            Delivery.seen (plan.produce io).trace = plan.write.seen io
      | .ok q => ResourcesAndClock pin io l raw q →
          ∃ a, NestedCommand.run im m p mode svc argv fs fmt io raw = some (.ordinary a) ∧
            Shared im m p io l argv raw q a ∧ CanonicalProcess.Agreement p.process mode io l raw a ∧
            a.fields.witness.map (·.value) = a.reply.witness ∧
            (Publication.code (opts (base pin io l) a.reached.elapsed) a.reply ≠ 0 ↔
              MatchCLI.fails l.val.ci.rule (Publication.status a.reply.verdict) = true)) := by
  exact ⟨pin.loaded, Guarded.cleared guarded, full_return im valid entry width⟩

end RegexRel.SourceRelation.Checked.NestedPublication

namespace RegexRel.SourceMatch.Trust.JournalMatch

open Journal (Receipt Halt)
open SiteMatch (Certificate reference)
open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Resources)
open PublicMatchExecution (Result)
open ParserClassTimeline (Cut denied)
open ParserAllocation (Site)
open RegexRel.SourceMatch (Guarded)
variable {files : PublicPin.Files}

theorem outcome_fix04 (c : Certificate files) (limits : Site → Nat) (bytes : Nat)
    {rs : Resources} {time : Public.Time} {cfg : NativeConfig} {text input : String}
    (domain : Public.Domain rs time cfg text input)
    (guarded : Guarded.Inputs cfg [text] time.measured.buildMs) :
    (∃ lookup, RegexRel.SourceMatch.Fix04.PublicPin.load files = some lookup) ∧
    Guarded.Cleared cfg [text] time.measured.buildMs ∧
    (∃ width : text.utf8ByteSize < 2^64,
        (∃ r result, enter c limits bytes cfg text width =
            ⟨reference c bytes cfg text width,.ok (some r)⟩ ∧
          r.frame.outer.output = Parse.run cfg text ∧ NestedOwnership.Cleanup r ∧
          run c limits bytes rs time cfg text input width =
            ⟨reference c bytes cfg text width,.ok (some result)⟩ ∧
          some result.output = Public.analyze files rs time cfg text input ∧
          Public.Result files.nfa rs time cfg text input (some result.output)) ∨
        (∃ paid f rest, Stopped c limits bytes cfg text width paid f ∧
          reference c bytes cfg text width = paid ++ f.cut :: rest ∧
          (∀ earlier ∈ paid, denied limits bytes earlier = false) ∧
          denied limits bytes f.cut = true ∧
          ∀ other clock word, run c limits bytes other clock cfg text word width =
            ⟨paid,.error f⟩)) := by
  exact ⟨FrameMatch.fix04_loaded c.frame, Guarded.cleared guarded, outcome c limits bytes domain⟩

end RegexRel.SourceMatch.Trust.JournalMatch

namespace RegexRel.SourceMatch.Trust.OnlinePair

open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Resources)
open RustParserRecursive (Parsed)
open NestedOperandStorage (Phase)
open FrontendPrefix (Stop Pair Grammar Certificate)
open NestedParserStorage (denial)
open OperandRefusal (parserCallerOwners)
open SourceMatch.Resource.FrontendLifetime.Grammar (Meter)
open SourceMatch.Resource.FrontendLifetime.Compiler (resident)
open SourceRelation.Checked
open RegexRel.SourceMatch (Guarded)
variable {files : PublicPin.Files}

theorem right_refusal_fix04 (c : FrameMatch.Certificate files) (d : Certificate files)
    (cfg : NativeConfig) (left right : String) (lw : left.utf8ByteSize < 2^64)
    (rw : right.utf8ByteSize < 2^64) (rl rr : Resources) (room bytes n : Nat)
    (a : Parsed) (first : FrontendPrefix.parseOperand room 0 .leftParse none
      (Grammar d cfg left lw) = .ok (a,bytes))
    (second : denial room ((Grammar d cfg right rw).hold bytes).cuts = some n)
    (guarded : Guarded.Inputs cfg [left,right] 0) :
    (∃ lookup, RegexRel.SourceMatch.Fix04.PublicPin.load files = some lookup) ∧
    Guarded.Cleared cfg [left,right] 0 ∧
    (run c d cfg left right rl rr room =
        some (.error ⟨.rightParse,.parser (.parseRoom n),[(.leftTree,bytes)]⟩)) := by
  exact ⟨FrameMatch.fix04_loaded c, Guarded.cleared guarded, right_refusal c d cfg left right lw rw rl rr room bytes n a first second⟩

end RegexRel.SourceMatch.Trust.OnlinePair

namespace RegexRel.SourceMatch.Trust.OnlinePairAudit

open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Resources)
open RustParserRecursive (Parsed)
open FrontendPrefix (Certificate Stop)
open CompilerRefusal (Attempt Policy Reason attempts)
open SourceMatch.Resource.FrontendLifetime.Compiler (resident)
open OperandRefusal (Ledger)
open RegexRel.SourceMatch (Guarded)
variable {files : PublicPin.Files}

theorem right_builder_refusal_fix04 (c : FrameMatch.Certificate files) (d : Certificate files)
    (cfg : NativeConfig) (left right : String) (rl rr : Resources) (room : Nat)
    {a b : Parsed} {lbytes rbytes : Nat}
    (first : OnlinePair.call c d cfg room 0 .leftParse none left = some (.ok (a,lbytes)))
    (second : OnlinePair.call c d cfg room lbytes .rightParse (some lbytes) right =
      some (.ok (b,rbytes)))
    {graph : MatchRelC2Compile.Trace.Fragment (ArenaPlan.reserve a)}
    (built : CompilerPrefix.run a ⟨rl,room,lbytes+rbytes⟩ = .ok graph)
    {attempt : Attempt (ArenaPlan.reserve b)} {reason : Reason}
    (failed : CompilerPrefix.run b ⟨rr,room,lbytes+rbytes+resident graph.storage.arena⟩ =
      .error (.refused attempt reason))
    (guarded : Guarded.Inputs cfg [left,right] 0) :
    (∃ lookup, RegexRel.SourceMatch.Fix04.PublicPin.load files = some lookup) ∧
    Guarded.Cleared cfg [left,right] 0 ∧
    (let bytes := resident graph.storage.arena
      let p : Policy := ⟨rr,room,lbytes+rbytes+bytes⟩
      let localOwners := FrontendPrefix.prefixOwners p (.refused attempt reason)
      let graphOwner : Ledger := [(.leftGraph,bytes)]
      let trees : Ledger := [(.rightTree,rbytes),(.leftTree,lbytes)]
      let stop : Stop := ⟨.rightBuild,.builder b p (.refused attempt reason),localOwners ++ graphOwner ++ trees⟩
      OnlinePair.run c d cfg left right rl rr room = some (.error stop) ∧
      Cut (tree := b) p attempt reason ∧
      rollback stop.owners localOwners = some (graphOwner ++ trees) ∧
      rollback (graphOwner ++ trees) graphOwner = some trees ∧
      rollback trees trees = some []) := by
  exact ⟨FrameMatch.fix04_loaded c, Guarded.cleared guarded, right_builder_refusal c d cfg left right rl rr room first second built failed⟩

end RegexRel.SourceMatch.Trust.OnlinePairAudit
