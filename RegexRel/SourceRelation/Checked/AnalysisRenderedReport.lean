module

public import RegexRel.SourceRelation.Checked.RenderDerive

/-! Both callers now execute the checked report path against the same
serialization implementation. The normal CLI theorem supplies neither a
serialized report nor a caller-selected pretty-print result. The writer
result treats failures on reached chunks as explicit service results. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.AnalysisRenderedReport

open AnalysisRender (Execution RenderInput Serializer)
open RelationModel (Request)
open RegexAbsenceCertificate (Prepared)
open RustNfaBackend (BackendReport)
open MatchJSON (Phases Settings Text)
open SourceMatch

structure Image (mir cli : String) where
  route : AnalysisRender.Image mir cli
  deriveCode : RenderDerive.Image mir cli

def decode (mir cli : String) : Option (Image mir cli) := do
  let route ← AnalysisRender.decode mir cli
  let deriveCode ← RenderDerive.decode mir cli
  return ⟨route,deriveCode⟩

variable {mir cli : String}

def run (image : Image mir cli) (viaCLI : Bool) (header : ByteArray)
    (argv : List String) (x : Request) (cfg : Settings) (built : Prepared)
    (raw : BackendReport) (phases : Phases) (input : RenderInput) (write : JsonOut.Write) :
    Option Execution :=
  AnalysisRender.run image.route viaCLI header argv x cfg built raw phases input
    (RenderDerive.serialize image.deriveCode write)

def measured (image : Image mir cli) (viaCLI : Bool) (header : ByteArray)
    (argv : List String) (x : Request) (cfg : Settings) (built : Prepared)
    (timed : Clock.Result built.query) (json stats : Bool) (ci : MatchCLI.CI)
    (write : JsonOut.Write) : Option Execution :=
  AnalysisRender.measured image.route viaCLI header argv x cfg built timed json stats ci
    (RenderDerive.serialize image.deriveCode write)

/-- A reached writer failure maps through the CLI's serializer residual.
The direct caller returns the report and its original typed fields. -/
theorem writer_failure (image : Image mir cli) (header : ByteArray) (argv : List String)
    (x : Request) (cfg : Settings) (built : Prepared) (raw reply : BackendReport)
    (phases : Phases) (input : RenderInput) (write : JsonOut.Write) (fields : AuxRoute.ReportFields)
    (reached : ∀ viaCLI, ReportReturn.run image.route.rendering.returnCode.returns
      viaCLI x cfg built raw phases = some (.report reply fields))
    (json : input.json = true)
    (done pending : List Text) (part : Text) (mid : ByteArray) (msg : String)
    (computed : RenderDerive.chunks image.deriveCode fields = some (done ++ part :: pending))
    (before : MatchRelA4PrettyFormatter.writeChunks write ByteArray.empty done = .ok mid)
    (failed : write mid part = .error msg) :
    run image false header argv x cfg built raw phases input write =
      some ⟨⟨ReceiverRoute.expectedTrace false x,AnalysisRender.selectionView false,.report reply fields⟩,
        .direct (.ok (reply,fields))⟩ ∧
    run image true header argv x cfg built raw phases input write =
      some ⟨⟨ReceiverRoute.expectedTrace true x,AnalysisRender.selectionView true,.report reply fields⟩,
        .cli ⟨.exit 3,header,("internal error while rendering JSON: " ++ msg ++ "\n").toUTF8⟩ [99,94,1]⟩ := by
  have err := RenderDerive.serializer_write_residual image.deriveCode fields write done pending part mid msg
    computed before failed
  unfold run
  refine ⟨AnalysisRender.direct_report _ _ _ _ _ _ _ _ _ _ _ _ (reached false),?_⟩
  rw [AnalysisRender.cli_report _ _ _ _ _ _ _ _ _ _ _ _ (reached true),
    AnalysisRender.serializer_residual _ _ _ _ _ _ _ _ _ _ _ json err]
  rfl

open RelationEvidence
open HeaderRoute (Launch)
open MeteredRoute (Price)
open BudgetedHeaders (Limit)
open MatchRelG3CliEndpoint (Format)

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  {I S σ : Type} [BEq σ] [LawfulBEq σ]
  {target : String} {early : Bool} {limit : Limit} {limits : Schema.Limits}
  {svc : Startup.Services} {argv : List String} {fs : MatchRelG3ConfigFile.Services I S}
  {fmt : Format I S} {raw : List ClockSites.Reading} {file : ByteArray}
  {claim : Delivery.Seen} {ans : PairedReceipt.Pair}

/-- Every accepted covered invocation uses the selected caller's reached
typed report and checked serialization. A successful JSON return uses
the append-only UTF-8 sink, the reached elapsed value, and the existing
two MIR timing edits. Text publication does not call the JSON sink. -/
theorem accepted (program : VerifiedRoute.Program pg)
    (image : Image pin.mir pg.guarded.image.cli) (digest : KeyRoute.Feed → σ)
    (ok : VerifiedRoute.check program target early limit limits svc argv fs fmt raw file claim = some ans) :
    ∃ (l : Launch) (p : Price) (r : Observed.Run p.graphs),
      VerifiedRoute.Agreement program digest target early limit limits svc argv fs fmt raw file
        claim ans l p r ∧ ReportLanguages.Returned program limits ans l p r ∧
      let pk := ReceiptDetail.packet pin (PinTransport.extend limits) l p r
      let x := l.route.val.fields.request
      let cfg := l.route.val.cfg.settings
      let header := PairedOutput.prefixBytes early l
      let opts := (Observed.configure (RouteEnvelope.env pin l.route) r.timed.trace).options
      let fields := ReportReturn.measuredFields x cfg p.graphs pk.result.reply pk.clock.phases
      (∀ word, r.timed.worker.reason = .found word →
        WitnessBytes.extract program.base.path r.timed.worker.after.store
            (WitnessReplay.allowance l.route.val.cfg.cap.toNat) =
          some (fields.witness.map fun evidence => evidence.value.toUTF8) ∧
        fields.witness.map (fun evidence => (evidence.value,evidence.codepoints)) =
          some (RustSearchWitness.encode word,word.length)) ∧
      measured image false header argv x cfg p.graphs r.timed opts.json opts.stats opts.ci JsonOut.collect =
        some ⟨⟨ReceiverRoute.expectedTrace false x,AnalysisRender.selectionView false,
            .report pk.result.reply fields⟩,.direct (.ok (pk.result.reply,fields))⟩ ∧
      measured image true header argv x cfg p.graphs r.timed opts.json opts.stats opts.ci JsonOut.collect =
        some ⟨⟨ReceiverRoute.expectedTrace true x,AnalysisRender.selectionView true,
            .report pk.result.reply fields⟩,.cli claim [if opts.json then 138 else 175,99,94,1]⟩ := by
  obtain ⟨l,p,r,agreement,returned,witness,runs⟩ := AnalysisRender.accepted program image.route digest ok
  let pk := ReceiptDetail.packet pin (PinTransport.extend limits) l p r
  let x := l.route.val.fields.request
  let cfg := l.route.val.cfg.settings
  have known := AnalysisRender.verdict_exact x pk.result.reply returned.findings.verdict.witnesses
  have printed := RenderDerive.draft_exact image.deriveCode x cfg p.graphs pk.result.reply pk.clock.phases known
  have svcOk := RenderDerive.serializer_collect image.deriveCode _ _ printed
  obtain ⟨direct,rendered⟩ := runs (RenderDerive.serialize image.deriveCode JsonOut.collect)
  exact ⟨l,p,r,agreement,returned,witness,direct,rendered (fun _ => svcOk)⟩

end RegexRel.SourceRelation.Checked.AnalysisRenderedReport
