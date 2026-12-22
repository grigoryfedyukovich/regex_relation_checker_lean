module

public import RegexRel.SourceRelation.Checked.AnalysisRenderedReport
public import RegexRel.SourceRelation.Checked.TimedJsonRefresh

/-! The numeric edits of the reached serializer's draft publish the same
bytes as reserializing the live Report after the machine timing update.
This comparison uses the exact pre-print draft and the one added LF. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.TimedJsonDraft

open SourceMatch
open MatchRelA4PrettyJson (JsonValue pack pretty)
open MatchRelA4CliJson (reportFields backendFields witnessFields diagnosticFields
  statisticsFields semanticsFields)
open MatchRelA4ReportLeaves (timingFields)
open MatchJSON (Text)
open RelationModel (Request)
open RegexAbsenceCertificate (Prepared)
open RustNfaBackend (BackendReport)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def draftAt (x : Request) (cfg : MatchJSON.Settings) (built : Prepared) (reply : BackendReport)
    (phases : MatchJSON.Phases) (ms total : Nat) : String :=
  String.ofList (MatchJSON.assembled (Rendering.prefixJSON x cfg built reply phases)
    ms total (AnalysisRender.draftTail cfg))

private theorem assumptionLeaves (cfg : MatchJSON.Settings) :
    ((MatchRelA4BaseReport.assumptionStrings cfg).map JsonValue.string).map (pretty 5 3) =
      (MatchRelA4BaseReport.assumptionTexts cfg).map (fun text => '"' :: (text ++ ['"'])) := by
  simp only [MatchRelA4BaseReport.assumptionStrings,List.map_map]
  apply List.map_congr_left
  intro chars mem
  exact (MatchRelA4PrettyJson.pretty_assumption_uses_string cfg chars 3 4 mem).symm

private theorem prettyAssumptions (cfg : MatchJSON.Settings) :
    pretty 6 2 (.array ((MatchRelA4BaseReport.assumptionStrings cfg).map JsonValue.string)) =
      ['['] ++ MatchRelA4PrettyJson.indent 3 ++
        MatchRelA4PrettyJson.separate (',' :: MatchRelA4PrettyJson.indent 3)
          ((MatchRelA4BaseReport.assumptionTexts cfg).map (fun text => '"' :: (text ++ ['"']))) ++
        MatchRelA4PrettyJson.indent 2 ++ [']'] := by
  change ['['] ++ MatchRelA4PrettyJson.indent 3 ++
      MatchRelA4PrettyJson.separate (',' :: MatchRelA4PrettyJson.indent 3)
        (((MatchRelA4BaseReport.assumptionStrings cfg).map JsonValue.string).map (pretty 5 3)) ++
      MatchRelA4PrettyJson.indent 2 ++ [']'] = _
  rw [assumptionLeaves]

set_option linter.unusedSimpArgs false in
theorem draft_at_times {mir cli : String} (im : RenderDerive.Image mir cli)
    (x : RelationModel.Request) (cfg : MatchJSON.Settings)
    (built : RegexAbsenceCertificate.Prepared) (reply : RustNfaBackend.BackendReport)
    (phases : MatchJSON.Phases) (ms total : Nat)
    (verdict : OutcomeReport.verdict x reply = Publication.status reply.verdict) :
    RenderDerive.draft im {ReportReturn.measuredFields x cfg built reply phases with
        baseTimings := timingFields phases ms total} =
      some (draftAt x cfg built reply phases ms total) := by
  have name := RenderDerive.query_exact x
  have plain : RenderDerive.verdictName (Publication.status reply.verdict) = Rendering.verdict reply.verdict := by
    cases h : reply.verdict with
    | none => rfl
    | some v => cases v <;> rfl
  simp only [RenderDerive.draft,RenderDerive.report,ReportReturn.measuredFields,OutcomeReport.model,AuxRoute.model,name,
    Bind.bind,Option.bind_some,verdict,plain,RenderDerive.alphabetName,pure,Option.map_some,Function.comp_apply]
  apply congrArg (fun text => some (String.ofList text))
  rcases cfg with ⟨ascii,cap,timeout,repeats,dots⟩
  cases ascii <;> cases dots <;> cases w : reply.witness <;> cases right : (Rendering.sizes built).2
  all_goals
    simp only [pack,reportFields,backendFields,witnessFields,diagnosticFields,statisticsFields,
      MatchRelA4CliJson.timingFields,semanticsFields,Function.comp_apply,List.getElem?_cons_zero,List.getElem?_cons_succ,List.filterMap_cons,
      List.filterMap_nil,List.map_cons,List.map_nil,Option.getD_some,Option.map_none,Option.map_some,
      w,right,RenderDerive.encodeWitness,MatchRelA4ReportLeaves.witnessNew,RenderDerive.encodeTimes,
      MatchRelA4ReportLeaves.timingFields,AuxRoute.expectedBackend,
      prettyAssumptions,pretty,MatchRelA4PrettyJson.separate,MatchRelA4PrettyJson.indent,MatchJSON.quoted,
      MatchRelA4BaseReport.assumptionTexts,Nat.zero_add,Nat.reduceAdd,Bool.false_eq_true,↓reduceIte,List.nil_append,List.append_nil,List.append_assoc,List.cons_append]
  all_goals
    simp only [draftAt,AnalysisRender.draftTail,Rendering.prefixJSON,Rendering.lead,
      Rendering.witnessFields,Rendering.secondCount,Rendering.join,AuxRoute.relationText,w,right,
      MatchJSON.cat,MatchJSON.fixed,MatchJSON.stringField,MatchJSON.assumptions,MatchJSON.alphaForm,
      MatchJSON.stateCap,MatchJSON.deadline,MatchJSON.repeats,MatchJSON.dot,MatchJSON.leftCount,
      MatchJSON.visits,MatchJSON.moves,MatchJSON.copied,MatchJSON.maxStates,MatchJSON.timeoutMs,
      MatchJSON.alphabet,MatchJSON.mode,MatchJSON.limits,MatchJSON.times,MatchJSON.parsing,MatchJSON.building,
      MatchJSON.backTime,MatchJSON.extraction,MatchJSON.validation,MatchJSON.assembled,MatchJSON.marker,
      MatchJSON.rendering,MatchJSON.total,MatchJSON.gap,MatchJSON.semantics,MatchJSON.flag,MatchJSON.quantity,
      MatchJSON.commaNat,MatchJSON.numeric,MatchJSON.via,MatchJSON.pair,MatchJSON.wrap,MatchJSON.select,
      MatchJSON.number,MatchJSON.lit,MatchJSON.quoted,MatchJSON.quote,MatchRelA4BaseReport.assumptionTexts,MatchRelA4PrettyJson.separate,
      Bool.false_eq_true,↓reduceIte,List.nil_append,List.append_nil,List.append_assoc,List.cons_append]
    rfl


theorem refreshed_serialization {mir cli : String} (image : RenderDerive.Image mir cli)
    (x : Request) (cfg : MatchJSON.Settings) (built : Prepared) (reply : BackendReport)
    (phases : MatchJSON.Phases) (ms : Nat)
    (verdict : OutcomeReport.verdict x reply = Publication.status reply.verdict)
    (fits : MatchJSON.Fits128 phases ms) :
    (refreshReport (ReportReturn.measuredFields x cfg built reply phases) ms).map
        (RenderDerive.serialize image JsonOut.collect) =
      some (.ok (draftAt x cfg built reply phases ms (MatchJSON.sum phases ms))) := by
  rw [refresh_report _ phases ms (MatchJSON.sum phases 0) rfl fits,Option.map_some]
  rw [RenderDerive.serializer_collect image _ _ (draft_at_times image x cfg built reply phases ms _ verdict)]

theorem print_suffix (x : Request) (cfg : MatchJSON.Settings) (built : Prepared)
    (reply : BackendReport) (phases : MatchJSON.Phases) (ms : Nat) :
    (draftAt x cfg built reply phases ms (MatchJSON.sum phases ms)).toUTF8 ++ "\n".toUTF8 =
      Rendering.bytes x cfg built reply true false phases ms := by
  rw [draftAt,String.toUTF8_eq_toByteArray]
  change MatchCLI.utf _ ++ MatchCLI.utf ['\n'] = MatchCLI.utf (Rendering.prettyJSON x cfg built reply phases ms)
  rw [← JsonOut.utf_append,Rendering.prettyJSON,MatchJSON.line_end]
  simp only [AnalysisRender.draftTail,MatchJSON.assembled,List.append_assoc,List.cons_append]

theorem edits_reserialize {mir cli : String} (image : AnalysisRenderedReport.Image mir cli)
    (header : ByteArray) (x : Request) (cfg : MatchJSON.Settings) (built : Prepared) (reply : BackendReport)
    (phases : MatchJSON.Phases) (ms : Nat)
    (verdict : OutcomeReport.verdict x reply = Publication.status reply.verdict)
    (fits : MatchJSON.Fits128 phases ms) :
    ∃ updated draftText,
      refreshReport (ReportReturn.measuredFields x cfg built reply phases) ms = some updated ∧
      RenderDerive.serialize image.deriveCode JsonOut.collect updated = .ok draftText ∧
      ((AnalysisRender.timings (ReportReturn.measuredFields x cfg built reply phases) ms).bind fun times =>
        RenderContinuation.execute image.route.rendering.code image.route.rendering.returnCode.code header 99
          ((RenderDerive.serialize image.deriveCode JsonOut.collect
            (ReportReturn.measuredFields x cfg built reply phases)).map String.toUTF8) times) =
          some (.ready (draftText.toUTF8 ++ "\n".toUTF8) 99) := by
  have refreshed := refreshed_serialization image.deriveCode x cfg built reply phases ms verdict fits
  obtain ⟨updated, stepped, serialized⟩ := Option.map_eq_some_iff.mp refreshed
  refine ⟨updated,_,stepped,serialized,?_⟩
  simp only [RenderDerive.serializer_collect image.deriveCode _ _
    (RenderDerive.draft_exact image.deriveCode x cfg built reply phases verdict),
    AnalysisRender.timings_exact (ReportReturn.measuredFields x cfg built reply phases) phases ms
      (MatchJSON.sum phases 0) rfl fits,
    Option.bind_some,Except.map,AnalysisRender.json_edits,print_suffix]

theorem certified_edits_reserialize {mir cli : String} (image : AnalysisRenderedReport.Image mir cli)
    (cert : Trust.TimingCertificate (Artifact.rows mir)) (header : ByteArray) (x : Request)
    (cfg : MatchJSON.Settings) (built : Prepared) (reply : BackendReport)
    (phases : MatchJSON.Phases) (ms : Nat)
    (verdict : OutcomeReport.verdict x reply = Publication.status reply.verdict)
    (fits : MatchJSON.Fits128 phases ms) :
    ∃ updated serializerText,
      certifiedRefresh cert (ReportReturn.measuredFields x cfg built reply phases) ms = some updated ∧
      RenderDerive.serialize image.deriveCode JsonOut.collect updated = .ok serializerText ∧
      ((AnalysisRender.timings (ReportReturn.measuredFields x cfg built reply phases) ms).bind fun times =>
        RenderContinuation.execute image.route.rendering.code image.route.rendering.returnCode.code header 99
          ((RenderDerive.serialize image.deriveCode JsonOut.collect
            (ReportReturn.measuredFields x cfg built reply phases)).map String.toUTF8) times) =
          some (.ready (serializerText.toUTF8 ++ "\n".toUTF8) 99) := by
  simp only [certified_refresh_same cert (ReportReturn.measuredFields x cfg built reply phases) phases ms
    (MatchJSON.sum phases 0) rfl]
  exact edits_reserialize image header x cfg built reply phases ms verdict fits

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

/-- The direct return and the CLI formatter use the same typed report.
For a JSON invocation the refreshed report accounts for every
body byte, including the terminating print LF. The guarded observation
then agrees exactly with the original observation. -/
theorem accepted (program : VerifiedRoute.Program pg)
    (image : AnalysisRenderedReport.Image pin.mir pg.guarded.image.cli)
    (digest : KeyRoute.Feed → σ)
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
      let total := MatchJSON.sum pk.clock.phases opts.rendering
      let refreshedTimes := timingFields pk.clock.phases opts.rendering total
      (∀ word, r.timed.worker.reason = .found word →
        WitnessBytes.extract program.base.path r.timed.worker.after.store
            (WitnessReplay.allowance l.route.val.cfg.cap.toNat) =
          some (fields.witness.map fun evidence => evidence.value.toUTF8) ∧
        fields.witness.map (fun evidence => (evidence.value,evidence.codepoints)) =
          some (RustSearchWitness.encode word,word.length)) ∧
      AnalysisRenderedReport.measured image false header argv x cfg p.graphs r.timed
          opts.json opts.stats opts.ci JsonOut.collect =
        some ⟨⟨ReceiverRoute.expectedTrace false x,AnalysisRender.selectionView false,
          .report pk.result.reply fields⟩,.direct (.ok (pk.result.reply,fields))⟩ ∧
      (opts.json = true →
        AnalysisRenderedReport.measured image true header argv x cfg p.graphs r.timed
            opts.json opts.stats opts.ci JsonOut.collect =
          some ⟨⟨ReceiverRoute.expectedTrace true x,AnalysisRender.selectionView true,
            .report pk.result.reply fields⟩,.cli claim [138,99,94,1]⟩ ∧
        claim = ans.guardedSeen ∧
        ∃ updated draftText,
          refreshReport fields opts.rendering = some updated ∧
          updated = {fields with baseTimings := refreshedTimes} ∧
          RenderDerive.serialize image.deriveCode JsonOut.collect updated = .ok draftText ∧
          claim.out = header ++ draftText.toUTF8 ++ "\n".toUTF8) := by
  obtain ⟨l,p,r,agreement,returned,witness,direct,original⟩ :=
    AnalysisRenderedReport.accepted program image digest ok
  refine ⟨l,p,r,agreement,returned,witness,direct,?_⟩
  intro json
  have verdict := AnalysisRender.verdict_exact _ _ returned.findings.verdict.witnesses
  obtain ⟨_,_,replay,seen,_,_,_,_,_,_,_,difference,_,integrated,_,_⟩ := agreement
  have price := ((IntegratedRoute.preflight_iff program.base.route).mp integrated.1).2.2
  obtain ⟨_,reviewed,_⟩ := PinTransport.forward price replay
  obtain ⟨_,_,recovered⟩ := Option.bind_eq_some_iff.mp reviewed
  have observed := (RouteEnvelope.recover_sound pg.guarded.image recovered).1
  obtain ⟨_,_,_,_,valid⟩ := Clock.run_exact (ReportReturn.observed_clock_run observed)
  have fits := (Clock.valid_clock _ valid).2
  have same : claim = ans.guardedSeen := by
    by_contra clash
    have marker := (difference.mp clash).1
    change (RouteEnvelope.env pin l.route).options.json = false at marker
    change (RouteEnvelope.env pin l.route).options.json = true at json
    rw [json] at marker
    contradiction
  refine ⟨?_,same,?_⟩
  · simpa only [json,↓reduceIte] using original
  let pk := ReceiptDetail.packet pin (PinTransport.extend limits) l p r
  let cfg := l.route.val.cfg.settings
  let x := l.route.val.fields.request
  let opts := (Observed.configure (RouteEnvelope.env pin l.route) r.timed.trace).options
  let fields := ReportReturn.measuredFields x cfg p.graphs pk.result.reply pk.clock.phases
  have typed := refresh_report fields pk.clock.phases opts.rendering (MatchJSON.sum pk.clock.phases 0) rfl fits
  let total := MatchJSON.sum pk.clock.phases opts.rendering
  let updated := {fields with baseTimings := timingFields pk.clock.phases opts.rendering total}
  let text := draftAt x cfg p.graphs pk.result.reply pk.clock.phases opts.rendering
    (MatchJSON.sum pk.clock.phases opts.rendering)
  refine ⟨updated,text,typed,rfl,RenderDerive.serializer_collect image.deriveCode _ _
    (draft_at_times image.deriveCode x cfg p.graphs pk.result.reply pk.clock.phases opts.rendering _ verdict),?_⟩
  have modes : opts.json = true := json
  have suffix := print_suffix x cfg p.graphs pk.result.reply pk.clock.phases opts.rendering
  have sameSettings :
      Rendering.settings l.route.val.cfg.policy l.route.val.cfg.cap.toNat l.route.val.cfg.deadline.toNat = cfg := by
    unfold cfg Rendering.settings MatchRelG3RawNfa.NativeConfig.settings MatchJSON.settings
    cases l.route.val.cfg.policy.alphabet <;> rfl
  have bytes := congrArg Delivery.Seen.out ((PairedOutput.old_packet early l p r
    (PinTransport.earlier limits l)).symm.trans seen)
  change PairedOutput.prefixBytes early l ++ Rendering.bytes x
    (Rendering.settings l.route.val.cfg.policy l.route.val.cfg.cap.toNat l.route.val.cfg.deadline.toNat)
      p.graphs pk.result.reply opts.json opts.stats pk.clock.phases opts.rendering = claim.out at bytes
  rw [sameSettings,modes] at bytes
  change claim.out = PairedOutput.prefixBytes early l ++ text.toUTF8 ++ "\n".toUTF8
  rw [ByteArray.append_assoc,show text.toUTF8 ++ "\n".toUTF8 =
    Rendering.bytes x cfg p.graphs pk.result.reply true false pk.clock.phases opts.rendering from suffix]
  exact bytes.symm

end RegexRel.SourceRelation.Checked.TimedJsonDraft
