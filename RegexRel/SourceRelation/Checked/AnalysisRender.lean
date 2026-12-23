module
public import RegexRel.SourceRelation.Checked.CommandTrace

public import RegexRel.SourceRelation.Checked.RenderContinuation
public import RegexRel.SourceRelation.Checked.AnalysisMetadata

/-! A forward Automata report follows one receiver resolution, one
witness validation and one caller continuation. The report's selected
metadata feeds its construction. Only the CLI publication path invokes
the chosen renderer, and only JSON calls the external serializer. The
returning print case follows the original CLI's normal cleanup blocks. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.AnalysisRender

open SourceMatch
open RelationModel (Request)
open RegexAbsenceCertificate (Prepared)
open RustNfaBackend (BackendReport)
open MatchJSON (Phases Settings)
open MatchRelA4ReportLeaves (runTiming pinnedTiming timingFields)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

structure Cleanup where
  jsonDraft : Nat
  textDraft : Nat
  owners : List Nat
  deriving DecidableEq, Repr

def expectedCleanup : Cleanup := ⟨138,175,[99,132,94,133,1,138]⟩

def expectedCleanup04 : Cleanup := ⟨138,175,[99,130,94,131,1,136]⟩

def readCleanup (cli : String) : Option Cleanup := (do
  let [json,text,report,afterReport,wrapper,afterWrapper,args,afterArgs] ←
    CallRoute.lines (Artifact.rows cli).toArray [
      (17591, "        _166 = std::io::_print(move _167) -> [return: bb108, unwind unreachable];"),
      (17594, "    bb108: {"),
      (17595, "        drop(_§) -> [return: bb127, unwind unreachable];"),
      (17685, "        _200 = std::io::_print(move _201) -> [return: bb126, unwind unreachable];"),
      (17688, "    bb126: {"),
      (17689, "        drop(_§) -> [return: bb127, unwind unreachable];"),
      (17692, "    bb127: {"),
      (17693, "        _209 = copy (_1.9: FailOn);"),
      (17694, "        _210 = copy (_99.4: regexrel::Verdict);"),
      (17695, "        _208 = policy_fails(move _209, move _210) -> [return: bb128, unwind unreachable];"),
      (17705, "        _0 = Result::<u8, (u8, std::string::String)>::Ok(move _211);"),
      (17706, "        goto -> bb131;"),
      (17710, "        _0 = Result::<u8, (u8, std::string::String)>::Ok(const 0_u8);"),
      (17711, "        goto -> bb131;"),
      (17714, "    bb131: {"),
      (17715, "        drop(_§) -> [return: bb§, unwind unreachable];"),
      (17718, "    bb132: {"),
      (17719, "        drop(_§) -> [return: bb§, unwind unreachable];"),
      (17722, "    bb133: {"),
      (17723, "        drop(_§) -> [return: bb§, unwind unreachable];"),
      (17742, "    bb138: {"),
      (17743, "        return;")] | none
  return ⟨json,text,[report,afterReport,wrapper,afterWrapper,args,afterArgs]⟩)
  <|> (do
    let rows := (Artifact.rows cli).toArray
    guard ((CliFix04.checkedCode rows.toList 26049).isSome)
    let [json,text,report,afterReport,wrapper,afterWrapper,args,afterArgs] ← CallRoute.lines rows [
      (27009, r#"        _166 = std::io::_print(move _167) -> [return: bb108, unwind unreachable];"#),
      (27012, r#"    bb108: {"#),
      (27013, r#"        drop(_§) -> [return: bb125, unwind unreachable];"#),
      (27091, r#"        _195 = std::io::_print(move _196) -> [return: bb124, unwind unreachable];"#),
      (27094, r#"    bb124: {"#),
      (27095, r#"        drop(_§) -> [return: bb125, unwind unreachable];"#),
      (27098, r#"    bb125: {"#),
      (27099, r#"        _204 = copy (_1.9: FailOn);"#),
      (27100, r#"        _205 = copy (_99.4: regexrel::Verdict);"#),
      (27101, r#"        _203 = policy_fails(move _204, move _205) -> [return: bb126, unwind unreachable];"#),
      (27111, r#"        _0 = Result::<u8, (u8, std::string::String)>::Ok(move _206);"#),
      (27112, r#"        goto -> bb129;"#),
      (27116, r#"        _0 = Result::<u8, (u8, std::string::String)>::Ok(const 0_u8);"#),
      (27117, r#"        goto -> bb129;"#),
      (27120, r#"    bb129: {"#),
      (27121, r#"        drop(_§) -> [return: bb§, unwind unreachable];"#),
      (27124, r#"    bb130: {"#),
      (27125, r#"        drop(_§) -> [return: bb§, unwind unreachable];"#),
      (27128, r#"    bb131: {"#),
      (27129, r#"        drop(_§) -> [return: bb§, unwind unreachable];"#),
      (27148, r#"    bb136: {"#),
      (27149, r#"        return;"#)] | none
    return ⟨json,text,[report,afterReport,wrapper,afterWrapper,args,afterArgs]⟩)

structure Image (mir cli : String) where
  rendering : RenderContinuation.Image mir cli
  text : RenderSites.Program
  physical : RenderSites.Image04 cli
  textBound : text = RenderSites.canonical
  delivery : Delivery.Program cli
  cleanup : Cleanup
  cleanupBound : readCleanup cli = some cleanup
  cleanupExact : cleanup = expectedCleanup ∨ cleanup = expectedCleanup04

def decode (mir cli : String) : Option (Image mir cli) :=
  match clean : readCleanup cli with
  | none => none
  | some c => if exactCode : c = expectedCleanup ∨ c = expectedCleanup04 then do
      let rendering ← RenderContinuation.decode mir cli
      let delivery ← Delivery.decode cli
      let actual ← RenderSites.decode04 cli
      return ⟨rendering,actual.program.reference,actual,actual.reference_exact,delivery,c,clean,exactCode⟩
    else none

abbrev Serializer := AuxRoute.ReportFields → Except String String


def base {mir cli : String} (p : ReportContinuation.Image mir cli)
    (viaCLI : Bool) (x : Request) (cfg : Settings) (built : Prepared)
    (raw : BackendReport) (times : Phases) :
    Option (ReceiverRoute.Trace × ReceiverSelection.Result × AuxRoute.ReportFields) := do
  let trace ← DispatchRoute.express p.accessor.dispatch viaCLI canonical x
  guard (decide (trace.arguments = CallRoute.operands x))
  let o := p.returns.outcome
  let arm ← o.code.select o.dispatch.receiver.calls x (OutcomeReport.tag raw)
  let proof ← o.code.constructWitness arm x raw
  let assumptions ← AuxRoute.assumptions o.auxiliary cfg
  let _ ← CallRoute.reportSlots o.dispatch.receiver.calls x
  let (backend,selection) ← metadata p.accessor trace.entry
  let runtime := OutcomeReport.runtime backend selection.value assumptions
  let args := AuxRoute.arguments arm.diagnostic cfg built raw times proof
  let body ← AuxRoute.runBase runtime {args with verdict := arm.verdict} x
  let fields ← AuxRoute.project body
  return (trace,selection,fields)

theorem base_exact {mir cli : String} (p : ReportContinuation.Image mir cli)
    (viaCLI : Bool) (x : Request) (cfg : Settings) (built : Prepared)
    (raw : BackendReport) (times : Phases) :
    base p viaCLI x cfg built raw times =
      (OutcomeReport.report p.returns.outcome viaCLI x cfg built raw times).map
        (fun fields => (ReceiverRoute.expectedTrace viaCLI x,selectionView viaCLI,fields)) := by
  have args : (ReceiverRoute.expectedTrace viaCLI x).arguments = CallRoute.operands x := by
    cases viaCLI <;> cases x with
    | empty => rfl
    | pair k => cases k <;> rfl
  unfold base OutcomeReport.report
  rw [DispatchRoute.express_exact,DispatchRoute.resolve_exact]
  simp only [Bind.bind,Option.bind_some,args,decide_true,guard,↓reduceIte,OutcomeReport.select_exact,
    OutcomeReport.witness_exact,AuxRoute.assumptions_exact p.returns.outcome.auxiliaryBound,
    CallRoute.reportSlots_exact (ReceiverRoute.calls_bound p.returns.outcome.dispatch.receiverBound),
    metadata_exact]
  have value : (selectionView viaCLI).value = none := rfl
  simp only [value,Option.map_eq_bind,Option.bind_assoc,Function.comp_apply]
  rfl

structure Analysis where
  receiver : ReceiverRoute.Trace
  selection : ReceiverSelection.Result
  returned : ReportReturn.Returned

/-- Preserve the caller's typed return, including the internal-error
payload, before the render or direct return is selected. -/
def analyze {mir cli : String} (p : ReportContinuation.Image mir cli)
    (viaCLI : Bool) (x : Request) (cfg : Settings) (built : Prepared)
    (raw : BackendReport) (times : Phases) : Option Analysis := do
  let (receiver,selection,fields) ← base p viaCLI x cfg built raw times
  let checked ← OriginalValidation.execute p.returns.validator built
    {raw with witness := fields.witness.map (·.value)}
  let calls := p.returns.outcome.dispatch.receiver.calls
  let _ ← CallRoute.validatorSlots calls x
  let result ← CallRoute.unwind calls x checked.result
  let _ ← if viaCLI then CallRoute.resume calls result else some result
  let returned ← ReportReturn.resumeReport (p.returns.code.forRequest x) fields checked times.validate
  return ⟨receiver,selection,returned⟩

theorem analyze_exact {mir cli : String} (p : ReportContinuation.Image mir cli)
    (viaCLI : Bool) (x : Request) (cfg : Settings) (built : Prepared)
    (raw : BackendReport) (times : Phases) :
    analyze p viaCLI x cfg built raw times =
      (ReportReturn.run p.returns viaCLI x cfg built raw times).map
        (Analysis.mk (ReceiverRoute.expectedTrace viaCLI x) (selectionView viaCLI)) := by
  unfold analyze ReportReturn.run
  rw [base_exact]
  cases OutcomeReport.report p.returns.outcome viaCLI x cfg built raw times <;>
    simp only [Bind.bind,Option.map_none,Option.map_some,Option.bind_none,Option.bind_some]
  cases viaCLI <;> simp only [Option.map_eq_bind,Option.bind_assoc,Bool.false_eq_true,↓reduceIte] <;> rfl

structure RenderInput where
  json : Bool
  stats : Bool
  ci : MatchCLI.CI
  rendering : Nat

def RenderInput.options (input : RenderInput) (phases : Phases) : Publication.Options :=
  ⟨input.json,input.stats,input.ci,phases,input.rendering⟩

def timings (fields : AuxRoute.ReportFields) (ms : Nat) : Option RenderContinuation.Times := do
  let old ← fields.baseTimings[5]?
  let oldTotal ← fields.baseTimings[6]?
  let updated ← runTiming pinnedTiming (fields.baseTimings.set 5 ms)
  let total ← updated[6]?
  return ⟨old,ms,oldTotal,total⟩

theorem timings_exact (fields : AuxRoute.ReportFields) (phases : Phases) (ms old : Nat)
    (typed : fields.baseTimings = timingFields phases 0 old)
    (fits : MatchJSON.Fits128 phases ms) :
    timings fields ms = some ⟨0,ms,old,MatchJSON.sum phases ms⟩ := by
  unfold timings
  rw [typed]
  change (runTiming pinnedTiming (timingFields phases ms old)).bind _ = _
  change MatchJSON.sum phases ms < 2^128 at fits
  rw [MatchRelA4ReportLeaves.refresh_total_fields_exact,ite_eq_left fits]
  rfl

/-- A successful print returns before dropping its draft and running
the CI policy. The policy reads the same report whose owner is released. -/
def finish {mir cli : String} (image : Image mir cli) (header : ByteArray)
    (input : RenderInput) (verdict : MatchCLI.Status) (bytes : ByteArray)
    (owner draft : Nat) : Option (Delivery.Seen × List Nat) := do
  guard (draft == if input.json then 138 else 175)
  let code ← Delivery.exit image.delivery.code input.ci.rule verdict (UInt8.ofNat input.ci.value)
  guard (CallRoute.release [owner,94,1] [132,133,138] image.cleanup.owners ||
    CallRoute.release [owner,94,1] [130,131,136] image.cleanup.owners)
  return (⟨.exit code,header ++ bytes,ByteArray.empty⟩,[draft,owner,94,1])

inductive Result where
  | direct (value : Except String (BackendReport × AuxRoute.ReportFields))
  | cli (seen : Delivery.Seen) (released : List Nat)

/-- The saved timing operands and the total refresh use the live
Report's u128 fields. Serialization failure skips the timing reads that
follow a successful serialization and proceeds directly to cleanup. -/
def publish {mir cli : String} (image : Image mir cli) (header : ByteArray)
    (x : Request) (cfg : Settings) (built : Prepared) (reply : BackendReport)
    (fields : AuxRoute.ReportFields) (phases : Phases) (input : RenderInput)
    (serialize : Serializer) (owner : Nat) : Option Result := do
  let (json,_) ← Delivery.select image.delivery.code input.json
  let branch : Sum (Delivery.Seen × List Nat) (ByteArray × Nat × Nat) ← if json then do
    let serialized := serialize fields
    let time ← match serialized with
      | .error _ => some ⟨0,0,0,0⟩
      | .ok _ => timings fields input.rendering
    let effect ← RenderContinuation.execute image.rendering.code image.rendering.returnCode.code
      header owner (serialized.map String.toUTF8) time
    match effect with
    | .terminated seen released => pure (Sum.inl (seen,released))
    | .ready bytes live => pure (Sum.inr (bytes,live,image.cleanup.jsonDraft))
  else do
    let time ← timings fields input.rendering
    let bytes ← RenderSites.textCall image.text.text (input.options phases) x cfg built reply time.newTotal
    pure (Sum.inr (bytes,owner,image.cleanup.textDraft))
  match branch with
  | .inl (seen,released) => return .cli seen released
  | .inr (bytes,report,draft) =>
    (finish image header input fields.verdict bytes report draft).map
      (fun (seen,released) => .cli seen released)

def resume {mir cli : String} (image : Image mir cli) (viaCLI : Bool) (header : ByteArray)
    (argv : List String) (x : Request) (cfg : Settings) (built : Prepared)
    (phases : Phases) (input : RenderInput) (serialize : Serializer)
    (analysis : Analysis) : Option Result := do
  let entry ← ReportContinuation.handoff image.rendering.returnCode.code viaCLI header argv analysis.returned
  match entry with
  | .direct result => return .direct result
  | .terminate seen => return .cli seen [94,1]
  | .publish reply fields owner =>
    publish image header x cfg built reply fields phases input serialize owner

structure Execution where
  analysis : Analysis
  result : Result

def run {mir cli : String} (image : Image mir cli) (viaCLI : Bool) (header : ByteArray)
    (argv : List String) (x : Request) (cfg : Settings) (built : Prepared)
    (raw : BackendReport) (phases : Phases) (input : RenderInput)
    (serialize : Serializer) : Option Execution := do
  let analysis ← analyze image.rendering.returnCode viaCLI x cfg built raw phases
  let result ← resume image viaCLI header argv x cfg built phases input serialize analysis
  return ⟨analysis,result⟩

def measured {mir cli : String} (image : Image mir cli) (viaCLI : Bool) (header : ByteArray)
    (argv : List String) (x : Request) (cfg : Settings) (built : Prepared)
    (timed : Clock.Result built.query) (json stats : Bool) (ci : MatchCLI.CI)
    (serialize : Serializer) : Option Execution :=
  run image viaCLI header argv x cfg built (RustNfaBackend.project built.profile timed.worker)
    timed.trace.phases ⟨json,stats,ci,timed.trace.rendering⟩ serialize


variable {mir cli : String}

theorem finish_exact (image : Image mir cli) (header : ByteArray)
    (input : RenderInput) (verdict : MatchCLI.Status) (bytes : ByteArray) :
    finish image header input verdict bytes 99 (if input.json then image.cleanup.jsonDraft else image.cleanup.textDraft) =
      some (⟨.exit (MatchCLI.exitCode input.ci verdict),header ++ bytes,ByteArray.empty⟩,
        [if input.json then 138 else 175,99,94,1]) := by
  unfold finish
  rw [Delivery.exit_exact]
  rcases image.cleanupExact with same | same <;> rw [same] <;> cases input.json <;> rfl

def draftTail (cfg : Settings) : MatchJSON.Text :=
  '\n' :: MatchJSON.semantics.emit cfg.dotNewline

/-- The canonical success value of the Serde service at the exact report
borrow. Rust's terminating print contributes the final LF later. -/
def serializerDraft (x : Request) (cfg : Settings) (built : Prepared)
    (reply : BackendReport) (phases : Phases) : String :=
  String.ofList (MatchJSON.assembled (Rendering.prefixJSON x cfg built reply phases)
    0 (MatchJSON.sum phases 0) (draftTail cfg))

theorem json_edits (image : Image mir cli) (header : ByteArray)
    (x : Request) (cfg : Settings) (built : Prepared) (reply : BackendReport)
    (phases : Phases) (ms : Nat) :
    RenderContinuation.execute image.rendering.code image.rendering.returnCode.code header 99
      (.ok (serializerDraft x cfg built reply phases).toUTF8)
      ⟨0,ms,MatchJSON.sum phases 0,MatchJSON.sum phases ms⟩ =
      some (.ready (Rendering.bytes x cfg built reply true false phases ms) 99) := by
  let head := Rendering.prefixJSON x cfg built reply phases
  let tail := draftTail cfg
  let old := MatchJSON.sum phases 0
  let full := MatchJSON.sum phases ms
  have edit₁ : JsonOut.edit "rendering_ms" 0 ms (MatchCLI.utf (MatchJSON.assembled head 0 old tail)) =
      some (.ok (MatchCLI.utf (MatchJSON.assembled head ms old tail))) :=
    JsonOut.edit_split _ _ _ head.text
      (MatchJSON.gap ++ ((MatchJSON.marker MatchJSON.total ++ MatchJSON.dec old) ++ tail)) head.safe.1
  have edit₂ : JsonOut.edit "total_ms" old full (MatchCLI.utf (MatchJSON.assembled head ms old tail)) =
      some (.ok (MatchCLI.utf (MatchJSON.assembled head ms full tail))) := by
    simp only [MatchJSON.separate_total]
    exact JsonOut.edit_split "total_ms" _ _ _ tail (MatchJSON.safe_to_total head ms)
  have reached := RenderContinuation.json_ready image.rendering header ⟨0,ms,old,full⟩ _ _ _ edit₁ edit₂
  rw [serializerDraft,String.toUTF8_eq_toByteArray]
  change RenderContinuation.execute image.rendering.code image.rendering.returnCode.code header 99
    (.ok (MatchCLI.utf (MatchJSON.assembled head 0 old tail))) ⟨0,ms,old,full⟩ =
    some (RenderContinuation.Effect.ready (MatchCLI.utf (Rendering.prettyJSON x cfg built reply phases ms)) 99)
  rw [reached,String.toUTF8_eq_toByteArray]
  change some (RenderContinuation.Effect.ready (MatchCLI.utf (MatchJSON.assembled head ms full tail) ++ MatchCLI.utf ['\n']) 99) = _
  rw [← JsonOut.utf_append,Rendering.prettyJSON,MatchJSON.line_end]
  simp only [head,tail,full,draftTail,MatchJSON.assembled,List.append_assoc,List.cons_append]

theorem publish_success (image : Image mir cli) (header : ByteArray)
    (x : Request) (cfg : Settings) (built : Prepared) (reply : BackendReport)
    (fields : AuxRoute.ReportFields) (phases : Phases) (input : RenderInput)
    (serialize : Serializer)
    (itsTimings : fields.baseTimings = timingFields phases 0 (MatchJSON.sum phases 0))
    (fits : MatchJSON.Fits128 phases input.rendering)
    (serialized : input.json = true →
      serialize fields = .ok (serializerDraft x cfg built reply phases)) :
    publish image header x cfg built reply fields phases input serialize 99 =
      some (.cli ⟨.exit (MatchCLI.exitCode input.ci fields.verdict),
          header ++ Rendering.bytes x cfg built reply input.json input.stats phases input.rendering,
          ByteArray.empty⟩ [if input.json then 138 else 175,99,94,1]) := by
  have text := image.textBound
  unfold publish
  rw [Delivery.select_exact]
  simp only [Bind.bind,Option.bind_some]
  cases mode : input.json with
  | false =>
    rw [ite_eq_right (by decide : ¬ false = true),timings_exact fields phases input.rendering _ itsTimings fits]
    simp only [Option.bind_some,text,RenderInput.options]
    have rendered := RenderSites.text_call (input.options phases) x cfg built reply
    simp only [RenderInput.options] at rendered
    rw [rendered]
    simp only [Option.bind_some,pure]
    have finished := finish_exact image header input fields.verdict
      (MatchCLI.utf (Rendering.text x cfg built reply input.stats phases input.rendering))
    simp only [mode,Bool.false_eq_true,↓reduceIte] at finished
    rw [finished]
    rfl
  | true =>
    rw [ite_eq_left rfl,serialized mode]
    simp only [timings_exact fields phases input.rendering _ itsTimings fits,Option.bind_some,
      Except.map,json_edits,pure]
    have finished := finish_exact image header input fields.verdict
      (Rendering.bytes x cfg built reply true false phases input.rendering)
    simp only [mode,↓reduceIte] at finished
    rw [finished]
    rfl

theorem serializer_residual (image : Image mir cli) (header : ByteArray)
    (x : Request) (cfg : Settings) (built : Prepared) (reply : BackendReport)
    (fields : AuxRoute.ReportFields) (phases : Phases) (input : RenderInput)
    (serialize : Serializer) (message : String)
    (json : input.json = true) (failed : serialize fields = .error message) :
    publish image header x cfg built reply fields phases input serialize 99 =
      some (.cli ⟨.exit 3,header,("internal error while rendering JSON: " ++ message ++ "\n").toUTF8⟩ [99,94,1]) := by
  simp only [publish,Delivery.select_exact,Bind.bind,Option.bind_some,json,↓reduceIte,failed,
    Except.map,RenderContinuation.serializer_residual,pure]

/-- A numeric edit failure on the reached report's draft drops that
draft before the report and the remaining CLI owners. Either edit
delivers the actual returned code and message to main. -/
theorem patch_residual (image : Image mir cli) (header : ByteArray)
    (x : Request) (cfg : Settings) (built : Prepared) (reply : BackendReport)
    (fields : AuxRoute.ReportFields) (phases : Phases) (input : RenderInput)
    (serialize : Serializer) (draft : String) (time : RenderContinuation.Times)
    (err : MatchRelG3CliControl.RunError)
    (json : input.json = true) (serialized : serialize fields = .ok draft)
    (saved : timings fields input.rendering = some time)
    (failed : JsonOut.edit "rendering_ms" time.old time.new draft.toUTF8 = some (.error err) ∨
      ∃ first, JsonOut.edit "rendering_ms" time.old time.new draft.toUTF8 = some (.ok first) ∧
        JsonOut.edit "total_ms" time.oldTotal time.newTotal first = some (.error err)) :
    publish image header x cfg built reply fields phases input serialize 99 =
      some (.cli ⟨.exit err.code,header,(String.ofList err.message ++ "\n").toUTF8⟩ [138,99,94,1]) := by
  have tail : RenderContinuation.execute image.rendering.code image.rendering.returnCode.code
      header 99 (.ok draft.toUTF8) time =
      some (.terminated ⟨.exit err.code,header,(String.ofList err.message ++ "\n").toUTF8⟩ [138,99,94,1]) := by
    obtain first | ⟨bytes,first,second⟩ := failed
    · exact RenderContinuation.first_patch_residual image.rendering header time _ err first
    · exact RenderContinuation.last_patch_residual image.rendering header time _ bytes err first second
  simp only [publish,Delivery.select_exact,Bind.bind,Option.bind_some,json,↓reduceIte,serialized,
    saved,Except.map,tail,pure]

theorem analysis_reaches (image : Image mir cli) (viaCLI : Bool) (x : Request)
    (cfg : Settings) (built : Prepared) (raw : BackendReport) (phases : Phases)
    {returned : ReportReturn.Returned}
    (reached : ReportReturn.run image.rendering.returnCode.returns viaCLI x cfg built raw phases =
      some returned) :
    analyze image.rendering.returnCode viaCLI x cfg built raw phases =
      some ⟨ReceiverRoute.expectedTrace viaCLI x,selectionView viaCLI,returned⟩ := by
  rw [analyze_exact,reached]
  rfl

theorem direct_report (image : Image mir cli) (header : ByteArray) (argv : List String)
    (x : Request) (cfg : Settings) (built : Prepared) (raw reply : BackendReport)
    (phases : Phases) (input : RenderInput) (serialize : Serializer) (fields : AuxRoute.ReportFields)
    (reached : ReportReturn.run image.rendering.returnCode.returns false x cfg built raw phases =
      some (.report reply fields)) :
    run image false header argv x cfg built raw phases input serialize =
      some ⟨⟨ReceiverRoute.expectedTrace false x,selectionView false,.report reply fields⟩,
        .direct (.ok (reply,fields))⟩ := by
  simp only [run,analysis_reaches _ _ _ _ _ _ _ reached,Bind.bind,Option.bind_some,resume,
    (ReportContinuation.accepted_report_owner image.rendering.returnCode header argv reply fields).1]
  rfl

theorem cli_report (image : Image mir cli) (header : ByteArray) (argv : List String)
    (x : Request) (cfg : Settings) (built : Prepared) (raw reply : BackendReport)
    (phases : Phases) (input : RenderInput) (serialize : Serializer) (fields : AuxRoute.ReportFields)
    (reached : ReportReturn.run image.rendering.returnCode.returns true x cfg built raw phases =
      some (.report reply fields)) :
    run image true header argv x cfg built raw phases input serialize =
      (publish image header x cfg built reply fields phases input serialize 99).map
        (Execution.mk ⟨ReceiverRoute.expectedTrace true x,selectionView true,.report reply fields⟩) := by
  simp only [run,analysis_reaches _ _ _ _ _ _ _ reached,Bind.bind,Option.bind_some,resume,
    (ReportContinuation.accepted_report_owner image.rendering.returnCode header argv reply fields).2]
  cases publish image header x cfg built reply fields phases input serialize 99 <;> rfl

theorem internal (image : Image mir cli) (viaCLI : Bool) (header : ByteArray) (argv : List String)
    (x : Request) (cfg : Settings) (built : Prepared) (raw : BackendReport)
    (phases : Phases) (input : RenderInput) (serialize : Serializer) (word message : String)
    (reached : ReportReturn.run image.rendering.returnCode.returns viaCLI x cfg built raw phases =
      some (.internal word message)) :
    run image viaCLI header argv x cfg built raw phases input serialize =
      some ⟨⟨ReceiverRoute.expectedTrace viaCLI x,selectionView viaCLI,.internal word message⟩,
        if viaCLI then
          .cli ⟨.exit 3,header,ReportContinuation.stderr argv message⟩ [94,1]
        else .direct (.error message)⟩ := by
  simp only [run,analysis_reaches _ _ _ _ _ _ _ reached,Bind.bind,Option.bind_some,resume]
  cases viaCLI with
  | false => rw [(ReportContinuation.rejected_report_error image.rendering.returnCode header argv word message).1]; rfl
  | true => rw [(ReportContinuation.rejected_report_error image.rendering.returnCode header argv word message).2]; rfl


/-- Original-language rejection supplies its own reached validator
trace. The caller needs only the prepared input and a corrupted witness
on a report taking the constructor's witness arm. -/
theorem rejected_witness (image : Image mir cli) (header : ByteArray) (argv : List String)
    (x : Request) (cfg : Settings) (built : Prepared) (raw : BackendReport)
    (phases : Phases) (input : RenderInput) (serialize : Serializer)
    {rs : RustNfaArena.Resources} {q : RegexScalarCodec.QueryInput} {word : String}
    (prepared : RegexAbsenceCertificate.prepare rs q = some built)
    (fits : AuxRoute.baseTotal phases < 2^128)
    (decided : raw.status = .decided) (present : raw.witness = some word)
    (invalid : RustSearchWitness.decode word ∉ RegexAbsenceCertificate.counterexampleLanguage q) :
    ∃ message, ∀ viaCLI,
      run image viaCLI header argv x cfg built raw phases input serialize =
        some ⟨⟨ReceiverRoute.expectedTrace viaCLI x,selectionView viaCLI,.internal word message⟩,
          if viaCLI then .cli ⟨.exit 3,header,ReportContinuation.stderr argv message⟩ [94,1]
          else .direct (.error message)⟩ := by
  let p := image.rendering.returnCode.returns
  let fields := OutcomeReport.model x cfg built raw phases
  let draft := {raw with witness := fields.witness.map MatchReport.Evidence.value}
  have stored : draft.witness = some word := by
    change (OutcomeReport.expectedWitness x raw).map MatchReport.Evidence.value = some word
    simp [OutcomeReport.expectedWitness,OutcomeReport.found,decided,present,
      MatchRelA4ReportLeaves.witnessNew]
  have result : OriginalValidation.validate p.validator built draft =
      some (Validation.validate built.profile draft) := by
    rw [OriginalValidation.validate_exact,WitnessReplay.validate_prepared_exact]
  obtain ⟨trace,replayed,_⟩ := Option.map_eq_some_iff.mp result
  have bad := (OriginalValidation.classified p.validator prepared stored replayed).2.2.2.1.mpr invalid
  obtain ⟨message,_,returned⟩ := ReportReturn.rejected_return p x fields phases built draft stored replayed bad
  have writes : p.code.forRequest x = ReportReturn.expected.unary := by
    rw [p.codeExact]
    cases x <;> rfl
  refine ⟨message,fun viaCLI => internal image viaCLI header argv x cfg built raw phases input serialize word message ?_⟩
  rw [ReportReturn.run_exact _ _ _ _ _ _ _ fits]
  change (OriginalValidation.execute p.validator built draft).bind
    (fun t => ReportReturn.resumeReport ReportReturn.expected.unary fields t phases.validate) = _
  rw [replayed,Option.bind_some,← writes,returned]

theorem verdict_exact {language : Set (List Scalar)} (x : Request) (reply : BackendReport)
    (sound : RustNfaBackend.SoundReport language x.onWitness reply) :
    OutcomeReport.verdict x reply = Publication.status reply.verdict := by
  cases stop : reply.status with
  | decided =>
    rw [RustNfaBackend.SoundReport,stop] at sound
    obtain ⟨word,bit,present,_⟩ | ⟨bit,present,_⟩ := sound
    · cases x with
      | empty => simp [OutcomeReport.verdict,stop,Publication.status,bit,present,RelationModel.Request.onWitness]
      | pair k => cases k <;> simp [OutcomeReport.verdict,stop,Publication.status,bit,present,RelationModel.Request.onWitness]
    · cases x with
      | empty => simp [OutcomeReport.verdict,stop,Publication.status,bit,present,RelationModel.Request.onWitness]
      | pair k => cases k <;> simp [OutcomeReport.verdict,stop,Publication.status,bit,present,RelationModel.Request.onWitness]
  | timeout =>
    rw [RustNfaBackend.SoundReport,stop] at sound
    simp [OutcomeReport.verdict,stop,Publication.status,sound.1]
  | stateLimit =>
    rw [RustNfaBackend.SoundReport,stop] at sound
    simp [OutcomeReport.verdict,stop,Publication.status,sound.1]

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

/-- Acceptance picks the reached analysis for both callers. CLI success
uses that report's phases, rendering span, actual flags and CI policy.
An external JSON service equation is needed only for the ordinary byte
identity. The text case and the direct caller require no such equation. -/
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
      ∀ serialize : Serializer,
        measured image false header argv x cfg p.graphs r.timed opts.json opts.stats opts.ci serialize =
          some ⟨⟨ReceiverRoute.expectedTrace false x,selectionView false,.report pk.result.reply fields⟩,
            .direct (.ok (pk.result.reply,fields))⟩ ∧
        ((opts.json = true →
          serialize fields = .ok (serializerDraft x cfg p.graphs pk.result.reply pk.clock.phases)) →
        measured image true header argv x cfg p.graphs r.timed opts.json opts.stats opts.ci serialize =
          some ⟨⟨ReceiverRoute.expectedTrace true x,selectionView true,.report pk.result.reply fields⟩,
            .cli claim [if opts.json then 138 else 175,99,94,1]⟩) := by
  obtain ⟨l,p,r,agreement,returned⟩ := ReportLanguages.accepted program digest ok
  have retained := agreement
  obtain ⟨_,_,replay,seen,_,_,_,_,_,_,_,_,_,integrated,_,_⟩ := agreement
  have price := ((IntegratedRoute.preflight_iff program.base.route).mp integrated.1).2.2
  obtain ⟨_,reviewed,_⟩ := PinTransport.forward price replay
  obtain ⟨_,_,recovered⟩ := Option.bind_eq_some_iff.mp reviewed
  have observed := (RouteEnvelope.recover_sound pg.guarded.image recovered).1
  obtain ⟨_,ran,_,branch,valid⟩ := Clock.run_exact (ReportReturn.observed_clock_run observed)
  let cfg := (RouteEnvelope.env pin l.route).cfg
  have positive : 0 < cfg.cap.toNat := (RouteEnvelope.env pin l.route).accepted.2.2
  have refines := worker_refines pg.guarded.image.pipeline.base.worker p.graphs.query
  have checked := validation_projects p.graphs.profile r.timed.worker (fun word found =>
    (Worker.found_minimum refines p.graphs.profile cfg.cap.toNat cfg.deadline.toNat
      r.timed.trace.clock positive r.timed.worker ran word found).1)
  obtain ⟨actual,_,worked,_,_,_,_,trail⟩ := Worker.terminates refines p.graphs.profile
    cfg.cap.toNat cfg.deadline.toNat (cfg.cap.toNat * RustSearchResources.fanout p.graphs.query)
    r.timed.trace.clock positive (Nat.le_refl _)
  have sameWorker := Option.some.inj (worked.symm.trans ran)
  subst actual
  have reached (viaCLI : Bool) := ReportReturn.measured_exact image.rendering.returnCode.returns viaCLI
    l.route.val.fields.request l.route.val.cfg.settings p.graphs r.timed valid branch checked
  have fits := (Clock.valid_clock _ valid).2
  refine ⟨l,p,r,retained,returned,?_⟩
  dsimp only
  constructor
  · intro word found
    have wordLength := (RustSearchWitness.encode_decode_witness word).2
    have bytes := WitnessBytes.found_bytes program.base.reconstruction trail found
    change WitnessBytes.extract program.base.path r.timed.worker.after.store
        (WitnessReplay.allowance l.route.val.cfg.cap.toNat) = _ at bytes
    dsimp only [ReceiptDetail.packet,CommandTrace.packet]
    constructor
    · rw [bytes]
      simp [ReportReturn.measuredFields,RustNfaBackend.project,found,MatchRelA4ReportLeaves.witnessNew]
    · simp [ReportReturn.measuredFields,RustNfaBackend.project,found,MatchRelA4ReportLeaves.witnessNew,wordLength]
  intro serialize
  constructor
  · exact direct_report _ _ _ _ _ _ _ _ _ _ _ _ (reached false)
  · intro serialized
    unfold measured
    rw [cli_report _ _ _ _ _ _ _ _ _ _ _ _ (reached true),
      publish_success _ _ _ _ _ _ _ _ _ _ rfl fits serialized]
    have sameVerdict := verdict_exact _ _ returned.findings.verdict.witnesses
    dsimp only [ReceiptDetail.packet,CommandTrace.packet] at sameVerdict
    have sameSeen := (PairedOutput.old_packet early l p r (PinTransport.earlier limits l)).symm.trans seen
    have observed :
        (⟨.exit (MatchCLI.exitCode
             (Observed.configure (RouteEnvelope.env pin l.route) r.timed.trace).options.ci
             (ReportReturn.measuredFields l.route.val.fields.request l.route.val.cfg.settings p.graphs
               (RustNfaBackend.project p.graphs.profile r.timed.worker) r.timed.trace.phases).verdict),
           PairedOutput.prefixBytes early l ++ Rendering.bytes l.route.val.fields.request
             l.route.val.cfg.settings p.graphs (RustNfaBackend.project p.graphs.profile r.timed.worker)
             (RouteEnvelope.env pin l.route).options.json (RouteEnvelope.env pin l.route).options.stats
             r.timed.trace.phases r.timed.trace.rendering, ByteArray.empty⟩ : Delivery.Seen) = claim := by
      unfold ReportReturn.measuredFields OutcomeReport.model
      dsimp only
      rw [sameVerdict]
      have settingsEq :
          Rendering.settings l.route.val.cfg.policy l.route.val.cfg.cap.toNat l.route.val.cfg.deadline.toNat =
            l.route.val.cfg.settings := by
        unfold Rendering.settings MatchRelG3RawNfa.NativeConfig.settings MatchJSON.settings
        cases l.route.val.cfg.policy.alphabet <;> rfl
      change (⟨.exit (MatchCLI.exitCode
          (Observed.configure (RouteEnvelope.env pin l.route) r.timed.trace).options.ci
          (Publication.status (RustNfaBackend.project p.graphs.profile r.timed.worker).verdict)),
        PairedOutput.prefixBytes early l ++ Rendering.bytes l.route.val.fields.request
          (Rendering.settings l.route.val.cfg.policy l.route.val.cfg.cap.toNat l.route.val.cfg.deadline.toNat)
          p.graphs (RustNfaBackend.project p.graphs.profile r.timed.worker)
          (RouteEnvelope.env pin l.route).options.json (RouteEnvelope.env pin l.route).options.stats
          r.timed.trace.phases r.timed.trace.rendering, ByteArray.empty⟩ : Delivery.Seen) = claim at sameSeen
      rw [settingsEq] at sameSeen
      exact sameSeen
    simp only [Option.map_some]
    exact congrArg (fun result => some (Execution.mk _ (.cli result _))) observed

end RegexRel.SourceRelation.Checked.AnalysisRender
