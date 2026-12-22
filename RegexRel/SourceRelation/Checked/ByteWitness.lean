module

public import RegexRel.SourceRelation.Checked.WitnessConstructor
public import RegexRel.SourceRelation.Checked.PredecessorArray
public import RegexRel.SourceRelation.Checked.AnalysisValidatorFormat

/-! Pass the selected predecessor bytes to the witness constructor and
to each original graph validator. The same verified buffer survives the
String dereferences, while diagnostic formatting uses its decoded text. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.ByteWitness

open SourceMatch
open SourceMatch.Trust
open RelationModel (Request)
open RegexAbsenceCertificate (Prepared)
open RustNfaArena (Nfa)
open RustSearchMachine (Query Profile)
open RustSearchDriver (Report DriverTrace)
open RustNfaBackend (BackendReport project)
open RustSearchWitness (encode)
open MatchJSON (Settings Phases)
open WitnessReplay (Trace)

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

structure Buffer where
  bytes : ByteArray
  text : String
  utf8 : bytes = text.toUTF8

def Buffer.ofText (text : String) : Buffer := ⟨text.toUTF8,text,rfl⟩

def Buffer.read (bytes : ByteArray) : Option Buffer :=
  match h : String.fromUTF8? bytes with
  | none => none
  | some text => some ⟨bytes,text,(MatchJSON.utf8_iff bytes text).mp h⟩

theorem Buffer.read_text (text : String) : Buffer.read text.toUTF8 = some (Buffer.ofText text) := by
  have exactRead : String.fromUTF8? text.toUTF8 = some text :=
    (MatchJSON.utf8_iff text.toUTF8 text).mpr rfl
  unfold Buffer.read
  split
  · rename_i h
    cases h.symm.trans exactRead
  · rename_i v h
    cases Option.some.inj (h.symm.trans exactRead)
    rfl

structure Image (mir cli : String) where
  caller : AnalysisValidatorFormat.Image mir cli
  constructor : WitnessConstructor.Image mir
  path : ReconstructionRoute.Program
  reconstruction : ReconstructionRoute.decode mir = some path

def decode (mir cli : String) : Option (Image mir cli) := do
  let caller ← AnalysisValidatorFormat.decode mir cli
  let ctor ← WitnessConstructor.decode mir
  match h : ReconstructionRoute.decode mir with
  | none => none
  | some p => some ⟨caller,ctor,p,h⟩

variable {mir cli : String}

def member (image : OriginalValidation.Image mir) (g : Nfa) (side : RustSearchMachine.Side g)
    (buffer : Buffer) : Option Bool :=
  let c := image.iterator
  let ran := ScalarRoute.executeBytes c.program (EdgeRoute.methods c.edges) g side.capacity buffer.bytes
  (ran.result.bind MatchRelA4Matches.Result.observe).map (·.exit.bit)

theorem member_exact (image : OriginalValidation.Image mir) (g : Nfa) (side : RustSearchMachine.Side g)
    (buffer : Buffer) : member image g side buffer = OriginalValidation.member image g side buffer.text := by
  rw [member, buffer.utf8, ← ScalarRoute.member_exact]
  rfl

def withWitness (raw : BackendReport) (w : Option Buffer) : BackendReport :=
  {raw with witness := w.map Buffer.text}

def validate (image : Image mir cli) (built : Prepared) (raw : BackendReport)
    (w : Option Buffer) : Option Trace :=
  let p := image.caller.caller.returns.validator
  let report := withWitness raw w
  let unary g side := fun _ => w.bind (member p g side)
  match built with
  | ⟨.single g,side⟩ =>
    image.caller.validator.unaryRun p.sites.sites (unary g side) report
  | ⟨.product k l r,(left,right)⟩ =>
    image.caller.validator.binaryRun p.sites.sites p.sites.product.classifier k
      (fun operand _ => match operand with
        | .left => w.bind (member p l left)
        | .right => w.bind (member p r right)) report

theorem validate_exact (image : Image mir cli) (built : Prepared) (raw : BackendReport)
    (w : Option Buffer) :
    validate image built raw w = AnalysisValidatorFormat.validate image.caller built (withWitness raw w) := by
  obtain ⟨q,profile⟩ := built
  cases q with
  | single g =>
    unfold validate AnalysisValidatorFormat.validate AnalysisValidatorFormat.simulate
      AnalysisValidatorFormat.Code.unaryRun
    cases w with
    | none => simp [withWitness]
    | some => simp [withWitness, member_exact]; rfl
  | product k l r =>
    obtain ⟨left,right⟩ := profile
    unfold validate AnalysisValidatorFormat.validate AnalysisValidatorFormat.simulate
      AnalysisValidatorFormat.Code.binaryRun
    cases w with
    | none => simp [withWitness]
    | some buf =>
      cases first : image.caller.caller.returns.validator.sites.sites.firstGraph <;>
        cases second : image.caller.caller.returns.validator.sites.sites.secondGraph <;>
        simp [withWitness, member_exact, first, second] <;> rfl

def fetch (p : ReconstructionRoute.Program) (cap : Nat) {q : Query}
    (worker : Report q) : Option (Option Buffer) :=
  match worker.reason with
  | .found _ => do
    let bytes ← PredecessorArray.extract p worker.after.store (WitnessReplay.allowance cap)
    match bytes with
    | none => return none
    | some bytes => (Buffer.read bytes).map some
  | _ => some none

theorem fetch_exact (image : Image mir cli) {q : Query} {profile : Profile q}
    {cap deadline next : Nat} {clock : RustSearchExpand.ObservationSupply}
    {before : RustSearchInit.State q} {worker : Report q}
    (ran : DriverTrace profile cap deadline clock before next worker) :
    fetch image.path cap worker =
      some (match worker.reason with | .found w => some (Buffer.ofText (encode w)) | _ => none) := by
  cases state : worker.reason with
  | found word =>
    have bytes := WitnessBytes.found_bytes image.reconstruction ran state
    simp only [fetch,state,PredecessorArray.extract_exact,bytes,Bind.bind,Option.bind_some,
      Buffer.read_text,Option.map_some]
  | exhausted | timeoutHead | timeoutExpansion | stateLimit => simp [fetch, state]

/-- On the Found branch use the predecessor buffer for the provisional
tag as well as for the witness. The validator independently computes
the final tag on the two original graphs. -/
def draft (built : Prepared) (worker : Report built.query) (w : Option Buffer) : BackendReport :=
  let visits := worker.after.store.nodes.length
  let transitions := worker.after.generated
  match worker.reason with
  | .found _ =>
    ⟨.decided,some (RustNfaBackend.foundVerdict built.query),w.map Buffer.text,
      w.bind (fun buf => RustNfaBackend.replayTag built.query built.profile
        (RustSearchWitness.decode buf.text)),visits,transitions⟩
  | .exhausted => ⟨.decided,some (!RustNfaBackend.foundVerdict built.query),none,none,visits,transitions⟩
  | .timeoutHead _ | .timeoutExpansion .. => ⟨.timeout,none,none,none,visits,transitions⟩
  | .stateLimit .. => ⟨.stateLimit,none,none,none,visits,transitions⟩

theorem draft_exact (built : Prepared) (worker : Report built.query) :
    let w := match worker.reason with | .found w => some (Buffer.ofText (encode w)) | _ => none
    draft built worker w = project built.profile worker := by
  cases state : worker.reason with
  | found word =>
    simp [draft, project, state, Buffer.ofText, (RustSearchWitness.encode_decode_witness word).1]
  | exhausted | timeoutHead | timeoutExpansion | stateLimit => simp [draft, project, state]

def construct (image : Image mir cli) (x : Request) (raw : BackendReport)
    (w : Option Buffer) (arm : OutcomeReport.Arm) : Option (Option MatchReport.Evidence) :=
  if arm.witness then do
    let buf ← w
    let code := image.caller.caller.returns.outcome.code
    (image.constructor.code.execute buf.text buf.bytes (code.initialRelation x raw.relation)).map some
  else some none

/-- New and both validator calls use the predecessor buffer. Only the
success/error handoff and timing observations are delegated to the
existing admitted caller continuations. -/
def report (image : Image mir cli) (viaCLI : Bool) (x : Request) (cfg : Settings) (built : Prepared)
    (raw : BackendReport) (w : Option Buffer) (times : Phases) : Option AuxRoute.ReportFields := do
  let out := image.caller.caller.returns.outcome
  let raw := withWitness raw w
  let (_,metadata) ← DispatchRoute.resolve out.dispatch viaCLI canonical x
  let arm ← out.code.select out.dispatch.receiver.calls x (OutcomeReport.tag raw)
  let proof ← construct image x raw w arm
  let assumptions ← AuxRoute.assumptions out.auxiliary cfg
  let r := OutcomeReport.runtime metadata.fields metadata.selection assumptions
  let args := AuxRoute.arguments arm.diagnostic cfg built raw times proof
  let _ ← CallRoute.reportSlots out.dispatch.receiver.calls x
  let value ← AuxRoute.runBase r {args with verdict := arm.verdict} x
  AuxRoute.project value

private theorem construct_exact (image : Image mir cli) (x : Request) (raw : BackendReport)
    (w : Option Buffer) :
    let code := image.caller.caller.returns.outcome.code
    let arm := ⟨OutcomeReport.expectedPC x (withWitness raw w),
      OutcomeReport.verdict x (withWitness raw w), Rendering.diagnostic x (withWitness raw w),
      OutcomeReport.found (withWitness raw w)⟩
    construct image x (withWitness raw w) w arm =
      code.constructWitness arm x (withWitness raw w) := by
  obtain ⟨status,verdict,value,relation,nodes,transitions⟩ := raw
  cases status <;> cases w <;>
    simp [construct, withWitness, OutcomeReport.found, OutcomeReport.Code.constructWitness]
  rename_i buf
  rw [buf.utf8, WitnessConstructor.execute_pinned]

theorem report_exact (image : Image mir cli) (viaCLI : Bool) (x : Request) (cfg : Settings)
    (built : Prepared) (raw : BackendReport) (w : Option Buffer) (times : Phases) :
    report image viaCLI x cfg built raw w times =
      OutcomeReport.report image.caller.caller.returns.outcome viaCLI x cfg built (withWitness raw w) times := by
  simp only [report,OutcomeReport.report,OutcomeReport.select_exact,construct_exact,Bind.bind,Option.bind_some]

private theorem report_witness (image : Image mir cli) (viaCLI : Bool) (x : Request) (cfg : Settings)
    (built : Prepared) (raw : BackendReport) (w : Option Buffer) (times : Phases)
    {fields : AuxRoute.ReportFields} (h : report image viaCLI x cfg built raw w times = some fields) :
    fields.witness.map (·.value) = (if OutcomeReport.found (withWitness raw w) then w else none).map Buffer.text := by
  rw [report_exact,OutcomeReport.report_exact] at h
  split at h
  · obtain rfl := Option.some.inj h.symm
    cases raw.status <;> cases w <;> simp [OutcomeReport.model,OutcomeReport.expectedWitness,
      OutcomeReport.found,withWitness,MatchRelA4ReportLeaves.witnessNew]
  · contradiction

def returned (image : Image mir cli) (viaCLI : Bool) (x : Request) (cfg : Settings)
    (built : Prepared) (raw : BackendReport) (w : Option Buffer) (times : Phases) :
    Option ReportReturn.Returned := do
  let p := image.caller.caller.returns
  let fields ← report image viaCLI x cfg built raw w times
  let active := if OutcomeReport.found (withWitness raw w) then w else none
  let trace ← validate image built raw active
  let calls := p.outcome.dispatch.receiver.calls
  let _ ← CallRoute.validatorSlots calls x
  let result ← CallRoute.unwind calls x trace.result
  let _ ← if viaCLI then CallRoute.resume calls result else some result
  ReportReturn.resumeReport (p.code.forRequest x) fields trace times.validate

theorem returned_exact (image : Image mir cli) (viaCLI : Bool) (x : Request) (cfg : Settings)
    (built : Prepared) (raw : BackendReport) (w : Option Buffer) (times : Phases) :
    returned image viaCLI x cfg built raw w times =
      AnalysisValidatorFormat.returned image.caller viaCLI x cfg built (withWitness raw w) times := by
  simp only [returned, AnalysisValidatorFormat.returned]
  cases h : report image viaCLI x cfg built raw w times with
  | none => rw [← report_exact, h]; rfl
  | some fields =>
    have same := report_witness image viaCLI x cfg built raw w times h
    rw [← report_exact, h]
    simp only [Bind.bind,Option.bind_some,validate_exact]
    have input : withWitness raw (if OutcomeReport.found (withWitness raw w) then w else none) =
      {withWitness raw w with witness := fields.witness.map (·.value)} := by
      rw [same]
      rfl
    rw [input]

def run (image : Image mir cli) (viaCLI : Bool) (header : ByteArray) (args : List String)
    (x : Request) (cfg : Settings) (built : Prepared) (raw : BackendReport) (w : Option Buffer)
    (times : Phases) : Option ReportContinuation.Exit := do
  let _ ← ReceiverSelection.atReport image.caller.caller.accessor viaCLI x
  let done ← returned image viaCLI x cfg built raw w times
  AnalysisValidatorFormat.handoff image.caller viaCLI header args done

theorem run_exact (image : Image mir cli) (viaCLI : Bool) (header : ByteArray)
    (args : List String) (x : Request) (cfg : Settings) (built : Prepared) (raw : BackendReport)
    (w : Option Buffer) (times : Phases) :
    run image viaCLI header args x cfg built raw w times =
      AnalysisValidatorFormat.run image.caller viaCLI header args x cfg built (withWitness raw w) times := by
  simp only [run, AnalysisValidatorFormat.run, returned_exact]

def measured (image : Image mir cli) (viaCLI : Bool) (header : ByteArray) (args : List String)
    (x : Request) (cfg : Settings) (built : Prepared) (cap : Nat) (timed : Clock.Result built.query) :
    Option ReportContinuation.Exit := do
  let w ← fetch image.path cap timed.worker
  run image viaCLI header args x cfg built (draft built timed.worker w) w timed.trace.phases

theorem measured_exact (image : Image mir cli) (viaCLI : Bool) (header : ByteArray)
    (args : List String) (x : Request) (cfg : Settings) (built : Prepared) (cap deadline next : Nat)
    (timed : Clock.Result built.query) {before : RustSearchInit.State built.query}
    (ran : DriverTrace built.profile cap deadline timed.trace.clock before next timed.worker) :
    measured image viaCLI header args x cfg built cap timed =
      AnalysisValidatorFormat.measured image.caller viaCLI header args x cfg built timed := by
  simp only [measured, fetch_exact image ran, Bind.bind, Option.bind_some, run_exact,
    AnalysisValidatorFormat.measured, draft_exact]
  congr 1
  cases h : timed.worker.reason <;> simp [withWitness, project, h, Buffer.ofText]

open RelationEvidence
open HeaderRoute (Launch)
open MeteredRoute (Price)
open BudgetedHeaders (Limit)
open MatchRelG3CliEndpoint (Format)

/-- The admitted receipt supplies the worker trace and its cap. The
predecessor-derived buffer drives both measured returns, with the final
verdict, witness order, direction and cutoff facts of the original inputs. -/
theorem accepted {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
    {I S σ : Type} [BEq σ] [LawfulBEq σ]
    (program : VerifiedRoute.Program pg)
    (image : Image pin.mir pg.guarded.image.cli) (digest : KeyRoute.Feed → σ)
    {target : String} {early : Bool} {limit : Limit} {limits : Schema.Limits}
    {svc : Startup.Services} {argv : List String} {fs : MatchRelG3ConfigFile.Services I S}
    {fmt : Format I S} {raw : List ClockSites.Reading} {file : ByteArray}
    {claim : Delivery.Seen} {ans : PairedReceipt.Pair}
    (ok : VerifiedRoute.check program target early limit limits svc argv fs fmt raw file claim = some ans)
    (header : ByteArray) :
    ∃ (l : Launch) (p : Price) (r : Observed.Run p.graphs),
      ReportLanguages.Returned program limits ans l p r ∧
      let pk := ReceiptDetail.packet pin (PinTransport.extend limits) l p r
      let x := l.route.val.fields.request
      let cfg := l.route.val.cfg
      let cap := cfg.cap.toNat
      let fields := ReportReturn.measuredFields x cfg.settings p.graphs pk.result.reply pk.clock.phases
      (fetch image.path cap r.timed.worker =
        some (match r.timed.worker.reason with | .found w => some (Buffer.ofText (encode w)) | _ => none)) ∧
      measured image false header argv x cfg.settings p.graphs cap r.timed =
        some (.direct (.ok (pk.result.reply,fields))) ∧
      measured image true header argv x cfg.settings p.graphs cap r.timed =
        some (.publish pk.result.reply fields 99) := by
  obtain ⟨l,p,r,agreement,returned⟩ := ReportLanguages.accepted program digest ok
  have price := ((IntegratedRoute.preflight_iff program.base.route).mp agreement.1).2.2
  obtain ⟨_,reviewed,_⟩ := PinTransport.forward price agreement.2.2.1
  obtain ⟨_,_,recovered⟩ := Option.bind_eq_some_iff.mp reviewed
  have observed := (RouteEnvelope.recover_sound pg.guarded.image recovered).1
  obtain ⟨_,ran,_,branch,valid⟩ := Clock.run_exact (ReportReturn.observed_clock_run observed)
  let cfg := (RouteEnvelope.env pin l.route).cfg
  have positive : 0 < cfg.cap.toNat := (RouteEnvelope.env pin l.route).accepted.2.2
  let workerImage := pg.guarded.image.pipeline.base.worker
  have refines := worker_refines workerImage p.graphs.query
  obtain ⟨reply,_,exec,_,_,_,_,trace⟩ :=
    Worker.terminates refines p.graphs.profile cfg.cap.toNat cfg.deadline.toNat
      (cfg.cap.toNat * RustSearchResources.fanout p.graphs.query)
      r.timed.trace.clock positive (Nat.le_refl _)
  have same : reply = r.timed.worker := Option.some.inj (exec.symm.trans ran)
  rw [same] at trace
  have projections := validation_projects p.graphs.profile r.timed.worker (fun word found =>
    (Worker.found_minimum refines p.graphs.profile cfg.cap.toNat cfg.deadline.toNat
      r.timed.trace.clock positive r.timed.worker ran word found).1)
  have post := fun viaCLI => ReportReturn.measured_exact image.caller.caller.returns viaCLI
    l.route.val.fields.request l.route.val.cfg.settings p.graphs r.timed valid branch projections
  refine ⟨l,p,r,returned,fetch_exact image trace,?_⟩
  have rewind (viaCLI : Bool) := measured_exact image viaCLI header argv l.route.val.fields.request
    l.route.val.cfg.settings p.graphs cfg.cap.toNat cfg.deadline.toNat 0 r.timed trace
  change (measured image false header argv l.route.val.fields.request l.route.val.cfg.settings
    p.graphs cfg.cap.toNat r.timed = _) ∧
    (measured image true header argv l.route.val.fields.request l.route.val.cfg.settings
      p.graphs cfg.cap.toNat r.timed = _)
  rw [rewind false, rewind true]
  simp only [AnalysisValidatorFormat.measured_exact, ReportContinuation.measured,
    ReceiverSelection.at_report, post, Bind.bind, Option.bind_some]
  exact ReportContinuation.accepted_report_owner image.caller.caller header argv _ _

end RegexRel.SourceRelation.Checked.ByteWitness
