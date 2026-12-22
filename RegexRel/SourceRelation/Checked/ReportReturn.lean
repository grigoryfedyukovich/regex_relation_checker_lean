module

public import RegexRel.SourceRelation.Checked.OutcomeReport

/-! Interpret the validator's writes to the already constructed Report.
The success branch replaces the relation string and refreshes elapsed
fields. The bypass branch preserves the entire report. The internal error
contains the formatted diagnostic and leaves the pre-validation field
values behind. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.ReportReturn

open SourceMatch
open RelationModel (Request)
open RegexAbsenceCertificate (Prepared)
open RustNfaBackend (BackendReport)
open MatchJSON (Phases Settings)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure Writes where
  relation : Nat
  timing : Nat
  deriving DecidableEq, Repr

structure Code where
  unary : Writes
  binary : Writes
  deriving DecidableEq, Repr

def expected : Code := ⟨⟨1,4⟩,⟨1,4⟩⟩

def readCode (rows : Array String) : Option Code := do
  let _ ← CallRoute.lines rows [
    (16625,r#"        _17 = AnalyzeError::Internal(move _18);"#),
    (16626,r#"        _0 = Result::<(), AnalyzeError>::Err(move _17);"#),
    (16636,r#"        drop(((*_5).1: std::string::String)) -> [return: bb19, unwind unreachable];"#),
    (16647,r#"        _34 = Duration::as_millis(move _35) -> [return: bb21, unwind unreachable];"#),
    (16652,r#"        _39 = &mut (((*_1).7: report::Statistics).7: report::Timings);"#),
    (16653,r#"        _38 = Timings::refresh_total(move _39) -> [return: bb22, unwind unreachable];"#),
    (16781,r#"        _11 = AnalyzeError::Internal(move _12);"#),
    (16782,r#"        _0 = Result::<(), AnalyzeError>::Err(move _11);"#),
    (16787,r#"        drop(((*_3).1: std::string::String)) -> [return: bb14, unwind unreachable];"#),
    (16798,r#"        _23 = Duration::as_millis(move _24) -> [return: bb16, unwind unreachable];"#),
    (16803,r#"        _28 = &mut (((*_1).7: report::Statistics).7: report::Timings);"#),
    (16804,r#"        _27 = Timings::refresh_total(move _28) -> [return: bb17, unwind unreachable];"#)]
  let [ur,ut,br,bt] ← CallRoute.lines rows [
    (16791,r#"        ((*_3).§: std::string::String) = move _21;"#),
    (16802,r#"        ((((*_1).7: report::Statistics).7: report::Timings).§: u128) = move _23;"#),
    (16640,r#"        ((*_5).§: std::string::String) = move _33;"#),
    (16651,r#"        ((((*_1).7: report::Statistics).7: report::Timings).§: u128) = move _34;"#)] | none
  return ⟨⟨ur,ut⟩,⟨br,bt⟩⟩

structure Image (mir cli : String) where
  outcome : OutcomeReport.Image mir cli
  validator : OriginalValidation.Image mir
  code : Code
  codeBound : readCode (Artifact.rows mir).toArray = some code
  codeExact : code = expected

def decode (mir cli : String) : Option (Image mir cli) := do
  let outcome ← OutcomeReport.decode mir cli
  let validator ← OriginalValidation.decode mir
  match body : readCode (Artifact.rows mir).toArray with
  | none => none
  | some code =>
    if h : code = expected then some ⟨outcome,validator,code,body,h⟩ else none

def Code.forRequest (code : Code) : Request → Writes
  | .empty _ => code.unary
  | .pair .. => code.binary

def Writes.rewriteWitness (writes : Writes) (witness : MatchReport.Evidence)
    (text : String) : Option MatchReport.Evidence :=
  match writes.relation with
  | 0 => some {witness with value := text}
  | 1 => some {witness with relation := text}
  | _ => none

def Writes.apply (writes : Writes) (report : AuxRoute.ReportFields)
    (tag : String) (elapsed : Nat) : Option AuxRoute.ReportFields := do
  guard (decide (writes.timing < 7))
  let witness ← report.witness
  let rewritten ← writes.rewriteWitness witness tag
  let times ← MatchRelA4ReportLeaves.runTiming MatchRelA4ReportLeaves.pinnedTiming
    (report.baseTimings.set writes.timing elapsed)
  return {report with witness := some rewritten, baseTimings := times}

inductive Returned where
  | report (reply : BackendReport) (fields : AuxRoute.ReportFields)
  | internal (value diagnostic : String)

/-- Use the classifier's independent data and the reached continuation
instead of deriving the post-validation fields from the verdict. -/
def resumeReport (writes : Writes) (report : AuxRoute.ReportFields) (trace : WitnessReplay.Trace)
    (elapsed : Nat) : Option Returned := do
  match trace.result with
  | .ok reply =>
    if trace.refreshed then
      let tag ← reply.relation
      let fields ← writes.apply report (Rendering.tagName tag) elapsed
      return .report reply fields
    else return .report reply report
  | .error text =>
    let msg ← trace.diagnostic
    return .internal text msg

variable {mir cli : String}

def run (p : Image mir cli) (viaCLI : Bool) (x : Request) (cfg : Settings)
    (built : Prepared) (raw : BackendReport) (times : Phases) : Option Returned := do
  let fields ← OutcomeReport.report p.outcome viaCLI x cfg built raw times
  let value := fields.witness.map (·.value)
  let checked ← OriginalValidation.execute p.validator built {raw with witness := value}
  let calls := p.outcome.dispatch.receiver.calls
  let _ ← CallRoute.validatorSlots calls x
  let result ← CallRoute.unwind calls x checked.result
  let _ ← if viaCLI then CallRoute.resume calls result else some result
  resumeReport (p.code.forRequest x) fields checked times.validate

theorem run_exact (p : Image mir cli) (viaCLI : Bool) (x : Request) (cfg : Settings)
    (built : Prepared) (raw : BackendReport) (times : Phases)
    (fits : AuxRoute.baseTotal times < 2^128) :
    run p viaCLI x cfg built raw times = (do
      let fields := OutcomeReport.model x cfg built raw times
      let checked ← OriginalValidation.execute p.validator built {raw with witness := fields.witness.map (·.value)}
      resumeReport expected.unary fields checked times.validate) := by
  have decoded := ReceiverRoute.calls_bound p.outcome.dispatch.receiverBound
  have same : p.code.forRequest x = expected.unary := by rw [p.codeExact]; cases x <;> rfl
  simp only [run,OutcomeReport.report_exact,ite_eq_left fits,Bind.bind,Option.bind_some,
    CallRoute.validatorSlots_exact decoded,CallRoute.unwind_exact decoded,same]
  cases OriginalValidation.execute p.validator built
    {raw with witness := (OutcomeReport.model x cfg built raw times).witness.map (·.value)} with
  | none => rfl
  | some trace => cases viaCLI <;> simp only [Option.bind_some, Bool.false_eq_true,
      ↓reduceIte,CallRoute.resume_exact decoded]

theorem bypass_exact (writes : Writes) (report : AuxRoute.ReportFields) (reply : BackendReport)
    (pc elapsed : Nat) :
    resumeReport writes report (WitnessReplay.bypass reply pc) elapsed = some (.report reply report) := rfl

theorem internal_exact (writes : Writes) (report : AuxRoute.ReportFields) (value detail : String)
    (path : List Nat) (calls : List (WitnessReplay.Origin × Bool)) (elapsed : Nat) :
    resumeReport writes report (WitnessReplay.internal value detail path calls) elapsed =
      some (.internal value detail) := rfl

theorem write_exact (report : AuxRoute.ReportFields) (times : Phases) (w : MatchReport.Evidence)
    (present : report.witness = some w)
    (prepared : report.baseTimings = MatchRelA4ReportLeaves.timingFields {times with validate := 0} 0
      (AuxRoute.baseTotal times)) (fits : MatchJSON.Fits128 times 0) (tag : String) :
    expected.unary.apply report tag times.validate =
      some {report with
        witness := some {w with relation := tag}
        baseTimings := MatchRelA4ReportLeaves.timingFields times 0 (MatchJSON.sum times 0)} := by
  unfold Writes.apply
  simp only [present,prepared,expected,Writes.rewriteWitness,Bind.bind,Option.bind_some]
  have replaced :
      (MatchRelA4ReportLeaves.timingFields {times with validate := 0} 0
        (AuxRoute.baseTotal times)).set 4 times.validate =
      MatchRelA4ReportLeaves.timingFields times 0 (AuxRoute.baseTotal times) := rfl
  change
    ((MatchRelA4ReportLeaves.runTiming MatchRelA4ReportLeaves.pinnedTiming
       ((MatchRelA4ReportLeaves.timingFields {times with validate := 0} 0
         (AuxRoute.baseTotal times)).set 4 times.validate)).bind _) = _
  change MatchJSON.sum times 0 < 2^128 at fits
  rw [replaced,MatchRelA4ReportLeaves.refresh_total_fields_exact,ite_eq_left fits]
  rfl


/-- A replayed witness keeps its value and codepoint count. The selected
tag and refreshed total come from the original-graph recognizer and the
elapsed observation respectively. -/
theorem replayed_return (p : Image mir cli) (x : Request)
    (fields : AuxRoute.ReportFields) (times : Phases) (w : MatchReport.Evidence)
    (present : fields.witness = some w)
    (prepared : fields.baseTimings = MatchRelA4ReportLeaves.timingFields {times with validate := 0} 0
      (AuxRoute.baseTotal times)) (fits : MatchJSON.Fits128 times 0)
    (built : Prepared) (out : BackendReport)
    (word : out.witness = some w.value)
    {trace : WitnessReplay.Trace} {reply : BackendReport}
    (ran : OriginalValidation.execute p.validator built out = some trace)
    (ok : trace.result = .ok reply) :
    ∃ tag, reply.relation = some tag ∧
      resumeReport (p.code.forRequest x) fields trace times.validate =
        some (.report reply {fields with
          witness := some {w with relation := Rendering.tagName tag}
          baseTimings := MatchRelA4ReportLeaves.timingFields times 0 (MatchJSON.sum times 0)}) := by
  rw [OriginalValidation.execute_exact] at ran
  have effects := WitnessReplay.replay_effects p.validator.sites word ran
  dsimp only at effects
  have tagged := effects.2.2.2.1
  have refresh := effects.2.1
  have rejected := effects.2.2.2.2
  rw [ok] at tagged
  change reply.relation = _ at tagged
  cases h : reply.relation with
  | none =>
    have noTag : (RustNfaBackend.replayTag built.query built.profile
        (RustSearchWitness.decode w.value)).isSome = false := by simp [← tagged,h]
    have impossible := ok.symm.trans (rejected.mpr noTag)
    cases impossible
  | some tag =>
    have update : trace.refreshed = true := by simp [refresh,← tagged,h]
    have code : p.code.forRequest x = expected.unary := by rw [p.codeExact]; cases x <;> rfl
    refine ⟨tag,rfl,?_⟩
    simp only [resumeReport,ok,update,↓reduceIte,h,Bind.bind,Option.bind_some,code,
      write_exact _ _ _ present prepared fits]
    rfl

/-- When the semantic replay rejects, no Write or refresh result is
produced. The diagnostic from the actual validator survives the caller. -/
theorem rejected_return (p : Image mir cli) (x : Request)
    (fields : AuxRoute.ReportFields) (times : Phases) (built : Prepared) (out : BackendReport)
    {trace : WitnessReplay.Trace} {word : String}
    (present : out.witness = some word)
    (ran : OriginalValidation.execute p.validator built out = some trace)
    (bad : trace.result = .error word) :
    ∃ message, trace.diagnostic = some message ∧
      resumeReport (p.code.forRequest x) fields trace times.validate = some (.internal word message) := by
  rw [OriginalValidation.execute_exact] at ran
  have effects := WitnessReplay.replay_effects p.validator.sites present ran
  have absent := effects.2.2.2.2.mp bad
  have diagnostic := effects.2.2.1
  rw [absent] at diagnostic
  obtain ⟨message,got⟩ := Option.isSome_iff_exists.mp diagnostic
  exact ⟨message,got,by simp only [resumeReport,bad,got,Bind.bind,Option.bind_some]; rfl⟩

/-- Final fields at the Rust caller return, before CLI rendering. -/
def measuredFields (x : Request) (cfg : Settings) (built : Prepared)
    (reply : BackendReport) (phases : Phases) : AuxRoute.ReportFields :=
  {OutcomeReport.model x cfg built reply phases with
    witness := reply.witness.map fun value =>
      MatchRelA4ReportLeaves.witnessNew value (AuxRoute.relationText reply)
    baseTimings := MatchRelA4ReportLeaves.timingFields phases 0 (MatchJSON.sum phases 0)}

def measured (image : Image mir cli) (viaCLI : Bool) (x : Request) (cfg : Settings)
    (built : Prepared) (actual : Clock.Result built.query) : Option Returned :=
  run image viaCLI x cfg built (RustNfaBackend.project built.profile actual.worker) actual.trace.phases

/-- The ordinary return replays the report's own witness. Both the raw
worker's report and the report that reaches the validator retain its word. -/
theorem measured_witness (x : Request) (cfg : Settings) (built : Prepared)
    (worker : RustSearchDriver.Report built.query) (times : Phases) :
    (OutcomeReport.model x cfg built (RustNfaBackend.project built.profile worker) times).witness.map
      (·.value) = (RustNfaBackend.project built.profile worker).witness := by
  have exactWord := congrArg (Option.map Prod.fst) (OutcomeReport.worker_witness x built worker)
  simp only [Option.map_map] at exactWord
  change (OutcomeReport.model x cfg built (RustNfaBackend.project built.profile worker) times).witness.map
    (·.value) = _ at exactWord
  rw [exactWord]
  cases h : worker.reason <;> simp [RustNfaBackend.project,h]

theorem validate_return_stable {built : Prepared} {raw reply : BackendReport}
    (ok : Validation.validate built.profile raw = .ok reply) :
    Validation.validate built.profile reply = .ok reply := by
  unfold Validation.validate at ok
  cases h : raw.witness with
  | none =>
    rw [h] at ok
    cases ok
    simp [Validation.validate,h]
  | some word =>
    rw [h] at ok
    cases tag : RustNfaBackend.replayTag built.query built.profile (RustSearchWitness.decode word) with
    | none => simp [tag] at ok
    | some dir =>
      simp only [tag,Except.ok.injEq] at ok
      subst reply
      simp [Validation.validate,tag]

/-- Recover the clock run actually used by the evidence replay. The
witness span is read from that run, together with its worker stop. -/
theorem observed_clock_run {built : Prepared} {image : RegexRel.SourceRelation.Checked.Image}
    {cap deadline : Nat} {events : List Clock.Event} {seen : Observed.Run built}
    (obs : Observed.inspect image built cap deadline events = some seen) :
    Clock.run events (RegexRel.SourceRelation.Checked.execute image built.profile cap deadline) = some seen.timed := by
  unfold Observed.inspect at obs
  obtain ⟨timed,clockRan,rest⟩ := Option.bind_eq_some_iff.mp obs
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp rest
  split at tail
  · obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp tail
    cases out
    exact clockRan
  · contradiction

/-- The captured return for one measured run uses its elapsed validation
span, or leaves the base times intact when the run has no witness span.
The independent validator uses the worker's exact constructed word. -/
theorem measured_exact (image : Image mir cli) (viaCLI : Bool) (x : Request) (cfg : Settings)
    (built : Prepared) (timed : Clock.Result built.query)
    (valid : timed.trace.valid = true)
    (branch : Clock.Stop.hasWitness timed.worker.reason = timed.trace.terminal.witness.isSome)
    (checked : Validation.validate built.profile (beforeValidation timed.worker) =
      .ok (RustNfaBackend.project built.profile timed.worker)) :
    let reply := RustNfaBackend.project built.profile timed.worker
    measured image viaCLI x cfg built timed =
      some (.report reply (measuredFields x cfg built reply timed.trace.phases)) := by
  let reply := RustNfaBackend.project built.profile timed.worker
  let times := timed.trace.phases
  let initial := OutcomeReport.model x cfg built reply times
  have full := (Clock.valid_clock timed.trace valid).2
  have small : MatchJSON.Fits128 times 0 := by
    change MatchJSON.sum times 0 < 2^128
    exact Nat.lt_of_le_of_lt (by simp [times,MatchJSON.sum]) full
  have word : initial.witness.map (·.value) = reply.witness :=
    measured_witness x cfg built timed.worker times
  have noChange : {reply with witness := initial.witness.map (fun w : MatchReport.Evidence => w.value)} = reply := by
    rw [word]
  have same : image.code.forRequest x = expected.unary := by rw [image.codeExact]; cases x <;> rfl
  change measured image viaCLI x cfg built timed = some (.report reply (measuredFields x cfg built reply times))
  rw [measured,run_exact image viaCLI x cfg built reply times (AuxRoute.base_fits full)]
  change (do
    let trace ← OriginalValidation.execute image.validator built
      {reply with witness := initial.witness.map (fun w : MatchReport.Evidence => w.value)}
    resumeReport expected.unary initial trace times.validate) = _
  rw [noChange]
  cases h : initial.witness with
  | none =>
    have missing : reply.witness = none := by simpa [h] using word.symm
    have branchFalse : Clock.Stop.hasWitness timed.worker.reason = false := by
      cases reason : timed.worker.reason <;>
        simp [reply,RustNfaBackend.project,reason,Clock.Stop.hasWitness] at missing ⊢
    have branchNone : timed.trace.terminal.witness = none := by
      cases spans : timed.trace.terminal.witness with
      | none => rfl
      | some span => simp [branchFalse,spans] at branch
    have phaseZero := (Clock.no_witness_phases timed.trace branchNone).2
    rw [OriginalValidation.execute_exact,WitnessReplay.absent _ _ _ missing]
    change some (Returned.report reply initial) = _
    have samePhase : {times with validate := 0} = times := by
      exact congrArg (fun value : Nat =>
        (⟨times.parse,times.build,times.backend,times.extract,value⟩ : Phases)) phaseZero.symm
    unfold measuredFields
    change some (Returned.report reply initial) =
      some (Returned.report reply {initial with witness := reply.witness.map _ , baseTimings := _})
    rw [missing,Option.map_none]
    have timesEq : initial.baseTimings =
        MatchRelA4ReportLeaves.timingFields times 0 (MatchJSON.sum times 0) := by
      change MatchRelA4ReportLeaves.timingFields {times with validate := 0} 0 (AuxRoute.baseTotal times) = _
      rw [samePhase]
      have z : times.validate = 0 := phaseZero
      simp [MatchJSON.sum,AuxRoute.baseTotal,z]
    rw [← h,← timesEq]
  | some w =>
    have present : reply.witness = some w.value := by simpa [h] using word.symm
    have validAgain : OriginalValidation.validate image.validator built reply = some (.ok reply) := by
      rw [OriginalValidation.validate_exact,WitnessReplay.validate_prepared_exact,validate_return_stable checked]
    obtain ⟨trace,ran,ok⟩ := Option.map_eq_some_iff.mp validAgain
    obtain ⟨tag,tagged,write⟩ := replayed_return image x initial times w h rfl small built reply present ran ok
    rw [ran]
    change resumeReport expected.unary initial trace times.validate = _
    rw [← same,write]
    have count : w.codepoints = w.value.length := by
      unfold initial OutcomeReport.model at h
      change OutcomeReport.expectedWitness x reply = some w at h
      unfold OutcomeReport.expectedWitness at h
      split at h
      · cases h; rfl
      · contradiction
    simp only [measuredFields,← show initial = OutcomeReport.model x cfg built reply times from rfl,
      present, Option.map_some,AuxRoute.relationText,tagged,Option.getD_some]
    cases w
    simp_all [MatchRelA4ReportLeaves.witnessNew]

open RelationEvidence
open HeaderRoute (Launch)
open MeteredRoute (Price)
open BudgetedHeaders (Limit)
open MatchRelG3CliEndpoint (Format)

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  {I S σ : Type} [BEq σ] [LawfulBEq σ]

/-- Accepted paired evidence determines one successful, fully
post-validation report at both original caller sites. The witness or
bypass uses the same worker and measured phase branch as the receipt. -/
theorem accepted (program : VerifiedRoute.Program pg)
    (image : Image pin.mir pg.guarded.image.cli) (digest : KeyRoute.Feed → σ)
    {target : String} {early : Bool} {limit : Limit} {limits : Schema.Limits}
    {svc : Startup.Services} {argv : List String} {fs : MatchRelG3ConfigFile.Services I S}
    {fmt : Format I S} {raw : List ClockSites.Reading} {file : ByteArray}
    {claim : Delivery.Seen} {ans : PairedReceipt.Pair}
    (ok : VerifiedRoute.check program target early limit limits svc argv fs fmt raw file claim = some ans) :
    ∃ (l : Launch) (p : Price) (r : Observed.Run p.graphs),
      ReportLanguages.Returned program limits ans l p r ∧
      let pk := ReceiptDetail.packet pin (PinTransport.extend limits) l p r
      let x := l.route.val.fields.request
      let cfg := l.route.val.cfg.settings
      ∀ viaCLI, measured image viaCLI x cfg p.graphs r.timed =
        some (.report pk.result.reply (measuredFields x cfg p.graphs pk.result.reply pk.clock.phases)) := by
  obtain ⟨l,p,r,agreement,returned⟩ := ReportLanguages.accepted program digest ok
  have price := ((IntegratedRoute.preflight_iff program.base.route).mp agreement.1).2.2
  obtain ⟨_,reviewed,_⟩ := PinTransport.forward price agreement.2.2.1
  obtain ⟨_,_,recovered⟩ := Option.bind_eq_some_iff.mp reviewed
  have observed := (RouteEnvelope.recover_sound pg.guarded.image recovered).1
  obtain ⟨_,ran,_,branch,valid⟩ := Clock.run_exact (observed_clock_run observed)
  let cfg := (RouteEnvelope.env pin l.route).cfg
  have positive : 0 < cfg.cap.toNat := (RouteEnvelope.env pin l.route).accepted.2.2
  have checked := validation_projects p.graphs.profile r.timed.worker (fun word found =>
    (Worker.found_minimum (worker_refines pg.guarded.image.pipeline.base.worker p.graphs.query)
      p.graphs.profile cfg.cap.toNat cfg.deadline.toNat r.timed.trace.clock positive r.timed.worker ran word found).1)
  exact ⟨l,p,r,returned,fun viaCLI => measured_exact image viaCLI _ _ _ r.timed valid branch checked⟩

end RegexRel.SourceRelation.Checked.ReportReturn
