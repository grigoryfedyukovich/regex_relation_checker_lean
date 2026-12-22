module

public import RegexRel.SourceRelation.Checked.CommandBudget
public import RegexRel.SourceRelation.Checked.CommandDispatch

/-! Reading all the way back to predecessor storage. The clock readings,
search rows and witness belong to one replay even if a device delivered only
a prefix. Any alternative byte budget is tested against that same store. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.CommandWitness

open SourceMatch SourceMatch.Trust SourceMatch.Resource RelationEvidence
open DiagnosticRoute (BinaryReads)
open MatchRelG3CliEndpoint (Format)
open BudgetedHeaders (Limit)
open PairedReceipt (Pair)
open RustSearchWitness (encode)
open RegexAbsenceCertificate (Prepared)

set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

def Exact (path : ReconstructionRoute.Program) {b : Prepared} (r : Observed.Run b) : Prop :=
  ∀ word, r.timed.worker.reason = .found word → ∀ limit,
    WitnessBytes.extract path r.timed.worker.after.store limit =
      if (encode word).utf8ByteSize ≤ limit then some (some (encode word).toUTF8) else none

theorem from_rows {mir : String} {image : Image} {b : Prepared} {cap deadline : Nat}
    {events : List Clock.Event} {r : Observed.Run b} {path : ReconstructionRoute.Program}
    (worker : decode mir = some image) (decoded : ReconstructionRoute.decode mir = some path)
    (observed : Observed.inspect image b cap deadline events = some r) : Exact path r := by
  obtain ⟨_,_,_,_,executed,checked⟩ := Observed.inspect_exact worker observed
  have positive : 0 < cap := (RelationEvidence.check_sound checked).1
  obtain ⟨out,_,ran,_,_,_,_,trace⟩ :=
    Worker.terminates (worker_refines worker b.query) b.profile cap deadline
      (cap * RustSearchResources.fanout b.query) r.timed.trace.clock positive (Nat.le_refl _)
  have same : out = r.timed.worker := Option.some.inj (ran.symm.trans executed)
  subst out
  exact fun _ found limit => WitnessBytes.found_bytes_iff decoded trace found limit

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  {svc : Startup.Services} {files : BinaryReads J} {args : List String}
  {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S} {io : Emit.Service}
  {raw : List ClockSites.Reading} {opt : Option ByteArray}
  {target : String} {a : Limit} {lim : Schema.Limits} {ans : Pair}
  {thread : Nat} {native : InterruptedProcess.Native}

theorem process (program : CharsetRelation.Program pg)
    (ok : CommandTranscript.verify program target a lim svc files args fs fmt io raw opt thread native =
      some (.report ans)) :
    ClockSites.Backed [] raw ∧
    ∃ file l p s, opt = some file ∧ PinTransport.replay pg lim l p raw file = some s ∧
      ReportLanguages.Returned program.base lim ans l p s ∧
      raw = ClockSites.readings s.timed.trace ∧ s.timed.trace.valid = true ∧
      MatchJSON.Fits128 s.timed.trace.phases s.timed.trace.rendering ∧
      s.timed.worker.after.observations = s.timed.trace.polls.length ∧
      Exact program.base.base.path s := by
  obtain ⟨obs,accepted,_⟩ := (CommandTranscript.verify_iff program).mp ok
  obtain ⟨_,_,file,l,p,s,present,_,src,_,_,_,_,languages,proof⟩ :=
    CommandReceipt.report_sound program (fun _ => (0 : Nat)) accepted
  have price := ((IntegratedRoute.preflight_iff program.base.base.route).mp
    ((VerifiedRoute.preflight_iff program.base).mp proof.agreement.start)).2.2
  obtain ⟨_,reviewed,ran⟩ := PinTransport.forward price src
  obtain ⟨eq,valid,fit⟩ := CommandTrace.clock_exact ran
  obtain ⟨_,_,recovered⟩ := Option.bind_eq_some_iff.mp reviewed
  have observed := (RouteEnvelope.recover_sound pg.guarded.image recovered).1
  have worker := pg.guarded.image.pipeline.base.worker
  exact ⟨by rw [eq]; apply ClockSites.backed, file,l,p,s,present,src,languages,eq,valid,fit,
    (Observed.inspect_exact worker observed).2.2.1,
    from_rows worker program.base.base.reconstruction observed⟩

open CommandDispatch (validate service)
open CommandBudget (quote resize fits)

/-- One accepted native command fixes the worker, the witness bytes, the
clock, both language findings and the two resource thresholds. Changing
only the budgets cannot turn it into a different result or an early exit. -/
theorem checked_report (program : CharsetRelation.Program pg)
    (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir)
    {clap : StartupVectors.Clap} {probe : String → Bool} {config : ConfigReceipt.Files I S}
    {display : MatchRelG3ConfigFile.ParseFailure S → String} {obs : Delivery.Seen}
    (ok : validate program help target a lim clap probe files args config display io raw opt
      thread native = some (.main obs (.report ans))) :
    ClockSites.Backed [] raw ∧
    ∃ file l p s req, opt = some file ∧ PinTransport.replay pg lim l p raw file = some s ∧
      ReportLanguages.Returned program.base lim ans l p s ∧
      raw = ClockSites.readings s.timed.trace ∧ s.timed.trace.valid = true ∧
      MatchJSON.Fits128 s.timed.trace.phases s.timed.trace.rendering ∧
      s.timed.worker.after.observations = s.timed.trace.polls.length ∧
      Exact program.base.base.path s ∧
      quote program target a (service probe clap) files args config.service
        (config.format display) io = some req ∧ fits req req.heap req.stack = true ∧
      ∀ heap stack, validate program help target (resize a heap stack) lim clap probe files args
        config display io raw opt thread native =
        if fits req heap stack then some (.main obs (.report ans)) else none := by
  obtain ⟨ran,nativeOK⟩ := (CommandDispatch.validate_iff program help).mp ok
  have accepted := (CommandDispatch.main_iff program help).mp ran
  have recover := (CommandTranscript.recover_iff program).mpr accepted
  obtain ⟨req,start,bounded,every⟩ := CommandBudget.report_budget program recover
  have observed := (CommandDispatch.main_native program help).mp ⟨obs,ok⟩
  obtain ⟨clock,file,l,p,s,wire,src,languages,eq,valid,fit,polls,bytes⟩ := process program observed
  refine ⟨clock,file,l,p,s,req,wire,src,languages,eq,valid,fit,polls,bytes,
    start,bounded,fun heap stack => ?_⟩
  have targetOK := ((CommandReceipt.report_iff program).mp accepted).1
  cases good : fits req heap stack with
  | false =>
    have no := every heap stack
    simp only [good,Bool.false_eq_true,↓reduceIte] at no
    rw [wire] at no
    simp [validate,CommandDispatch.run,no,guard,targetOK,wire]
  | true =>
    simp only [↓reduceIte]
    apply (CommandDispatch.validate_iff program help).mpr
    refine ⟨(CommandDispatch.main_iff program help).mpr
      ((CommandTranscript.recover_iff program).mp ?_),nativeOK⟩
    simp [every,good]

end RegexRel.SourceRelation.Checked.CommandWitness
