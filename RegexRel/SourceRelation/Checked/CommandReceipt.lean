module

public import RegexRel.SourceRelation.Checked.CommandStart
public import RegexRel.SourceRelation.Checked.InterruptedProcess

/-! One input path from the actual command to report evidence or a refusal
before analysis. An interrupted report retains its evidence. An interrupted
header cannot use evidence or a clock reading from a different execution. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.CommandReceipt

open SourceMatch SourceMatch.Trust SourceMatch.Resource RelationEvidence
open CommandStart
open DiagnosticRoute (BinaryReads)
open MatchRelG3CliEndpoint (Format)
open BudgetedHeaders (Limit)
open PairedReceipt (Pair)
open HeaderRoute (Launch)
open MeteredRoute (Price)
open PinTransport (extend)
open WritePair (previousIO guardedIO oldWrites)

set_option maxHeartbeats 1300000
set_option maxRecDepth 16384

inductive Answer where
  | stopped (why : Cause)
  | report (pair : Pair)

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
variable {svc : Startup.Services} {files : BinaryReads J} {args : List String}
  {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S} {io : Emit.Service}
  {raw : List ClockSites.Reading} {opt : Option ByteArray} {claim : Delivery.Seen}
  {target : String} {a : Limit} {lim : Schema.Limits} {why : Cause} {ans : Pair}
  {l : Launch} {p : Price} {s : Observed.Run p.graphs} {early : Bool}
  {ordinary : List String} {file : ByteArray}

def check (program : CharsetRelation.Program pg) (target : String) (a : Limit)
    (lim : Schema.Limits) (svc : Startup.Services) (files : BinaryReads J)
    (args : List String) (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S)
    (io : Emit.Service) (raw : List ClockSites.Reading) (opt : Option ByteArray)
    (claim : Delivery.Seen) : Option Answer := do
  guard (NativeTarget.admitted target)
  let reached ← CommandStart.run program.base.base.route svc files args fs fmt io
  match reached with
  | .stop why got =>
    guard (raw = [] ∧ opt = none ∧ got = claim)
    return .stopped why
  | .proceed ordinary print =>
    let wire ← opt
    let answer ← InterruptedProcess.withDevice program target io print a lim
      InlineFlags.reference ordinary fs fmt raw wire claim
    return .report answer

theorem stop_iff (program : CharsetRelation.Program pg) :
    check program target a lim svc files args fs fmt io raw opt claim = some (.stopped why) ↔
    NativeTarget.admitted target = true ∧ raw = [] ∧ opt = none ∧
      CommandStart.run program.base.base.route svc files args fs fmt io = some (.stop why claim) := by
  unfold check
  by_cases t : NativeTarget.admitted target = true
  · cases h : CommandStart.run program.base.base.route svc files args fs fmt io with
    | none => simp [guard,t]
    | some step =>
      cases step with
      | stop kind got =>
        by_cases good : raw = [] ∧ opt = none ∧ got = claim
        · obtain ⟨rfl,rfl,rfl⟩ := good
          simp [guard,t]
        · simp [guard,t,good]
          grind
      | proceed => simp [guard,t,Option.bind_eq_some_iff]
  · simp [guard,t]

theorem report_iff (program : CharsetRelation.Program pg) :
    check program target a lim svc files args fs fmt io raw opt claim = some (.report ans) ↔
    NativeTarget.admitted target = true ∧
      ∃ ordinary early file,
        CommandStart.run program.base.base.route svc files args fs fmt io = some (.proceed ordinary early) ∧
        opt = some file ∧ InterruptedProcess.withDevice program target io early a lim
          InlineFlags.reference ordinary fs fmt raw file claim = some ans := by
  unfold check
  by_cases t : NativeTarget.admitted target = true
  · cases h : CommandStart.run program.base.base.route svc files args fs fmt io with
    | none => simp [guard,t]
    | some step =>
      cases step with
      | stop kind got =>
        by_cases good : raw = [] ∧ opt = none ∧ got = claim <;>
          simp [guard,t,good]
      | proceed ordinary early =>
        cases opt <;> cases early <;> simp [guard,t,Option.bind_eq_some_iff]
  · simp [guard,t]

theorem no_report (program : CharsetRelation.Program pg)
    (ok : check program target a lim svc files args fs fmt io raw opt claim = some (.stopped why)) :
    raw = [] ∧ opt = none ∧
      (∀ left right, original program.base.base.route svc files args fs fmt io left = claim ∧
        guarded program.base.base.route svc files args fs fmt io right = claim) ∧
      (∀ b limits events evidence observation result,
        check program target b limits svc files args fs fmt io events evidence observation ≠
          some (.report result)) := by
  obtain ⟨_,empty,absent,stop⟩ := (stop_iff program).mp ok
  refine ⟨empty,absent,CommandStart.stopped _ stop,?_⟩
  intro b limits events evidence observation result accepted
  obtain ⟨_,_,_,_,proceed,_,_⟩ := (report_iff program).mp accepted
  rw [stop] at proceed
  cases proceed

theorem no_stop (program : CharsetRelation.Program pg)
    (ok : check program target a lim svc files args fs fmt io raw opt claim = some (.report ans)) :
    ∀ b limits events evidence observation cause,
      check program target b limits svc files args fs fmt io events evidence observation ≠
        some (.stopped cause) := by
  intro b limits events evidence observation cause accepted
  exact (no_report program accepted).2.2.2 _ _ _ _ _ _ ok

/-- The original report script continues under the actual service, including
short headers and devices that read the complete attempted report. -/
theorem original_trace (d : Delivery.Program cli) (pin : Canonical.Capture) (io : Emit.Service)
    (early : Bool) (l : Launch) (lim : Schema.Limits) (p : Price) (s : Observed.Run p.graphs)
    (clear : early = true → (io .header l.header).fault = none) :
    let packet := previousIO io pin lim l p s
    Delivery.seen (Emit.play io (Delivery.withHeader d early l.header
      (fun _ => ExpandedReceipt.originalBody pin l packet))) =
      IntegratedRoute.result early l io packet := by
  dsimp only
  cases early
  · rfl
  · rw [Delivery.header_return _ _ _ _ (clear rfl)]
    rfl

theorem guarded_trace (pg : CheckedReceipts.Program pin) (io : Emit.Service)
    (early : Bool) (l : Launch) (lim : Schema.Limits) (p : Price) (s : Observed.Run p.graphs)
    (clear : early = true → (io .header l.header).fault = none) :
    Delivery.seen (Emit.play io (Delivery.withHeader pg.guarded.image.delivery early l.header
      (fun _ => PublicationRoute.body pg l (ReceiptDetail.packet pin (extend lim) l p s)))) =
      IntegratedRoute.result early l io (guardedIO io pin lim l p s) := by
  cases early
  · simp only [IntegratedRoute.result,Delivery.withHeader,Bool.false_eq_true,
      ↓reduceIte,PublicationRoute.body,GuardSites.script_exact pg.guarded.decoded]
    rfl
  · exact (congrArg Delivery.seen (HeaderRoute.continued_trace pg.guarded l
      (RouteEnvelope.erase (ReceiptDetail.packet pin (extend lim) l p s)) io (clear rfl))).symm

/-- Both decoded launch scripts receive the actual raw arguments and probe
the same benchmark file. Their continuations receive the report of the
certified graph, under the same device but possibly unequal write results. -/
def Both (pr : IntegratedRoute.Program pg) (svc : Startup.Services) (files : BinaryReads J)
    (args : List String) (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S)
    (io : Emit.Service) (lim : Schema.Limits) (claim : Delivery.Seen) (ans : Pair)
    (l : Launch) (p : Price) (s : Observed.Run p.graphs) : Prop :=
  original pr svc files args fs fmt io (fun _ _ =>
      ExpandedReceipt.originalBody pin l (previousIO io pin lim l p s)) = claim ∧
  guarded pr svc files args fs fmt io (fun _ _ =>
      PublicationRoute.body pg l (ReceiptDetail.packet pin (extend lim) l p s)) = ans.guardedSeen

theorem launch_both (pr : IntegratedRoute.Program pg)
    (screen : CommandStart.run pr svc files args fs fmt io = some (.proceed ordinary early))
    (start : IntegratedRoute.start pr early InlineFlags.reference ordinary fs fmt = some l)
    (first : IntegratedRoute.result early l io (previousIO io pin lim l p s) = claim)
    (second : IntegratedRoute.result early l io (guardedIO io pin lim l p s) = ans.guardedSeen) :
    Both pr svc files args fs fmt io lim claim ans l p s := by
  obtain ⟨clear,play⟩ := continuation pr screen start
  constructor
  · rw [play,original_trace _ pin io early l lim p s clear]
    exact first
  · rw [same_script pr,play,guarded_trace pg io early l lim p s clear]
    exact second

variable {σ : Type} [BEq σ] [LawfulBEq σ]

theorem report_sound (program : CharsetRelation.Program pg) (digest : KeyRoute.Feed → σ)
    (ok : check program target a lim svc files args fs fmt io raw opt claim = some (.report ans)) :
    ∃ ordinary early file l p s, opt = some file ∧
      CommandStart.run program.base.base.route svc files args fs fmt io = some (.proceed ordinary early) ∧
      PinTransport.replay pg lim l p raw file = some s ∧
      InterruptedRoute.Executions pg io early lim InlineFlags.reference ordinary fs fmt raw l p s ∧
      Both program.base.base.route svc files args fs fmt io lim claim ans l p s ∧
      ans.guardedFile = (guardedIO io pin lim l p s).file ∧
      ans.guardedFile.size = file.size + 78 ∧
      ReportLanguages.Returned program.base lim ans l p s ∧
      let packet := PinTransport.oldPacket pin lim l p s
      let w := oldWrites io pin l (RouteEnvelope.erase packet)
      InterruptedProcess.Bound program digest target w early a lim InlineFlags.reference ordinary fs fmt
        raw file claim (InterruptedRoute.project w pin early lim l p s) l p s := by
  obtain ⟨_,ordinary,early,file,screen,wire,accepted⟩ := (report_iff program).mp ok
  obtain ⟨l,p,s,localRun,both,first,second,bytes,size,proved,languages⟩ :=
    InterruptedProcess.device_sound program digest accepted
  have started := ((IntegratedRoute.preflight_iff program.base.base.route).mp
    ((VerifiedRoute.preflight_iff program.base).mp proved.agreement.start)).2.1
  exact ⟨ordinary,early,file,l,p,s,wire,screen,localRun,both,launch_both _ screen started first second,
    bytes,size,languages,proved⟩

theorem divergence (program : CharsetRelation.Program pg)
    (ok : check program target a lim svc files args fs fmt io raw opt claim = some (.report ans))
    (changed : claim ≠ ans.guardedSeen) :
    ∃ l p s file, opt = some file ∧ PinTransport.replay pg lim l p raw file = some s ∧
      PairedOutput.Collision pin l (RouteEnvelope.erase (PinTransport.oldPacket pin lim l p s)) := by
  obtain ⟨_,_,_,file,_,wire,accepted⟩ := (report_iff program).mp ok
  obtain ⟨l,p,s,run,collision⟩ := InterruptedProcess.device_change program accepted changed
  exact ⟨l,p,s,file,wire,run,collision⟩

end RegexRel.SourceRelation.Checked.CommandReceipt
