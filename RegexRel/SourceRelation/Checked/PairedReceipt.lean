module

public import RegexRel.SourceRelation.Checked.PinTransport
public import RegexRel.SourceRelation.Checked.PairedOutput

/-! Check an original RR1 receipt and complete successful-write observation. Return the
guarded receipt, its complete observation and the local decision or resource stop.
The reader has no search or digest argument. A collision is observable even when a
valid original receipt agrees with the bytes emitted by the defective renderer. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.PairedReceipt

open SourceMatch RelationEvidence
open MeteredRoute (Price)
open HeaderRoute (Launch)
open RouteEnvelope (env)
open BudgetedHeaders (Limit)
open PinTransport (oldFile newFile oldPacket extend)
open MatchRelG3CliEndpoint (Format)

set_option maxHeartbeats 480000
set_option maxRecDepth 16000

structure Pair where
  guardedFile : ByteArray
  guardedSeen : Delivery.Seen
  detail : ReceiptDetail.Detail

def project (pin : Canonical.Capture) (early : Bool) (lim : Schema.Limits)
    (l : Launch) (p : Price) (s : Observed.Run p.graphs) : Pair :=
  ⟨newFile pin lim l p s,IntegratedRoute.delivered pin early l Emit.good
    (ReceiptDetail.packet pin (extend lim) l p s), ReceiptDetail.summary l p s⟩

variable {pin : Canonical.Capture}

def inspect (pg : CheckedReceipts.Program pin) (early : Bool) (a : Limit)
    (lim : Schema.Limits) (l : Launch) (p : Price) (raw : List ClockSites.Reading)
    (file : ByteArray) (claim : Delivery.Seen) : Option Pair := do
  guard (MeteredRoute.permits (env pin l.route) early a l p)
  let s ← PinTransport.replay pg lim l p raw file
  if IntegratedRoute.result early l Emit.good (oldPacket pin lim l p s) = claim then
    some (project pin early lim l p s)
  else none

variable {pg : CheckedReceipts.Program pin} {early : Bool} {a : Limit} {lim : Schema.Limits}
    {l : Launch} {p : Price} {raw : List ClockSites.Reading} {file : ByteArray}
    {claim : Delivery.Seen} {ans : Pair} {s : Observed.Run p.graphs}

theorem inspect_iff :
    inspect pg early a lim l p raw file claim = some ans ↔
    MeteredRoute.permits (env pin l.route) early a l p = true ∧
    ∃ r, PinTransport.replay pg lim l p raw file = some r ∧
      IntegratedRoute.result early l Emit.good (oldPacket pin lim l p r) = claim ∧
      project pin early lim l p r = ans := by
  cases h : MeteredRoute.permits (env pin l.route) early a l p <;>
    simp [inspect,guard,h,Option.bind_eq_some_iff]

theorem candidate (plan : MeteredRoute.quote pg l a.fees = some p)
    (ok : inspect pg early a lim l p raw file claim = some ans) :
    ReceiptDetail.review pg early a (extend lim) l p Emit.good raw
      ans.guardedFile ans.guardedSeen = some ans.detail := by
  obtain ⟨allow,r,src,_,rfl⟩ := inspect_iff.mp ok
  obtain ⟨_,moved,ran⟩ := PinTransport.forward plan src
  have clock := (CommandTrace.clock_exact ran).2.1
  have issue := GuardedProcess.issue_exact pg.guarded l.route
    (ReceiptDetail.draft l p (newFile pin lim l p r) r) Emit.good clock
  unfold ReceiptDetail.review
  simp only [project,allow,guard,ite_true,pure,bind,Option.bind_some]
  have clear : (Emit.good .header l.header).fault.isSome = false := rfl
  rw [clear,Bool.and_false,ite_eq_right (by decide)]
  change (do
    let run ← ReceiptDetail.replay pg (extend lim) l p raw (newFile pin lim l p r)
    let output ← GuardedProcess.issue pg.guarded l.route
      (ReceiptDetail.draft l p (newFile pin lim l p r) run) Emit.good
    if IntegratedRoute.result early l Emit.good output =
        IntegratedRoute.delivered pin early l Emit.good (ReceiptDetail.packet pin (extend lim) l p r)
      then some (ReceiptDetail.summary l p run) else none) = _
  rw [moved]
  simp only [Bind.bind,Option.bind_some,issue]
  exact ite_eq_left rfl

theorem transport (plan : MeteredRoute.quote pg l a.fees = some p)
    (ok : inspect pg early a lim l p raw file claim = some ans) :
    PinTransport.upgrade pg lim l p raw file = some ans.guardedFile ∧
    PinTransport.restore pg lim l p raw ans.guardedFile = some file ∧
    ans.guardedFile.size = file.size + 78 ∧ file.size ≤ lim.bytes ∧
    ans.guardedFile.size ≤ (extend lim).bytes ∧
    ReceiptDetail.replay pg (extend lim) l p raw file = none := by
  obtain ⟨_,r,src,_,rfl⟩ := inspect_iff.mp ok
  have up : PinTransport.upgrade pg lim l p raw file = some (newFile pin lim l p r) :=
    Option.map_eq_some_iff.mpr ⟨r,src,rfl⟩
  obtain ⟨exactSize,before,after⟩ := PinTransport.exact_growth plan up
  exact ⟨up,(PinTransport.roundtrip plan).mp up,exactSize,before,after,
    PinTransport.reject_stale plan src⟩

theorem difference (pg : CheckedReceipts.Program pin) (early : Bool) (lim : Schema.Limits)
    (l : Launch) (p : Price) (s : Observed.Run p.graphs) :
    let pk := oldPacket pin lim l p s
    let actual := IntegratedRoute.result early l Emit.good pk
    let next := (project pin early lim l p s).guardedSeen
    actual.stop = next.stop ∧ actual.err = next.err ∧
    (actual ≠ next ↔ PairedOutput.Collision pin l (RouteEnvelope.erase pk)) := by
  dsimp only [project]
  rw [PairedOutput.old_packet,PairedOutput.guarded_packet]
  let d := RouteEnvelope.erase (oldPacket pin lim l p s)
  have same := PairedOutput.same_exit (pin := pin) early l d
  exact ⟨same.1,same.2,PairedOutput.changed_iff pg.guarded early l d⟩


variable {target : String} {svc : Startup.Services} {argv : List String}
    {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S}

def check (program : CheckedExecution.Program pg) (target : String) (early : Bool)
    (a : Limit) (lim : Schema.Limits) (svc : Startup.Services) (argv : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) (raw : List ClockSites.Reading)
    (file : ByteArray) (claim : Delivery.Seen) : Option Pair := do
  let (l,p) ← CheckedExecution.preflight program target early a.fees svc argv fs fmt
  inspect pg early a lim l p raw file claim

theorem check_iff (program : CheckedExecution.Program pg) :
    check program target early a lim svc argv fs fmt raw file claim = some ans ↔
    ∃ l p, IntegratedRoute.preflight program.route target early a.fees svc argv fs fmt = some (l,p) ∧
      inspect pg early a lim l p raw file claim = some ans := by
  simp only [check,Bind.bind,CheckedExecution.preflight_exact,Option.bind_eq_some_iff,Prod.exists]

theorem guarded_check (program : CheckedExecution.Program pg)
    (ok : check program target early a lim svc argv fs fmt raw file claim = some ans) :
    CheckedExecution.check program target early a (extend lim) svc argv fs fmt Emit.good raw
      ans.guardedFile ans.guardedSeen = some ans.detail := by
  obtain ⟨l,p,start,read⟩ := (check_iff program).mp ok
  have price := ((IntegratedRoute.preflight_iff program.route).mp start).2.2
  rw [CheckedExecution.check,CheckedExecution.preflight_exact,start]
  exact candidate price read

def Original (pg : CheckedReceipts.Program pin) (early : Bool) (lim : Schema.Limits)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : Format I S) (raw : List ClockSites.Reading) (l : Launch) (pk : CommandTrace.Packet) : Prop :=
  if early then
    HeaderRoute.original pg.guarded.image NativeStorage.policy lim svc argv fs fmt Emit.good raw =
      some (HeaderRoute.continued Emit.good l pk)
  else
    SourceDelivery.run pg.guarded.image NativeStorage.policy (PinTransport.prior lim) svc argv fs
      Emit.good raw = some pk

theorem original_run (program : CheckedExecution.Program pg) {pk : CommandTrace.Packet}
    (started : IntegratedRoute.start program.route early svc argv fs fmt = some l)
    (ran : CommandTrace.run (env pin l.route) pg.guarded.image NativeStorage.policy
      (PinTransport.earlier lim l) raw = some pk) :
    Original pg early lim svc argv fs fmt raw l pk := by
  cases early with
  | true =>
    have launch := (IntegratedRoute.header_start program.route).mp started
    unfold Original HeaderRoute.original
    rw [ite_eq_left rfl, launch]
    exact congrArg (Option.map (HeaderRoute.continued Emit.good l)) ran
  | false =>
    obtain ⟨r,launch,rfl⟩ := (IntegratedRoute.plain_start program.route).mp started
    exact Option.bind_eq_some_iff.mpr ⟨r,launch,ran⟩

theorem original_process (program : CheckedExecution.Program pg)
    (ok : check program target early a lim svc argv fs fmt raw file claim = some ans) :
    ∃ l pk, Original pg early lim svc argv fs fmt raw l pk ∧
      pk.file = file ∧ IntegratedRoute.result early l Emit.good pk = claim ∧
      claim.stop = ans.guardedSeen.stop ∧ claim.err = ans.guardedSeen.err ∧
      (claim ≠ ans.guardedSeen ↔ PairedOutput.Collision pin l (RouteEnvelope.erase pk)) := by
  obtain ⟨l,p,start,read⟩ := (check_iff program).mp ok
  obtain ⟨_,launch,price⟩ := (IntegratedRoute.preflight_iff program.route).mp start
  obtain ⟨_,r,src,rfl,rfl⟩ := inspect_iff.mp read
  obtain ⟨wire,_,ran⟩ := PinTransport.forward price src
  exact ⟨l,_,original_run program launch ran,wire.symm,rfl,difference pg early lim l p r⟩

theorem guarded_process (program : CheckedExecution.Program pg)
    {σ : Type} [BEq σ] [LawfulBEq σ] (digest : KeyRoute.Feed → σ)
    (ok : check program target early a lim svc argv fs fmt raw file claim = some ans) :
    ∃ l p pk, IntegratedRoute.Agreement program.route digest target early a (extend lim)
        svc argv fs fmt Emit.good raw ans.guardedFile ans.guardedSeen l p pk ∧
      ReceiptDetail.Supports (extend lim) l p pk ans.guardedFile ans.detail ∧
      CheckedExecution.Executed program digest l p pk :=
  (CheckedExecution.complete program digest).mp (guarded_check program ok)


end RegexRel.SourceRelation.Checked.PairedReceipt
