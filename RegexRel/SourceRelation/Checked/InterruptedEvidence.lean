module

public import RegexRel.SourceRelation.Checked.InterruptedRoute

/-! Consequences of a checked partial publication. The receipt certifies the
analysis even when its text cannot be decoded. Rechecking the guarded bytes
needs neither a second worker nor a conservative search reserve. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.InterruptedEvidence

open SourceMatch SourceMatch.Resource RelationEvidence
open WritePair (Writes serve before afterWrite)
open PinTransport (earlier later extend newFile)
open BudgetedHeaders (Limit Ran)
open HeaderRoute (Launch)
open MeteredRoute (Price)
open RouteEnvelope (erase)
open MatchRelG3CliEndpoint (Format)
open PairedReceipt (Pair)
open InterruptedRoute

set_option maxHeartbeats 930000
set_option maxRecDepth 16384

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
    {target : String} {w : Writes} {early : Bool} {a : Limit} {lim : Schema.Limits}
    {svc : Startup.Services} {argv : List String} {fs : MatchRelG3ConfigFile.Services I S}
    {fmt : Format I S} {raw : List ClockSites.Reading} {file : ByteArray} {claim : Delivery.Seen}
    {ans : Pair} {l : Launch} {p : Price} {r : Observed.Run p.graphs}

theorem candidate (price : FrontendBlocks.quote pg l a.fees = some p)
    (ok : inspect pg w early a lim l p raw file claim = some ans) :
    JoinedBlocks.verify pg early a (extend lim) l p (serve w) raw ans.guardedFile ans.guardedSeen = true ∧
    ans.guardedFile.size = file.size + 78 ∧
    PinTransport.restore pg lim l p raw ans.guardedFile = some file ∧
    ReceiptDetail.replay pg (extend lim) l p raw file = none := by
  obtain ⟨clear,allow,s,src,_,rfl⟩ := inspect_iff.mp ok
  have plan : MeteredRoute.quote pg l (VerifiedRoute.charge pin a l).fees = some p := price
  obtain ⟨wire,moved,_⟩ := PinTransport.forward plan src
  have certified := ReceiptDetail.certified (a := VerifiedRoute.charge pin a l) plan moved
  have ret : early = true → (serve w .header l.header).fault = none := by
    intro h
    subst early
    exact clear
  have reverse : PinTransport.restore pg lim l p raw (newFile pin lim l p s) = some file := by
    unfold PinTransport.restore
    rw [moved]
    exact congrArg some wire.symm
  exact ⟨JoinedBlocks.verify_iff.mpr ⟨allow,ret,_,certified.1,certified.2.1,rfl⟩,
    (PinTransport.size pin lim l p s).trans (congrArg (fun b : ByteArray => b.size + 78) wire.symm),
    reverse,PinTransport.reject_stale plan src⟩

theorem variation (pg : CheckedReceipts.Program pin)
    (ok : inspect pg w early a lim l p raw file claim = some ans) :
    claim.stop = ans.guardedSeen.stop ∧ claim.err = ans.guardedSeen.err ∧
    ∃ s, PinTransport.replay pg lim l p raw file = some s ∧
      let d := erase (PinTransport.oldPacket pin lim l p s)
      claim ≠ ans.guardedSeen ↔ PairedOutput.Collision pin l d ∧
        ∃ n, WritePair.First (PairedOutput.oldFrame pin l d) (GuardedProcess.render pin l.route d) n ∧
          WritePair.exposed n w.report := by
  obtain ⟨_,_,s,src,rfl,rfl⟩ := inspect_iff.mp ok
  have h := WritePair.compare pg.guarded w early lim l p s
  exact ⟨h.1,h.2.1,s,src,h.2.2⟩

theorem tight (ok : inspect pg w early a lim l p raw file claim = some ans) :
    inspect pg w early {a with heap := JoinedBlocks.heapNeed pin early a l p, stack := MeteredRoute.stackNeed a l} lim l p raw file claim = some ans ∧
    (∀ n, n < JoinedBlocks.heapNeed pin early a l p →
      inspect pg w early {a with heap := n} lim l p raw file claim = none) ∧
    (∀ n, n < MeteredRoute.stackNeed a l →
      inspect pg w early {a with stack := n} lim l p raw file claim = none) := by
  obtain ⟨clear,pay,seen⟩ := inspect_iff.mp ok
  obtain ⟨exactFit,lower,upper⟩ := JoinedBlocks.tight pay
  refine ⟨inspect_iff.mpr ⟨clear,exactFit,seen⟩,?_,?_⟩
  · intro n hn
    simp [inspect,guard,clear,lower n hn]
  · intro n hn
    simp [inspect,guard,clear,upper n hn]

theorem observations (program : VerifiedRoute.Program pg)
    (ok : check program target w early a lim svc argv fs fmt raw file claim = some ans) :
    ClockSites.Backed [] raw ∧ ∃ trace : Clock.Trace,
      raw = ClockSites.readings trace ∧ trace.valid = true ∧
      MatchJSON.Fits128 trace.phases trace.rendering := by
  obtain ⟨l,p,h,read⟩ := (check_iff program).mp ok
  have price := ((IntegratedRoute.preflight_iff program.base.route).mp
    ((VerifiedRoute.preflight_iff program).mp h)).2.2
  obtain ⟨_,_,s,src,_⟩ := inspect_iff.mp read
  obtain ⟨eq,valid,fit⟩ := CommandTrace.clock_exact (PinTransport.forward price src).2.2
  exact ⟨by rw [eq]; apply ClockSites.backed,_,eq,valid,fit⟩

theorem unique (program : VerifiedRoute.Program pg) {other : ByteArray}
    {second : Delivery.Seen} {b : Pair}
    (one : check program target w early a lim svc argv fs fmt raw file claim = some ans)
    (two : check program target w early a lim svc argv fs fmt raw other second = some b) :
    file = other ∧ claim = second ∧ ans = b := by
  obtain ⟨l,p,start,read⟩ := (check_iff program).mp one
  obtain ⟨l',p',start',read'⟩ := (check_iff program).mp two
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (start.symm.trans start'))
  have price := ((IntegratedRoute.preflight_iff program.base.route).mp
    ((VerifiedRoute.preflight_iff program).mp start)).2.2
  obtain ⟨_,_,s,src,rfl,_⟩ := inspect_iff.mp read
  obtain ⟨_,_,t,src',rfl,_⟩ := inspect_iff.mp read'
  obtain ⟨first,_,ran⟩ := PinTransport.forward price src
  obtain ⟨last,_,ran'⟩ := PinTransport.forward price src'
  have same := Option.some.inj (ran.symm.trans ran')
  have eqFile := first.trans ((congrArg CommandTrace.Packet.file same).trans last.symm)
  rw [← eqFile] at src' two ⊢
  have eqRun := Option.some.inj (src.symm.trans src')
  subst t
  exact ⟨rfl,rfl,Option.some.inj (one.symm.trans two)⟩

/-- Inverse evidence reader. No search is required to reconstruct the
original bytes or committed stream from a guarded receipt. -/
structure Prior where
  bytes : ByteArray
  seen : Delivery.Seen
  detail : ReceiptDetail.Detail

def prior (pin : Canonical.Capture) (w : Writes) (early : Bool) (lim : Schema.Limits)
    (l : Launch) (p : Price) (s : Observed.Run p.graphs) : Prior :=
  ⟨PinTransport.oldFile pin lim l p s, IntegratedRoute.result early l (serve w) (before w pin lim l p s),
    ReceiptDetail.summary l p s⟩

def reverse (pg : CheckedReceipts.Program pin) (w : Writes) (early : Bool) (a : Limit)
    (lim : Schema.Limits) (l : Launch) (p : Price) (raw : List ClockSites.Reading)
    (data : ByteArray) (seen : Delivery.Seen) : Option Prior := do
  guard (fault w early = none)
  guard (JoinedBlocks.permits pin early a l p)
  let r ← ReceiptDetail.replay pg (extend lim) l p raw data
  if IntegratedRoute.result early l (serve w) (afterWrite w pin lim l p r) = seen then
    some (prior pin w early lim l p r)
  else none

variable {data : ByteArray} {seen : Delivery.Seen} {out : Prior}

theorem reverse_iff :
    reverse pg w early a lim l p raw data seen = some out ↔
    fault w early = none ∧ JoinedBlocks.permits pin early a l p = true ∧
    ∃ s, ReceiptDetail.replay pg (extend lim) l p raw data = some s ∧
      IntegratedRoute.result early l (serve w) (afterWrite w pin lim l p s) = seen ∧
      prior pin w early lim l p s = out := by
  by_cases h : fault w early = none
  · cases hp : JoinedBlocks.permits pin early a l p <;>
      simp [reverse,guard,h,hp,Option.bind_eq_some_iff]
  · simp [reverse,guard,h]

theorem reciprocal (price : FrontendBlocks.quote pg l a.fees = some p) {d : ReceiptDetail.Detail} :
    inspect pg w early a lim l p raw file claim = some ⟨data,seen,d⟩ ↔
    reverse pg w early a lim l p raw data seen = some ⟨file,claim,d⟩ := by
  have plan : MeteredRoute.quote pg l (VerifiedRoute.charge pin a l).fees = some p := price
  rw [inspect_iff,reverse_iff]
  constructor
  · rintro ⟨clear,pay,s,src,rfl,eq⟩
    obtain ⟨rfl,rfl,rfl⟩ := Pair.mk.inj eq
    obtain ⟨wire,moved⟩ := (PinTransport.replay_iff plan).mp src
    subst file
    exact ⟨clear,pay,s,moved,rfl,rfl⟩
  · rintro ⟨clear,pay,s,moved,rfl,eq⟩
    obtain ⟨rfl,rfl,rfl⟩ := Prior.mk.inj eq
    obtain ⟨wire,src⟩ := PinTransport.backward plan moved
    subst data
    exact ⟨clear,pay,s,src,rfl,rfl⟩

/-- Replaying one valid file against a different returning write schedule
preserves both the prefix classification and its guarded evidence. -/
theorem reschedule (ok : inspect pg w early a lim l p raw file claim = some ans)
    (other : Writes) (ready : fault other early = none) :
    ∃ x y, inspect pg other early a lim l p raw file x =
      some ⟨ans.guardedFile,y,ans.detail⟩ := by
  obtain ⟨_,pay,s,src,_,rfl⟩ := inspect_iff.mp ok
  exact ⟨_,_,inspect_iff.mpr ⟨ready,pay,s,src,rfl,rfl⟩⟩

theorem reject_extra (program : VerifiedRoute.Program pg)
    (ok : check program target w early a lim svc argv fs fmt raw file claim = some ans)
    (other : Writes) (extra : List ClockSites.Reading) (nonempty : extra ≠ [])
    (bytes : ByteArray) (obs : Delivery.Seen) :
    check program target other early a lim svc argv fs fmt (raw ++ extra) bytes obs = none := by
  obtain ⟨_,t,eq,_⟩ := observations program ok
  cases h : check program target other early a lim svc argv fs fmt (raw ++ extra) bytes obs with
  | none => rfl
  | some b =>
    obtain ⟨_,u,eq',_⟩ := observations program h
    rw [eq] at eq'
    exact (nonempty (ClockSites.raw_prefix_free t u extra [] (by rw [eq',List.append_nil])).2).elim

variable {σ : Type} [BEq σ]

structure Agreement (program : VerifiedRoute.Program pg) (digest : KeyRoute.Feed → σ)
    (target : String) (w : Writes) (early : Bool) (a : Limit) (lim : Schema.Limits)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : Format I S) (raw : List ClockSites.Reading) (file : ByteArray)
    (claim : Delivery.Seen) (ans : Pair) (l : Launch) (p : Price) (s : Observed.Run p.graphs) : Prop where
  start : VerifiedRoute.preflight program target early a svc argv fs fmt = some (l,p)
  clear : fault w early = none
  allowed : JoinedBlocks.permits pin early a l p = true
  replayed : PinTransport.replay pg lim l p raw file = some s
  seen : IntegratedRoute.result early l (serve w) (before w pin lim l p s) = claim
  translated : project w pin early lim l p s = ans
  processes : Executions pg (serve w) early lim svc argv fs fmt raw l p s
  covered : JoinedBlocks.Covered (pg := pg) pin early a l p (extend lim)
    (ReceiptDetail.packet pin (extend lim) l p s)
  support : ReceiptDetail.Supports (extend lim) l p (ReceiptDetail.packet pin (extend lim) l p s)
    ans.guardedFile ans.detail
  producer : VerifiedRoute.Executed program digest l p (ReceiptDetail.packet pin (extend lim) l p s)

theorem complete [LawfulBEq σ] (program : VerifiedRoute.Program pg) (digest : KeyRoute.Feed → σ) :
    check program target w early a lim svc argv fs fmt raw file claim = some ans ↔
    ∃ l p s, Agreement program digest target w early a lim svc argv fs fmt raw file claim ans l p s := by
  rw [check_iff]
  constructor
  · rintro ⟨l,p,start,ok⟩
    obtain ⟨_,start',price⟩ := (IntegratedRoute.preflight_iff program.base.route).mp
      ((VerifiedRoute.preflight_iff program).mp start)
    obtain ⟨clear,pay,s,src,rfl,rfl⟩ := inspect_iff.mp ok
    obtain ⟨_,moved,_⟩ := PinTransport.forward price src
    obtain ⟨ran,_,support⟩ := ReceiptDetail.certified (a := VerifiedRoute.charge pin a l) price moved
    have cuts := JoinedBlocks.bounded (a := a) price pay ran
    exact ⟨l,p,s,start,clear,pay,src,rfl,rfl,
      executions program start' (by intro h; subst early; exact clear)
        (source_io (a := a) price src (serve w)) ran,cuts,support,
      VerifiedRoute.executed program digest
        (CheckedExecution.execution (a := VerifiedRoute.charge pin a l) program.base digest price cuts.calls)⟩
  · rintro ⟨l,p,s,h⟩
    exact ⟨l,p,h.start,inspect_iff.mpr ⟨h.clear,h.allowed,s,h.replayed,h.seen,h.translated⟩⟩


/-- The interrupted body does not change the language of either operand,
the least witness or the reason why the search stopped. -/
theorem returned (program : VerifiedRoute.Program pg) (digest : KeyRoute.Feed → σ)
    (ok : Agreement program digest target w early a lim svc argv fs fmt raw file claim ans l p r) :
    ReportLanguages.Returned program lim ans l p r := by
  obtain ⟨e,_,graphs,report,detail,_⟩ := ok.support
  refine ⟨ok.producer.2,?_,?_,?_⟩
  · have findings := ReportLanguages.from_session e
    rw [← report, ← detail, graphs] at findings
    exact findings
  · have price := ((IntegratedRoute.preflight_iff program.base.route).mp
      ((VerifiedRoute.preflight_iff program).mp ok.start)).2.2
    have ready := BudgetedOutput.ready (MeteredRoute.quote_iff.mp price).1
    have room := (QualifiedProcess.allowed_iff.mp (QualifiedProcess.preflight_iff.mp ready).2).2.1
    have ⟨_,reviewed,_⟩ := PinTransport.forward price ok.replayed
    obtain ⟨_,_,recovered⟩ := Option.bind_eq_some_iff.mp reviewed
    have observed := (RouteEnvelope.recover_sound pg.guarded.image recovered).1
    have actual := (Observed.inspect_exact pg.guarded.image.pipeline.base.worker observed).2.2.2.2.1
    have calls := ok.covered.calls
    obtain ⟨worker,worked,validated⟩ := WitnessBytes.qualified_report program.base.reconstruction
      program.base.original calls
    let base := RouteEnvelope.env pin l.route
    change Pipeline.workers pg.guarded.image.pipeline p.graphs.query p.graphs.profile
      base.cfg.cap.toNat base.cfg.deadline.toNat r.timed.trace.clock = some worker at worked
    have agrees := Pipeline.workers_agree pg.guarded.image.pipeline p.graphs
      base.cfg.cap.toNat base.cfg.deadline.toNat r.timed.trace.clock room
    have whole := agrees.trans actual
    have sameWorker : worker = r.timed.worker := Option.some.inj (worked.symm.trans whole)
    have sameValidation := congrArg
      (WitnessBytes.validate program.base.original program.base.path p.graphs base.cfg.cap.toNat)
      sameWorker
    exact ⟨whole, sameValidation.symm.trans validated⟩
  · refine ⟨e, graphs, ?_, ?_, ?_⟩
    · exact congrArg ReceiptDetail.Detail.phase detail.symm
    · rw [report]
      exact (ReportLanguages.from_session e).timeout.trans (ReceiptDetail.expired_iff e)
    · rw [report]
      exact (ReportLanguages.from_session e).refusal.trans (ReceiptDetail.capacity_iff e)

end RegexRel.SourceRelation.Checked.InterruptedEvidence
