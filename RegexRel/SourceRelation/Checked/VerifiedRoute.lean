module

public import RegexRel.SourceRelation.Checked.PairedReceipt
public import RegexRel.SourceRelation.Checked.DispatchRoute
public import RegexRel.SourceMatch.Trust.ClassCompilation
public import RegexRel.SourceMatch.Trust.ScalarRoute
public import RegexRel.SourceMatch.Resource.FrontendBlocks

/-! Tie the two pinned output streams to one decoded class frontend, parser reservation,
receiver dispatch and scalar validation run. The checker only replays local evidence.
The producer and the receiver executions are consequences of acceptance. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.VerifiedRoute

open SourceMatch SourceMatch.Trust RelationEvidence Resource
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open HeaderRoute (Launch)
open BudgetedHeaders (Limit)
open RouteEnvelope (env)
open MeteredRoute (Price)
open RustNfaArena (Resources)
open RelationModel (Request)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Format)
open RustNfaBackend (BackendReport)

set_option maxHeartbeats 680000
set_option maxRecDepth 16000

variable {pin : Canonical.Capture}

structure Program (pg : CheckedReceipts.Program pin) where
  base : CheckedExecution.Program pg
  scanner : ClassCompilation.Image pin.mir
  dispatch : DispatchRoute.Image pin.mir pg.guarded.image.cli

def load (pg : CheckedReceipts.Program pin) (probe : String) : Option (Program pg) := do
  let base ← CheckedExecution.load pg probe
  let classes ← ShorthandRoute.attach (CheckedExecution.parser base)
  let scanner ← ClassCompilation.attach classes
  let dispatch ← DispatchRoute.decode pin.mir pg.guarded.image.cli
  return ⟨base,scanner,dispatch⟩

variable {pg : CheckedReceipts.Program pin}
    {a : Limit} {early : Bool} {target : String} {svc : Startup.Services} {argv : List String}
    {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S} {lim : Schema.Limits}
    {raw : List ClockSites.Reading} {claim : Delivery.Seen} {file : ByteArray}
    {p : Price} {l : Launch} {pk : CommandTrace.Packet} {ans : PairedReceipt.Pair}

def parser (program : Program pg) : ClassCompilation.Image pin.mir :=
  {program.scanner with sh := {program.scanner.sh with esc := CheckedExecution.parser program.base}}

def prepare (program : Program pg) (cfg : NativeConfig) (rs : Resources) (x : Request) :
    Option (QueryInput × Prepared) := do
  let .ok q ← ClassCompilation.read (parser program) cfg x | none
  let b ← CheckedExecution.build program.base.nodes program.base.route.base.slice
    pg.guarded.image.pipeline rs q
  if Resource.prepareCheck cfg.cap.toNat b then some (q,b) else none

theorem prepare_exact (program : Program pg) (cfg : NativeConfig) (rs : Resources) (x : Request) :
    prepare program cfg rs x = CheckedExecution.prepare program.base cfg rs x := by
  simp only [prepare,ClassCompilation.read_exact,ShorthandRoute.read_exact]
  rfl

def charge (pin : Canonical.Capture) (a : Limit) (l : Launch) :=
  FrontendBlocks.routeLimit (env pin l.route) a l.route.val.fields.request

def preflight (program : Program pg) (target : String) (early : Bool) (a : Limit)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : Format I S) : Option (Launch × Price) := do
  if NativeTarget.admitted target then
    let l ← IntegratedRoute.start program.base.route early svc argv fs fmt
    let p ← FrontendBlocks.quote pg l a.fees
    let _ ← prepare program l.route.val.cfg (FrontendStorage.reserve p.input) l.route.val.fields.request
    return (l,p)
  else none

theorem preflight_iff (program : Program pg) :
    preflight program target early a svc argv fs fmt = some (l,p) ↔
      IntegratedRoute.preflight program.base.route target early (charge pin a l).fees svc argv fs fmt =
        some (l,p) := by
  rw [IntegratedRoute.preflight_iff]
  constructor
  · intro h
    unfold preflight at h
    split at h
    next pass =>
      obtain ⟨r,first,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨q,second,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨pass,first,second⟩
    · contradiction
  · rintro ⟨pass,first,second⟩
    have price : FrontendBlocks.quote pg l a.fees = some p := second
    simp only [preflight,pass,first,price,prepare_exact,CheckedExecution.prepared program.base second,
      ite_true,Bind.bind,Option.bind_some]
    rfl

def check (program : Program pg) (target : String) (early : Bool)
    (a : Limit) (lim : Schema.Limits) (svc : Startup.Services) (argv : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) (raw : List ClockSites.Reading)
    (file : ByteArray) (claim : Delivery.Seen) : Option PairedReceipt.Pair := do
  let (l,p) ← preflight program target early a svc argv fs fmt
  PairedReceipt.inspect pg early (charge pin a l) lim l p raw file claim

theorem check_iff (program : Program pg) :
    check program target early a lim svc argv fs fmt raw file claim = some ans ↔
    ∃ l p, IntegratedRoute.preflight program.base.route target early (charge pin a l).fees
      svc argv fs fmt = some (l,p) ∧
      PairedReceipt.inspect pg early (charge pin a l) lim l p raw file claim = some ans := by
  simp only [check,Bind.bind,Option.bind_eq_some_iff,Prod.exists,preflight_iff]

variable {σ : Type} [BEq σ]

def produce (program : Program pg) (digest : KeyRoute.Feed → σ) (ctx : Canonical.Context)
    (x : Request) : Option (BackendReport × WitnessReplay.Trace) := do
  let (_,b) ← prepare program ctx.cfg ctx.first x
  let worker ← KeyRoute.workers program.base.route.base.slice.keys pg.guarded.image.pipeline digest
    b.query b.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock
  let d ← ReconstructionRoute.draft program.base.path (WitnessReplay.allowance ctx.cfg.cap.toNat) worker
  let v ← ScalarRoute.validateTrace program.base.original b d
  return (d,v)

theorem produce_exact (program : Program pg) (digest : KeyRoute.Feed → σ)
    (ctx : Canonical.Context) (x : Request) :
    produce program digest ctx x = CheckedExecution.produce program.base digest ctx x := by
  simp only [produce,prepare_exact,ScalarRoute.validate_trace_exact,CheckedExecution.produce]

def Executed (program : Program pg) (digest : KeyRoute.Feed → σ) (l : Launch) (p : Price)
    (pk : CommandTrace.Packet) : Prop :=
  let x := l.route.val.fields.request
  let ctx := CheckedReceipts.context pin l.route p.input pk
  (∃ d trace, produce program digest ctx x = some (d,trace) ∧
    trace.result = .ok pk.result.reply ∧
    (∀ text, d.witness = some text → OriginalValidation.Classification p.input text trace)) ∧
  ∀ viaCLI, DispatchRoute.run ctx pg.guarded.image program.dispatch program.base.original viaCLI x =
    some (.success pk.result.reply)

theorem executed (program : Program pg) (digest : KeyRoute.Feed → σ)
    (run : CheckedExecution.Executed program.base digest l p pk) : Executed program digest l p pk := by
  have methods := Option.some.inj ((ReceiverRoute.calls_bound program.dispatch.receiverBound).symm.trans
    (CheckedReceipts.paired pg).1)
  obtain ⟨⟨d,t,produced,valid,cls⟩,cli,direct⟩ := run
  refine ⟨⟨d,t,(produce_exact program digest _ _).trans produced,valid,cls⟩,?_⟩
  intro viaCLI
  erw [DispatchRoute.run_exact (ctx := CheckedReceipts.context pin l.route p.input pk)
    (pg := pg.guarded.image) program.dispatch program.base.original viaCLI l.route.val.fields.request, methods]
  cases viaCLI
  · exact direct
  · exact cli


open PinTransport (oldPacket extend)
open PairedReceipt (Pair)
variable [LawfulBEq σ]

/-- The same replayed prefix determines both process observations, the input-derived
parser cut bound, the terminal evidence, the checked producer and both source callers. -/
def Agreement (program : Program pg) (digest : KeyRoute.Feed → σ) (target : String)
    (early : Bool) (a : Limit) (lim : Schema.Limits)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : Format I S) (raw : List ClockSites.Reading) (file : ByteArray)
    (claim : Delivery.Seen) (ans : Pair) (l : Launch) (p : Price) (r : Observed.Run p.graphs) : Prop :=
  let b := charge pin a l
  let prev := oldPacket pin lim l p r
  let next := ReceiptDetail.packet pin (extend lim) l p r
  IntegratedRoute.preflight program.base.route target early b.fees svc argv fs fmt = some (l,p) ∧
  FrontendBlocks.permits pin early a l p = true ∧
  PinTransport.replay pg lim l p raw file = some r ∧
  IntegratedRoute.result early l Emit.good prev = claim ∧
  PairedReceipt.project pin early lim l p r = ans ∧
  PairedReceipt.Original pg early lim svc argv fs fmt raw l prev ∧
  prev.file = file ∧ next.file = ans.guardedFile ∧
  ans.guardedFile.size = file.size + 78 ∧
  claim.stop = ans.guardedSeen.stop ∧ claim.err = ans.guardedSeen.err ∧
  (claim ≠ ans.guardedSeen ↔ PairedOutput.Collision pin l (RouteEnvelope.erase prev)) ∧
  FrontendBlocks.Built (env pin l.route) a.fees l.route.val.fields.request p.input
    (a.heap - MeteredRoute.carry early a l) ∧
  IntegratedRoute.Agreement program.base.route digest target early b (extend lim) svc argv fs fmt
    Emit.good raw ans.guardedFile ans.guardedSeen l p next ∧
  ReceiptDetail.Supports (extend lim) l p next ans.guardedFile ans.detail ∧
  Executed program digest l p next

theorem complete (program : Program pg) (digest : KeyRoute.Feed → σ) :
    check program target early a lim svc argv fs fmt raw file claim = some ans ↔
    ∃ l p r, Agreement program digest target early a lim svc argv fs fmt raw file claim ans l p r := by
  rw [check_iff]
  constructor
  · rintro ⟨l,p,start,read⟩
    have checked := (PairedReceipt.check_iff program.base).mpr ⟨l,p,start,read⟩
    have size := (PairedReceipt.transport
      ((IntegratedRoute.preflight_iff program.base.route).mp start).2.2 read).2.2.1
    obtain ⟨l',p',pk,ag,support,exec⟩ := PairedReceipt.guarded_process program.base digest checked
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (ag.1.symm.trans start))
    obtain ⟨_,started,price⟩ := (IntegratedRoute.preflight_iff program.base.route).mp ag.1
    obtain ⟨permitted,r,src,rfl,rfl⟩ := PairedReceipt.inspect_iff.mp read
    obtain ⟨wire,moved,ran⟩ := PinTransport.forward price src
    have nextRun := (ReceiptDetail.certified (a := charge pin a _ ) price moved).1
    have same := Option.some.inj (ag.2.2.2.1.symm.trans nextRun)
    subst pk
    have cuts := (FrontendBlocks.bounded (a := a) price permitted nextRun).1
    obtain ⟨exit,err,changed⟩ := PairedReceipt.difference pg early lim _ _ r
    exact ⟨_,_,r,ag.1,permitted,src,rfl,rfl,PairedReceipt.original_run program.base started ran,
      wire.symm,rfl,size,exit,err,changed,cuts,ag,support,executed program digest exec⟩
  · rintro ⟨l,p,r,launch,allowed,src,out,matchPair,_⟩
    exact ⟨l,p,launch,PairedReceipt.inspect_iff.mpr ⟨allowed,r,src,out,matchPair⟩⟩

theorem unique (program : Program pg) {other : ByteArray} {second : Delivery.Seen} {b : Pair}
    (ok : check program target early a lim svc argv fs fmt raw file claim = some ans)
    (ok' : check program target early a lim svc argv fs fmt raw other second = some b) :
    file = other ∧ claim = second ∧ ans = b := by
  obtain ⟨l,p,start,read⟩ := (check_iff program).mp ok
  obtain ⟨l',p',start',read'⟩ := (check_iff program).mp ok'
  have eq := ((preflight_iff program).mpr start).symm.trans ((preflight_iff program).mpr start')
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  have price := ((IntegratedRoute.preflight_iff program.base.route).mp start).2.2
  obtain ⟨_,r,src,rfl,_⟩ := PairedReceipt.inspect_iff.mp read
  obtain ⟨_,s,src',rfl,_⟩ := PairedReceipt.inspect_iff.mp read'
  obtain ⟨one,_,ran⟩ := PinTransport.forward price src
  obtain ⟨two,_,ran'⟩ := PinTransport.forward price src'
  have same := Option.some.inj (ran.symm.trans ran')
  have eqFile := one.trans ((congrArg CommandTrace.Packet.file same).trans two.symm)
  have eqClaim := congrArg (IntegratedRoute.result early l Emit.good) same
  refine ⟨eqFile,eqClaim,?_⟩
  rw [eqFile,eqClaim] at ok
  exact Option.some.inj (ok.symm.trans ok')



/-- Reading a guarded receipt under the paired budget is also sufficient.
There is no obligation to supply or run the search that emitted the receipt. -/
theorem reciprocal (program : Program pg) :
    (∃ original observed, check program target early a lim svc argv fs fmt raw original observed =
      some ans) ↔
    ∃ l p, preflight program target early a svc argv fs fmt = some (l,p) ∧
      ReceiptDetail.review pg early (charge pin a l) (extend lim) l p Emit.good raw
        ans.guardedFile ans.guardedSeen = some ans.detail := by
  constructor
  · rintro ⟨original,observed,accepted⟩
    obtain ⟨l,p,h,src⟩ := (check_iff program).mp accepted
    have price := ((IntegratedRoute.preflight_iff program.base.route).mp h).2.2
    exact ⟨l,p,(preflight_iff program).mpr h,PairedReceipt.candidate price src⟩
  · rintro ⟨l,p,started,review⟩
    have h := (preflight_iff program).mp started
    have price := ((IntegratedRoute.preflight_iff program.base.route).mp h).2.2
    obtain ⟨r,moved,detail⟩ := ReceiptDetail.summary_source review
    obtain ⟨file,src⟩ := PinTransport.backward price moved
    have ok := (ReceiptDetail.accepted_iff (a := charge pin a l) price).mp
      (show (ReceiptDetail.review pg early (charge pin a l) (extend lim) l p Emit.good raw
        ans.guardedFile ans.guardedSeen).isSome = true from by rw [review]; rfl)
    obtain ⟨granted,read⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,pk,ran,_,seen⟩ := IntegratedRoute.read_iff.mp (of_decide_eq_true read)
    have ran' := (ReceiptDetail.certified (a := charge pin a l) price moved).1
    have same := Option.some.inj (ran.symm.trans ran')
    subst pk
    refine ⟨_,_,(check_iff program).mpr ⟨l,p,h,PairedReceipt.inspect_iff.mpr
      ⟨granted,r,src,rfl,?_⟩⟩⟩
    rcases ans with ⟨bytes,observation,answer⟩
    change bytes = _ at file
    change _ = observation at seen
    change answer = _ at detail
    unfold PairedReceipt.project
    rw [file,← seen,detail]

/-- Every elapsed measurement has an earlier corresponding start.
The witness is the measured run, including its rendering interval. -/
theorem observations (program : Program pg)
    (ok : check program target early a lim svc argv fs fmt raw file claim = some ans) :
    ClockSites.Backed [] raw ∧ ∃ trace : Clock.Trace,
      raw = ClockSites.readings trace ∧ trace.valid = true ∧
      MatchJSON.Fits128 trace.phases trace.rendering := by
  obtain ⟨l,p,h,read⟩ := (check_iff program).mp ok
  have price := ((IntegratedRoute.preflight_iff program.base.route).mp h).2.2
  obtain ⟨_,r,src,_⟩ := PairedReceipt.inspect_iff.mp read
  obtain ⟨eq,valid,fit⟩ := CommandTrace.clock_exact (PinTransport.forward price src).2.2
  exact ⟨by rw [eq]; apply ClockSites.backed,_,eq,valid,fit⟩

theorem reject_extra (program : Program pg)
    (ok : check program target early a lim svc argv fs fmt raw file claim = some ans)
    (extra : List ClockSites.Reading) (nonempty : extra ≠ []) (other : ByteArray)
    (second : Delivery.Seen) :
    check program target early a lim svc argv fs fmt (raw ++ extra) other second = none := by
  obtain ⟨_,t,eq,_⟩ := observations program ok
  cases h : check program target early a lim svc argv fs fmt (raw ++ extra) other second with
  | none => rfl
  | some b =>
    obtain ⟨_,u,eq',_⟩ := observations program h
    rw [eq] at eq'
    exact (nonempty (ClockSites.raw_prefix_free t u extra [] (by rw [eq',List.append_nil])).2).elim

end RegexRel.SourceRelation.Checked.VerifiedRoute
