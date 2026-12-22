module

public import RegexRel.SourceRelation.Checked.WritePair
public import RegexRel.SourceRelation.Checked.ReportLanguages
public import RegexRel.SourceMatch.Resource.JoinedBlocks

/-! Original and guarded process evidence with interrupted streams.
The header failure path cannot read a report, start a clock, or demand a
construction budget. After a returning header the checker recovers one
driver prefix, accepting only the observed writes and the joined bound. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.InterruptedRoute

open SourceMatch SourceMatch.Resource RelationEvidence
open WritePair (Writes serve before afterWrite)
open PinTransport (earlier later extend newFile)
open BudgetedHeaders (Limit Ran)
open HeaderRoute (Launch)
open MeteredRoute (Price)
open RouteEnvelope (erase)
open MatchRelG3CliEndpoint (Format)
open PairedReceipt (Pair)
open NativeStorage (policy)

set_option maxHeartbeats 850000
set_option maxRecDepth 16384

def fault (w : Writes) (early : Bool) := if early then w.header.fault else none

def project (w : Writes) (pin : Canonical.Capture) (early : Bool) (lim : Schema.Limits)
    (l : Launch) (p : Price) (s : Observed.Run p.graphs) : Pair :=
  ⟨newFile pin lim l p s,IntegratedRoute.result early l (serve w) (afterWrite w pin lim l p s),
    ReceiptDetail.summary l p s⟩

variable {pin : Canonical.Capture}

def inspect (pg : CheckedReceipts.Program pin) (w : Writes) (early : Bool) (a : Limit)
    (lim : Schema.Limits) (l : Launch) (p : Price) (raw : List ClockSites.Reading)
    (file : ByteArray) (claim : Delivery.Seen) : Option Pair := do
  guard (fault w early = none)
  guard (JoinedBlocks.permits pin early a l p)
  let r ← PinTransport.replay pg lim l p raw file
  if IntegratedRoute.result early l (serve w) (before w pin lim l p r) = claim then
    some (project w pin early lim l p r)
  else none

def check {pg : CheckedReceipts.Program pin} (program : VerifiedRoute.Program pg)
    (target : String) (w : Writes) (early : Bool) (a : Limit) (lim : Schema.Limits)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : Format I S) (raw : List ClockSites.Reading) (file : ByteArray)
    (claim : Delivery.Seen) : Option Pair := do
  guard (fault w early = none)
  let (l,p) ← VerifiedRoute.preflight program target early a svc argv fs fmt
  inspect pg w early a lim l p raw file claim

def stopped {pg : CheckedReceipts.Program pin} (program : VerifiedRoute.Program pg)
    (target : String) (w : Writes) (svc : Startup.Services) (argv : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) (raw : List ClockSites.Reading)
    (file : Option ByteArray) (claim : Delivery.Seen) : Bool :=
  (do
    guard (NativeTarget.admitted target)
    guard (raw = [] ∧ file = none)
    let f ← w.header.fault
    let l ← IntegratedRoute.start program.base.route true svc argv fs fmt
    return decide (Delivery.seen (HeaderRoute.interrupted (serve w) l f).trace = claim)
    : Option Bool).getD false

variable {pg : CheckedReceipts.Program pin} {target : String} {w : Writes} {early : Bool}
    {a : Limit} {lim : Schema.Limits} {svc : Startup.Services} {argv : List String}
    {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S} {raw : List ClockSites.Reading}
    {file : ByteArray} {claim : Delivery.Seen} {ans : Pair} {l : Launch} {p : Price}
    {r : Observed.Run p.graphs}

theorem inspect_iff :
    inspect pg w early a lim l p raw file claim = some ans ↔
    fault w early = none ∧ JoinedBlocks.permits pin early a l p = true ∧
    ∃ s, PinTransport.replay pg lim l p raw file = some s ∧
      IntegratedRoute.result early l (serve w) (before w pin lim l p s) = claim ∧
      project w pin early lim l p s = ans := by
  by_cases h : fault w early = none
  · cases hp : JoinedBlocks.permits pin early a l p <;>
      simp [inspect,guard,h,hp,Option.bind_eq_some_iff]
  · simp [inspect,guard,h]

theorem check_iff (program : VerifiedRoute.Program pg) :
    check program target w early a lim svc argv fs fmt raw file claim = some ans ↔
    ∃ l p, VerifiedRoute.preflight program target early a svc argv fs fmt = some (l,p) ∧
      inspect pg w early a lim l p raw file claim = some ans := by
  by_cases h : fault w early = none
  · simp [check,guard,h,Option.bind_eq_some_iff]
  · simp [check,guard,h,inspect_iff]

theorem stopped_iff (program : VerifiedRoute.Program pg) {opt : Option ByteArray} :
    stopped program target w svc argv fs fmt raw opt claim = true ↔
    NativeTarget.admitted target = true ∧ raw = [] ∧ opt = none ∧
    ∃ f l, w.header.fault = some f ∧
      HeaderRoute.start pg.guarded.image svc argv fs fmt = some (.ok l) ∧
      Delivery.seen (HeaderRoute.interrupted (serve w) l f).trace = claim := by
  cases t : NativeTarget.admitted target <;> by_cases h : raw = [] ∧ opt = none
  all_goals try (simp [stopped,t,h,guard,← and_assoc]; done)
  · obtain ⟨rfl,rfl⟩ := h
    cases f : w.header.fault <;>
      simp [stopped,t,guard,f,Option.getD_eq_iff,Option.bind_eq_some_iff,IntegratedRoute.header_start]

theorem interrupted (program : VerifiedRoute.Program pg) {opt : Option ByteArray}
    (ok : stopped program target w svc argv fs fmt raw opt claim = true) :
    raw = [] ∧ opt = none ∧ ∃ l f,
      claim = ⟨.abort f,w.header.bytes l.header,ByteArray.empty⟩ ∧
      (∀ (limits : Schema.Limits) (events : List ClockSites.Reading),
        HeaderRoute.original pg.guarded.image policy limits svc argv fs fmt (serve w) events =
          some (HeaderRoute.interrupted (serve w) l f) ∧
        HeaderRoute.run pg.guarded policy limits svc argv fs fmt (serve w) events =
          some (HeaderRoute.interrupted (serve w) l f)) ∧
      (∀ a lim events file claim, check program target w true a lim svc argv fs fmt events file claim = none) := by
  obtain ⟨_,rfl,rfl,f,l,bad,launch,rfl⟩ := (stopped_iff program).mp ok
  have bad' : (serve w .header l.header).fault = some f := bad
  refine ⟨rfl,rfl,l,f,?_,fun limits events =>
    ⟨?_,HeaderRoute.run_interrupted launch bad'⟩,?_⟩
  · simp [HeaderRoute.interrupted,Delivery.seen,Emit.stream,Emit.Site.channel,serve]
  · simp only [HeaderRoute.original,HeaderRoute.finish,launch,Bind.bind,Option.bind_some,bad']
  · intros
    simp [check,guard,fault,bad]

theorem source_io (price : FrontendBlocks.quote pg l a.fees = some p)
    (src : PinTransport.replay pg lim l p raw file = some r) (io : Emit.Service) :
    CommandTrace.run (SourceDelivery.base pin io l.route) pg.guarded.image policy
      (earlier lim l) raw = some (WritePair.previousIO io pin lim l p r) := by
  obtain ⟨events,clock,got⟩ := Option.bind_eq_some_iff.mp src
  change RouteEnvelope.recover (RouteEnvelope.env pin l.route) (earlier lim l) p.graphs events file =
    some r at got
  obtain ⟨ran,done,fit,_⟩ := RouteEnvelope.recover_sound pg.guarded.image got
  have quoted : MeteredRoute.quote pg l (VerifiedRoute.charge pin a l).fees = some p := price
  have planned := (MeteredRoute.quote_iff.mp quoted).1
  apply Option.bind_eq_some_iff.mpr
  refine ⟨events,clock,CommandTrace.produce_iff.mpr ?_⟩
  exact ⟨p.input,p.graphs,r,planned,ran,done,fit,rfl⟩

def Executions (pg : CheckedReceipts.Program pin) (io : Emit.Service) (early : Bool) (lim : Schema.Limits)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : Format I S) (raw : List ClockSites.Reading) (l : Launch) (p : Price)
    (r : Observed.Run p.graphs) : Prop :=
  let prev := WritePair.previousIO io pin lim l p r
  let next := WritePair.guardedIO io pin lim l p r
  if early then
    HeaderRoute.original pg.guarded.image policy lim svc argv fs fmt io raw =
      some (HeaderRoute.continued io l prev) ∧
    HeaderRoute.run pg.guarded policy (extend lim) svc argv fs fmt io raw =
      some (HeaderRoute.continued io l next)
  else
    SourceDelivery.run pg.guarded.image policy (PinTransport.prior lim) svc argv fs
      io raw = some prev ∧
    GuardedProcess.run pg.guarded policy (extend lim) svc argv fs io raw = some (l.route,next)

theorem executions {io : Emit.Service} (program : VerifiedRoute.Program pg)
    (started : IntegratedRoute.start program.base.route early svc argv fs fmt = some l)
    (clear : early = true → (io .header l.header).fault = none)
    (first : CommandTrace.run (SourceDelivery.base pin io l.route) pg.guarded.image policy
      (earlier lim l) raw = some (WritePair.previousIO io pin lim l p r))
    (second : Ran pg (extend lim) l raw (ReceiptDetail.packet pin (extend lim) l p r)) :
    Executions pg io early lim svc argv fs fmt raw l p r := by
  cases early with
  | true =>
    have launch := (IntegratedRoute.header_start program.base.route).mp started
    have ret : (io .header l.header).fault = none := clear rfl
    refine ⟨?_,(HeaderRoute.run_continued launch ret).mpr
      ⟨_,RouteEnvelope.produce_iff.mpr ⟨_,second,rfl⟩,rfl⟩⟩
    simp only [HeaderRoute.original,HeaderRoute.finish,launch,Bind.bind,Option.bind_some,ret]
    exact congrArg (Option.map (HeaderRoute.continued io l)) first
  | false =>
    obtain ⟨d,launch,rfl⟩ := (IntegratedRoute.plain_start program.base.route).mp started
    exact ⟨Option.bind_eq_some_iff.mpr ⟨d,launch,first⟩,
      GuardedProcess.run_iff.mpr ⟨_,RouteEnvelope.generate_iff.mpr
        ⟨launch,_,Option.bind_eq_some_iff.mpr ⟨d,launch,second⟩,rfl⟩,rfl⟩⟩

end RegexRel.SourceRelation.Checked.InterruptedRoute
