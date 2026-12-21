module

public import RegexRel.SourceMatch.Resource.FrontendBlocks
public import RegexRel.SourceMatch.Resource.SearchBlocks
public import RegexRel.SourceRelation.Checked.ReceiptDetail

/-! A single request preflight uses the grammar and construction block
charges, the arity-sensitive search reserve and the publication lease.
It runs before reading clock events or receipt bytes. The same receipt
reader recovers the walk used to prove the accepted storage bound.
Actual allocator availability, native growth, compiled frame sizes and
opaque library work remain contracts. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.JoinedBlocks

open SourceRelation SourceRelation.Checked SourceMatch.Trust RelationEvidence
open BudgetedHeaders (Limit Ran Calls)
open HeaderRoute (Launch)
open MeteredRoute (Price carry stackNeed)
open RouteEnvelope (env)
open OutputStorage (Lease charged Fees)
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open NativeStorage (policy)

set_option maxRecDepth 12288
set_option maxHeartbeats 1800000

def limit (pin : Canonical.Capture) (a : Limit) (l : Launch) : Limit :=
  FrontendBlocks.routeLimit (env pin l.route) a l.route.val.fields.request

def worker (pin : Canonical.Capture) (a : Limit) (l : Launch) (p : Price) : Nat :=
  SearchBlocks.reserve (limit pin a l).fees p.input p.graphs.query (env pin l.route).cfg.cap.toNat

def publication (pin : Canonical.Capture) (a : Limit) (l : Launch) (p : Price) : Nat :=
  PhaseBudget.surcharge (env pin l.route) (limit pin a l).fees p.graphs

def heapNeed (pin : Canonical.Capture) (early : Bool) (a : Limit) (l : Launch) (p : Price) : Nat :=
  carry early a l + max p.build.total (worker pin a l p + publication pin a l p)

def permits (pin : Canonical.Capture) (early : Bool) (a : Limit) (l : Launch) (p : Price) : Bool :=
  decide (0 < a.fees.alignment ∧ a.fees.alignment ≤ 2^63 ∧ 8 ∣ a.fees.alignment ∧
    0 < a.fees.frame ∧ 0 < a.parser.frame ∧ heapNeed pin early a l p ≤ a.heap ∧
    a.heap < 2^63 ∧ stackNeed a l ≤ a.stack ∧ a.stack < 2^63)

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
    {early : Bool} {a : Limit} {l : Launch} {p : Price}
    {lim : Schema.Limits} {raw : List ClockSites.Reading} {pk : CommandTrace.Packet}
    {io : Emit.Service} {file : ByteArray} {claim : Delivery.Seen}

theorem permits_iff :
    permits pin early a l p = true ↔
      0 < a.fees.alignment ∧ a.fees.alignment ≤ 2^63 ∧ 8 ∣ a.fees.alignment ∧
      0 < a.fees.frame ∧ 0 < a.parser.frame ∧ heapNeed pin early a l p ≤ a.heap ∧
      a.heap < 2^63 ∧ stackNeed a l ≤ a.stack ∧ a.stack < 2^63 :=
  decide_eq_true_iff

theorem heap_le (pin : Canonical.Capture) (early : Bool) (a : Limit) (l : Launch) (p : Price) :
    heapNeed pin early a l p ≤ MeteredRoute.heapNeed (env pin l.route) early (limit pin a l) l p := by
  unfold heapNeed MeteredRoute.heapNeed MeteredRoute.later worker publication
  rw [show carry early (limit pin a l) l = carry early a l from rfl]
  exact Nat.add_le_add_left (max_le_max_left _ (Nat.add_le_add_right (SearchBlocks.reserve_le ..) _)) _

theorem tight (ok : permits pin early a l p = true) :
    permits pin early {a with heap := heapNeed pin early a l p, stack := stackNeed a l} l p = true ∧
    (∀ n, n < heapNeed pin early a l p → permits pin early {a with heap := n} l p = false) ∧
    (∀ n, n < stackNeed a l → permits pin early {a with stack := n} l p = false) := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi⟩ := permits_iff.mp ok
  refine ⟨permits_iff.mpr ⟨ha,hb,hc,hd,he,le_rfl,hf.trans_lt hg,le_rfl,hh.trans_lt hi⟩, ?_, ?_⟩
  · intro n below
    exact Bool.eq_false_iff.mpr fun accepted =>
      (Nat.not_le.mpr below) (permits_iff.mp accepted).2.2.2.2.2.1
  · intro n below
    exact Bool.eq_false_iff.mpr fun accepted =>
      (Nat.not_le.mpr below) (permits_iff.mp accepted).2.2.2.2.2.2.2.1

structure Rooms (pin : Canonical.Capture) (early : Bool) (a : Limit) (l : Launch) (p : Price) : Prop where
  aligned : 0 < a.fees.alignment
  alignment : a.fees.alignment ≤ 2^63
  build : p.build.check (limit pin a l).fees (a.heap - carry early a l) = true
  after : carry early a l + (worker pin a l p + publication pin a l p) ≤ a.heap
  parserStack : BudgetedHeaders.parseBytes a l ≤ a.stack
  publicationStack : OutputStorage.stackNeed a.fees ≤ a.stack
  heapWidth : a.heap < 2^63
  totalWidth : a.heap + a.stack < 2^64

theorem rooms (ok : permits pin early a l p = true) : Rooms pin early a l p := by
  obtain ⟨ha,hb,hc,_,_,used,width,slots,stackWidth⟩ := permits_iff.mp ok
  unfold heapNeed at used
  unfold stackNeed at slots
  exact ⟨ha,hb,(ConstructionBudget.check_iff ..).mpr ⟨ha,hb,hc,by omega,by omega⟩,
    by omega,by omega,by omega,width,by omega⟩

private theorem construction {ctx : Canonical.Context} {f : Fees} {x : RelationModel.Request}
    {q : QueryInput} {plan : ConstructionBudget.Plan} {room : Nat}
    (parsed : RelationModel.parse ctx.cfg.policy x = .ok q)
    (priced : MeteredRoute.construction ctx f x q = some plan)
    (paid : plan.check f room = true) : MeteredRoute.Built ctx f x q room := by
  cases x with
  | empty text =>
    cases h : RustParserAnchors.checkedWhole ctx.cfg.policy text with
    | error e => simp [RelationModel.parse,h] at parsed
    | ok t =>
      have first := (model_parse_operand ctx.cfg text t).mpr h
      exact ⟨t,first,ConstructionBudget.accepted first priced paid⟩
  | pair _ left right =>
    cases hl : RustParserAnchors.checkedWhole ctx.cfg.policy left with
    | error e => simp [RelationModel.parse,hl] at parsed
    | ok t =>
      cases hr : RustParserAnchors.checkedWhole ctx.cfg.policy right with
      | error e => simp [RelationModel.parse,hl,hr] at parsed
      | ok u =>
        have first := (model_parse_operand ctx.cfg left t).mpr hl
        have second := (model_parse_operand ctx.cfg right u).mpr hr
        have both : parsePair ctx.cfg left right = .ok (t,u) := by
          simp [parsePair,first,second,Except.mapError,Bind.bind,Except.bind,Pure.pure,Except.pure]
        exact ⟨t,u,both,ConstructionBudget.accepted_pair both priced paid⟩

theorem constructed (price : FrontendBlocks.quote pg l a.fees = some p)
    (ok : permits pin early a l p = true) :
    FrontendBlocks.Built (env pin l.route) a.fees l.route.val.fields.request p.input
      (a.heap - carry early a l) := by
  have quoted : MeteredRoute.quote pg l (limit pin a l).fees = some p := price
  obtain ⟨ready,priced⟩ := MeteredRoute.quote_iff.mp quoted
  obtain ⟨parsed,_,_⟩ := QualifiedProcess.prepared (BudgetedOutput.ready ready)
  have fit := rooms ok
  exact FrontendBlocks.built_of_metered fit.aligned (construction parsed priced fit.build)

def Walked (pin : Canonical.Capture) (a : Limit) (l : Launch) (p : Price)
    (pk : CommandTrace.Packet) : Prop :=
  let ctx := env pin l.route
  ∃ (trace : Clock.Trace) (w : RustSearchDriver.Report p.graphs.query),
    pk.result.reply = RustNfaBackend.project p.graphs.profile w ∧
    pk.clock = trace ∧
    SearchBlocks.Covered (limit pin a l).fees p.input p.graphs ctx.cfg.cap.toNat
      ctx.cfg.deadline.toNat trace.clock w

theorem walked (price : FrontendBlocks.quote pg l a.fees = some p)
    (aligned : 0 < a.fees.alignment) (ran : Ran pg lim l raw pk) : Walked pin a l p pk := by
  have quoted : MeteredRoute.quote pg l (limit pin a l).fees = some p := price
  have planned := (MeteredRoute.quote_iff.mp quoted).1
  obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨q,b,r,plan,observed,_,_,rfl⟩ := CommandTrace.produce_iff.mp made
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (planned.symm.trans plan))
  have cert := BudgetedOutput.certify_run plan observed
  exact ⟨r.timed.trace,r.timed.worker,rfl,rfl,SearchBlocks.covered aligned cert.trace⟩

theorem frontend_words (ok : permits pin early a l p = true)
    {xs : List ConstructionBudget.Block} {b : ConstructionBudget.Block}
    (fit : a.fees.libraryHeap + ConstructionBudget.charge a.fees xs ≤ a.heap - carry early a l)
    (seen : b ∈ xs) :
    charged a.fees b.payload < 2^63 ∧
    (BitVec.ofNat 64 b.stride * BitVec.ofNat 64 b.slots).toNat = b.payload ∧
    (BitVec.ofNat 64 b.payload + BitVec.ofNat 64 a.fees.metadata +
      BitVec.ofNat 64 (a.fees.alignment-1)).toNat = b.payload + a.fees.metadata + (a.fees.alignment-1) := by
  have room := rooms ok
  have safe : ConstructionBudget.charge a.fees xs < 2^63 :=
    ((Nat.le_add_left _ _).trans (fit.trans (Nat.sub_le ..))).trans_lt room.heapWidth
  exact ConstructionBudget.block_words room.aligned room.alignment safe seen

theorem search_words (ok : permits pin early a l p = true) {xs : List Nat}
    (fit : WalkBudget.bill (limit pin a l).fees xs ≤ worker pin a l p) :
    ∀ n ∈ PhaseBudget.live xs, n ≤ charged a.fees n ∧ charged a.fees n < 2^63 := by
  have room := rooms ok
  have search : worker pin a l p ≤ a.heap := by have paid := room.after; omega
  exact WalkBudget.signed room.aligned (fit.trans search) room.heapWidth

open OutputStorage (occurs reportCells settings)

/-- Charge one allowed publication cut alongside any covered worker cut.
The bill includes the header, retained syntax and graphs, publication
buffers and the supplemented library workspace. -/
def PhasePaid (pin : Canonical.Capture) (early : Bool) (a : Limit) (l : Launch) (p : Price)
    (pk : CommandTrace.Packet) : Prop :=
  let ctx := env pin l.route
  let f := (limit pin a l).fees
  ∀ xs, WalkBudget.bill f xs ≤ worker pin a l p →
  ∀ ev, occurs ctx l.route.val.fields.request p.graphs pk ev →
  ∀ bs : List Nat, Lease policy (reportCells (settings ctx) l.route.val.fields.request pk.result.reply ++
      ev.cells p.graphs (BudgetedOutput.frameSize ctx p.graphs)) bs →
    carry early a l + (WalkBudget.bill f xs + ((bs.map (charged f)).sum + f.libraryHeap)) ≤ a.heap ∧
      OutputStorage.stackCost f ev.frames ≤ a.stack

theorem phase_paid (ok : permits pin early a l p = true)
    (published : MeteredRoute.Published (env pin l.route) (limit pin a l).fees
      l.route.val.fields.request p.graphs pk) : PhasePaid pin early a l p pk := by
  intro xs search ev active bs leased
  obtain ⟨bill,stack⟩ := published ev active bs leased
  have room := rooms ok
  exact ⟨(Nat.add_le_add_left (Nat.add_le_add search bill) _).trans room.after,
    stack.trans room.publicationStack⟩

structure Covered (pin : Canonical.Capture) (early : Bool) (a : Limit) (l : Launch) (p : Price)
    (lim : Schema.Limits) (pk : CommandTrace.Packet) : Prop where
  build : FrontendBlocks.Built (env pin l.route) a.fees l.route.val.fields.request p.input
    (a.heap - carry early a l)
  walk : Walked pin a l p pk
  publication : MeteredRoute.Published (env pin l.route) (limit pin a l).fees
    l.route.val.fields.request p.graphs pk
  phases : PhasePaid pin early a l p pk
  calls : Calls pg l p.input p.graphs pk
  explanation : Explains (PinDelta.authority lim) l.route pk pk.file

theorem bounded (price : FrontendBlocks.quote pg l a.fees = some p)
    (ok : permits pin early a l p = true) (ran : Ran pg lim l raw pk) :
    Covered (pg := pg) pin early a l p lim pk := by
  have quoted : MeteredRoute.quote pg l (limit pin a l).fees = some p := price
  have ready := (MeteredRoute.quote_iff.mp quoted).1
  have aligned := (rooms ok).aligned
  obtain ⟨calls,_,explanation⟩ :=
    MeteredRoute.evidence (f := (limit pin a l).fees) ready aligned ran
  have published : MeteredRoute.Published (env pin l.route) (limit pin a l).fees
      l.route.val.fields.request p.graphs pk := MeteredRoute.published ran ready aligned
  exact ⟨constructed price ok,walked price aligned ran,published,phase_paid ok published,
    calls,explanation⟩

/-- Use the independent receipt reader after passing the input-only price
check. Price construction is supplied by FrontendBlocks.quote. -/
def verify (pg : CheckedReceipts.Program pin) (early : Bool) (a : Limit) (lim : Schema.Limits)
    (l : Launch) (p : Price) (io : Emit.Service) (raw : List ClockSites.Reading)
    (file : ByteArray) (claim : Delivery.Seen) : Bool :=
  if permits pin early a l p then
    decide (IntegratedRoute.read pg early lim l io raw file = some claim)
  else false

theorem verify_iff :
    verify pg early a lim l p io raw file claim = true ↔
      permits pin early a l p = true ∧
      (early = true → (io .header l.header).fault = none) ∧
      ∃ pk, Ran pg lim l raw pk ∧ file = pk.file ∧ IntegratedRoute.delivered pin early l io pk = claim := by
  by_cases h : permits pin early a l p = true
  · rw [verify, ite_eq_left h, decide_eq_true_eq, IntegratedRoute.read_iff, h]
    exact ⟨fun outcome => ⟨rfl,outcome⟩, And.right⟩
  · simp [verify,h]

theorem verify_sound (price : FrontendBlocks.quote pg l a.fees = some p)
    (ok : verify pg early a lim l p io raw file claim = true) :
    ∃ pk, Ran pg lim l raw pk ∧ file = pk.file ∧ IntegratedRoute.delivered pin early l io pk = claim ∧
      Covered (pg := pg) pin early a l p lim pk := by
  obtain ⟨allowed,_,pk,ran,bytes,delivered⟩ := verify_iff.mp ok
  exact ⟨pk,ran,bytes,delivered,bounded price allowed ran⟩

open MatchRelG3CliEndpoint (Format)

variable {target : String} {svc : Startup.Services} {argv : List String}
    {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S}

def preflight (program : IntegratedRoute.Program pg) (target : String) (early : Bool)
    (a : Limit) (svc : Startup.Services) (argv : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) : Option (Launch × Price) := do
  if NativeTarget.admitted target then
    let l ← IntegratedRoute.start program early svc argv fs fmt
    let p ← FrontendBlocks.quote pg l a.fees
    if permits pin early a l p then do
      let _ ← IntegratedRoute.prepare program l.route.val.cfg (FrontendStorage.reserve p.input)
        l.route.val.fields.request
      return (l,p)
    else none
  else none

theorem preflight_iff (program : IntegratedRoute.Program pg) :
    preflight program target early a svc argv fs fmt = some (l,p) ↔
      NativeTarget.admitted target = true ∧ IntegratedRoute.start program early svc argv fs fmt = some l ∧
      FrontendBlocks.quote pg l a.fees = some p ∧ permits pin early a l p = true := by
  constructor
  · intro h
    unfold preflight at h
    split at h
    next available =>
      obtain ⟨launch,start,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨price,quoted,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      next accepted =>
        obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact ⟨available,start,quoted,accepted⟩
      · contradiction
    · contradiction
  · rintro ⟨available,start,quoted,accepted⟩
    have adjusted : MeteredRoute.quote pg l (limit pin a l).fees = some p := quoted
    simp [preflight,available,start,quoted,accepted,IntegratedRoute.prepared program adjusted]

def check (program : IntegratedRoute.Program pg) (target : String) (early : Bool)
    (a : Limit) (lim : Schema.Limits) (svc : Startup.Services) (argv : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) (io : Emit.Service)
    (raw : List ClockSites.Reading) (file : ByteArray) (claim : Delivery.Seen) : Bool :=
  match preflight program target early a svc argv fs fmt with
  | none => false
  | some (l,_) => decide (IntegratedRoute.read pg early lim l io raw file = some claim)

theorem checked (program : IntegratedRoute.Program pg)
    (ok : check program target early a lim svc argv fs fmt io raw file claim = true) :
    ∃ l p pk, preflight program target early a svc argv fs fmt = some (l,p) ∧
      Ran pg lim l raw pk ∧ file = pk.file ∧ IntegratedRoute.delivered pin early l io pk = claim ∧
      Covered (pg := pg) pin early a l p lim pk := by
  cases h : preflight program target early a svc argv fs fmt with
  | none => simp [check,h] at ok
  | some got =>
    obtain ⟨l,p⟩ := got
    obtain ⟨_,_,price,permit⟩ := (preflight_iff program).mp h
    have verified : verify pg early a lim l p io raw file claim = true := by
      simpa [verify,permit,check,h] using ok
    obtain ⟨pk,run,bytes,delivery,coverage⟩ := verify_sound price verified
    refine ⟨l,p,pk,?_,run,bytes,delivery,coverage⟩
    rfl

end RegexRel.SourceMatch.Resource.JoinedBlocks
