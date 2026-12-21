module

public import RegexRel.SourceRelation.Checked.WalkBudget
public import RegexRel.SourceMatch.Resource.ConstructionBudget

/-! Phase-local preflight for both process modes. The parser entries are
the grammar meter's payload units. Unmodeled library allocation and parser
overhead must be supplied in the extra allowance. No observation, receipt,
witness or delivered byte occurs in the price calculation. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.MeteredRoute
open SourceMatch RelationEvidence
open SourceMatch.Resource SourceMatch.Resource.FrontendLifetime SourceMatch.Trust
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open RelationModel (Request)
open MatchRelG3CliEndpoint (wordMax)
open HeaderRoute (Launch)
open BudgetedHeaders (Limit hold parseBytes Ran Calls)
open RouteEnvelope (env)
open OutputStorage (Fees charged occurs optsOf settings reportCells Lease)
open NativeStorage (policy)
open MatchJSON (Fits128)
open QualifiedProcess (reportBytes)

set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

structure Price where
  input : QueryInput
  graphs : Prepared
  build : ConstructionBudget.Plan

def construction (ctx : Canonical.Context) (f : Fees) (x : Request) (q : QueryInput) :=
  let rs := FrontendStorage.reserve q
  match x with
  | .empty text => ConstructionBudget.estimate f ctx.cfg rs text f.libraryHeap
  | .pair _ left right => ConstructionBudget.estimatePair f ctx.cfg rs rs left right f.libraryHeap

def quote {pin : Canonical.Capture} (pg : CheckedReceipts.Program pin) (l : Launch) (f : Fees) :
    Option Price := do
  let ctx := env pin l.route
  let x := l.route.val.fields.request
  let (q,b) ← BudgetedOutput.plan ctx pg.guarded.image.pipeline policy x
  let build ← construction ctx f x q
  return ⟨q,b,build⟩

def carry (early : Bool) (a : Limit) (l : Launch) := if early then hold a l else 0

def later (ctx : Canonical.Context) (f : Fees) (p : Price) :=
  WalkBudget.reserve f p.input p.graphs.query ctx.cfg.cap.toNat + PhaseBudget.surcharge ctx f p.graphs

def heapNeed (ctx : Canonical.Context) (early : Bool) (a : Limit) (l : Launch) (p : Price) :=
  carry early a l + max p.build.total (later ctx a.fees p)

def stackNeed (a : Limit) (l : Launch) := max (parseBytes a l) (OutputStorage.stackNeed a.fees)

def permits (ctx : Canonical.Context) (early : Bool) (a : Limit) (l : Launch) (p : Price) :=
  decide (0 < a.fees.alignment ∧ a.fees.alignment ≤ 2^63 ∧ 8 ∣ a.fees.alignment ∧
    0 < a.fees.frame ∧ 0 < a.parser.frame ∧ heapNeed ctx early a l p ≤ a.heap ∧
    a.heap < 2^63 ∧ stackNeed a l ≤ a.stack ∧ a.stack < 2^63)

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
    {limits : Schema.Limits} {l : Launch} {p : Price} {a : Limit} {early : Bool}
    {ctx : Canonical.Context} {program : CommandTrace.Program ctx.pin}
    {context : Context} {q : QueryInput} {b : Prepared}
    {raw : List ClockSites.Reading} {pk : CommandTrace.Packet}
    {f : Fees} {x : Request} {ev : OutputStorage.Event}

theorem quote_iff : quote pg l f = some p ↔
    BudgetedOutput.plan (env pin l.route) pg.guarded.image.pipeline policy
      l.route.val.fields.request = some (p.input,p.graphs) ∧
    construction (env pin l.route) f l.route.val.fields.request p.input = some p.build := by
  cases p
  simp [quote,Option.bind_eq_some_iff]

theorem permits_iff {h s : Nat} : permits ctx early {a with heap := h, stack := s} l p = true ↔
    0 < a.fees.alignment ∧ a.fees.alignment ≤ 2^63 ∧ 8 ∣ a.fees.alignment ∧
    0 < a.fees.frame ∧ 0 < a.parser.frame ∧ heapNeed ctx early a l p ≤ h ∧
    h < 2^63 ∧ stackNeed a l ≤ s ∧ s < 2^63 := by
  unfold permits
  exact decide_eq_true_iff

theorem tight (ok : permits ctx early a l p = true) :
    permits ctx early {a with heap := heapNeed ctx early a l p, stack := stackNeed a l} l p = true ∧
    (∀ n, n < heapNeed ctx early a l p → permits ctx early {a with heap := n} l p = false) ∧
    (∀ n, n < stackNeed a l → permits ctx early {a with stack := n} l p = false) := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi⟩ := (permits_iff (a := a) (h := a.heap) (s := a.stack)).mp ok
  refine ⟨(permits_iff (a := a)).mpr ⟨ha,hb,hc,hd,he,le_rfl,hf.trans_lt hg,le_rfl,hh.trans_lt hi⟩,?_,?_⟩
  · intro n less
    exact Bool.eq_false_iff.mpr fun accepted =>
      (Nat.not_le.mpr less) ((permits_iff (a := a) (h := n) (s := a.stack)).mp accepted).2.2.2.2.2.1
  · intro n less
    exact Bool.eq_false_iff.mpr fun accepted =>
      (Nat.not_le.mpr less) ((permits_iff (a := a) (h := a.heap) (s := n)).mp accepted).2.2.2.2.2.2.2.1

theorem split (ok : permits ctx early a l p = true) :
    0 < a.fees.alignment ∧ p.build.check a.fees (a.heap - carry early a l) = true ∧
    carry early a l + p.build.total ≤ a.heap ∧ carry early a l + later ctx a.fees p ≤ a.heap ∧
    parseBytes a l ≤ a.stack ∧ OutputStorage.stackNeed a.fees ≤ a.stack ∧
    a.heap < 2^63 ∧ a.heap + a.stack < 2^64 := by
  obtain ⟨ha,hb,hc,_,_,hf,hg,hh,hi⟩ := (permits_iff (a := a) (h := a.heap) (s := a.stack)).mp ok
  unfold heapNeed at hf
  unfold stackNeed at hh
  refine ⟨ha,(ConstructionBudget.check_iff ..).mpr ⟨ha,hb,hc,by omega,by omega⟩,?_⟩
  omega

open ConstructionBudget (cuts charge resident)

/-- Every parser sample and write cut fits, including retention of the left
graph during construction of the right. The running compiler is deterministic. -/
def Built (ctx : Canonical.Context) (f : Fees) (x : Request) (q : QueryInput) (room : Nat) : Prop :=
  let rs := FrontendStorage.reserve q
  match x with
  | .empty text =>
    ∃ t, Parse.run ctx.cfg text = .ok t ∧ ArenaPlan.space rs t = true ∧
      text.utf8ByteSize < 2^64 ∧
      (∀ n ∈ (Grammar.measure ctx.cfg.policy text).cuts, f.libraryHeap + n ≤ room) ∧
      ∃ g : MatchRelC2Compile.Trace.Fragment rs, ArenaPlan.collect rs t = some g ∧ Build.run rs t = some g.graph ∧
      ∀ xs ∈ cuts g.storage.history, f.libraryHeap + (Grammar.measure ctx.cfg.policy text).retained +
        charge f xs ≤ room ∧ charge f xs < 2^63
  | .pair _ left right =>
    ∃ t u, parsePair ctx.cfg left right = .ok (t,u) ∧ ArenaPlan.space rs t = true ∧
      ArenaPlan.space rs u = true ∧
      (∀ n ∈ (Grammar.pair ctx.cfg.policy left right).cuts, f.libraryHeap + n ≤ room) ∧
      ∃ g h : MatchRelC2Compile.Trace.Fragment rs, Build.run rs t = some g.graph ∧ Build.run rs u = some h.graph ∧
      (∀ xs ∈ cuts g.storage.history, f.libraryHeap + (Grammar.pair ctx.cfg.policy left right).retained +
        charge f xs ≤ room) ∧
      ∀ xs ∈ cuts h.storage.history, f.libraryHeap + (Grammar.pair ctx.cfg.policy left right).retained +
        (charge f (resident g.graph.states) + charge f xs) ≤ room

theorem constructed (price : quote pg l a.fees = some p)
    (ok : permits (env pin l.route) early a l p = true) :
    Built (env pin l.route) a.fees l.route.val.fields.request p.input (a.heap - carry early a l) := by
  obtain ⟨pre,traced⟩ := quote_iff.mp price
  obtain ⟨parsed,_,_⟩ := QualifiedProcess.prepared (BudgetedOutput.ready pre)
  have guard := (split ok).2.1
  change RelationModel.parse (env pin l.route).cfg.policy l.route.val.fields.request = .ok p.input at parsed
  generalize l.route.val.fields.request = req at parsed traced ⊢
  let cfg := (env pin l.route).cfg
  change RelationModel.parse cfg.policy req = .ok p.input at parsed
  cases req with
  | empty text =>
    cases h : RustParserAnchors.checkedWhole cfg.policy text with
    | error e => simp [RelationModel.parse,h] at parsed
    | ok t =>
      have first := (model_parse_operand cfg text t).mpr h
      exact ⟨t,first,ConstructionBudget.accepted first traced guard⟩
  | pair _ left right =>
    cases hl : RustParserAnchors.checkedWhole cfg.policy left with
    | error e => simp [RelationModel.parse,hl] at parsed
    | ok t =>
      cases hr : RustParserAnchors.checkedWhole cfg.policy right with
      | error e => simp [RelationModel.parse,hl,hr] at parsed
      | ok u =>
        have first := (model_parse_operand cfg left t).mpr hl
        have second := (model_parse_operand cfg right u).mpr hr
        have both : parsePair cfg left right = .ok (t,u) := by
          simp [parsePair,first,second,Except.mapError,Bind.bind,Except.bind,Pure.pure,Except.pure]
        exact ⟨t,u,both,ConstructionBudget.accepted_pair both traced guard⟩

/-- The output bill includes resident report fields, rendering workspace,
timing replacement and the temporary charge for library calls. -/
def Published (ctx : Canonical.Context) (f : Fees) (x : Request)
    (b : Prepared) (pk : CommandTrace.Packet) : Prop :=
  ∀ ev, occurs ctx x b pk ev → ∀ ns : List Nat,
    Lease policy (reportCells (settings ctx) x pk.result.reply ++
      ev.cells b (BudgetedOutput.frameSize ctx b)) ns →
    (ns.map (charged f)).sum + f.libraryHeap ≤ PhaseBudget.surcharge ctx f b ∧
      OutputStorage.stackCost f ev.frames ≤ OutputStorage.stackNeed f

theorem published (exec : CommandTrace.run ctx program policy context raw = some pk)
    (planned : BudgetedOutput.plan ctx program.pipeline policy context.request = some (q,b))
    (aligned : 0 < f.alignment) : Published ctx f context.request b pk := by
  obtain ⟨events,_,made⟩ := Option.bind_eq_some_iff.mp exec
  obtain ⟨a,g,actual,plan,ran,_,_,rfl⟩ := CommandTrace.produce_iff.mp made
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (planned.symm.trans plan))
  let packet := CommandTrace.packet ctx context b actual
  let r := packet.result.reply
  let opts := optsOf ctx packet
  have cert := BudgetedOutput.certify_run plan ran
  obtain ⟨nodes,steps⟩ : r.nodes ≤ wordMax ∧ r.transitions ≤ wordMax :=
    FrameLimit.projection_counts cert
  have word : reportBytes r ≤ WitnessReplay.allowance ctx.cfg.cap.toNat :=
    QualifiedProcess.report_bound
      (ctx := Observed.configure (QualifiedProcess.allocate ctx q) actual.timed.trace) cert
  have time : Fits128 opts.phases opts.rendering :=
    (Clock.valid_clock _ (Observed.inspect_exact program.pipeline.base.worker ran).2.1).2
  have initial : Fits128 opts.phases 0 := by
    unfold Fits128 MatchJSON.sum at time ⊢
    omega
  intro ev active ns lease
  obtain ⟨event,depth⟩ := OutputStorage.event_bound policy f nodes steps word initial time active
  obtain ⟨count,bytes⟩ := OutputStorage.report_bound (settings ctx) context.request r word
  have owned := OutputStorage.owned_mono policy f count bytes
  have bill := OutputStorage.lease_cost aligned lease
  rw [OutputStorage.bill_append,OutputStorage.report_bill,OutputStorage.event_bill] at bill
  constructor
  · change (ns.map (charged f)).sum ≤
      OutputStorage.owned policy f _ _ + ev.cost policy f b (BudgetedOutput.frameSize ctx b) at bill
    change ev.cost policy f b (BudgetedOutput.frameSize ctx b) ≤
      OutputStorage.extra policy f b (BudgetedOutput.frameSize ctx b) at event
    exact Nat.add_le_add_right (bill.trans (Nat.add_le_add owned event)) _
  · exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right f.frame depth) _) _) _) _

def Walked (pin : Canonical.Capture) (l : Launch) (f : Fees) (q : QueryInput) (b : Prepared)
    (pk : CommandTrace.Packet) : Prop :=
  ∃ (trace : Clock.Trace) (w : RustSearchDriver.Report b.query),
    pk.result.reply = RustNfaBackend.project b.profile w ∧
    pk.clock = trace ∧
    WalkBudget.Covered f q b (env pin l.route).cfg.cap.toNat
      (env pin l.route).cfg.deadline.toNat trace.clock w

theorem evidence (planned : BudgetedOutput.plan (env pin l.route) pg.guarded.image.pipeline policy
    l.route.val.fields.request = some (q,b)) (aligned : 0 < f.alignment) (executed : Ran pg limits l raw pk) :
    Calls pg l q b pk ∧ Walked pin l f q b pk ∧ Explains (PinDelta.authority limits) l.route pk pk.file := by
  obtain ⟨events,_,produced⟩ := Option.bind_eq_some_iff.mp executed
  obtain ⟨x,g,seen,plan,observed,_,fit,rfl⟩ := CommandTrace.produce_iff.mp produced
  cases planned.symm.trans plan
  let c := SourceDelivery.evidence (PinDelta.authority limits) l.route.val
  let packet := CommandTrace.packet (env pin l.route) c b seen
  let ctx := CheckedReceipts.context pin l.route q packet
  have cert := BudgetedOutput.certify_run plan observed
  have ready := BudgetedOutput.ready plan
  obtain ⟨parsed,prepared,_⟩ := QualifiedProcess.prepared ready
  have decoded : CallRoute.decode ctx.pin.mir pg.guarded.image.cli =
      some (CheckedReceipts.normalized pg.actual) := (CheckedReceipts.paired pg).1
  have front : Trust.Frontend.checked pg.guarded.image.pipeline.base.frontend
      ctx.cfg ctx.first l.route.val.fields.request = some (q,b) :=
    (QualifiedProcess.preflight_iff.mp ready).1
  obtain ⟨report,calls⟩ := CallRoute.all_commands (ctx := ctx) (pg := pg.guarded.image)
    decoded cert.front.source rfl front
  have agree := calls.cliCall
  rw [CallRoute.analyze_exact ctx pg.guarded.image decoded] at agree
  have same := Option.some.inj (agree.symm.trans cert.analysis)
  have eq : report = RustNfaBackend.project b.profile seen.timed.worker := by injection same
  rw [eq] at calls
  refine ⟨calls,⟨seen.timed.trace,seen.timed.worker,rfl,rfl,WalkBudget.covered aligned cert.trace⟩,?_⟩
  let s := decisionSource (PinDelta.authority limits) l.route packet q
  have wide : 1 ≤ s.context.policy.wordMax := by
    change 1 ≤ MatchRelG3CliEndpoint.wordMax
    decide
  have bounded : s.context.policy.maxRepeat ≤ s.context.policy.wordMax :=
    MatchRelG3CliEndpoint.unsigned_bound l.route.val.cfg.repeatLimit
  have accepted : Wire.readFile s.context (s.input b) packet.file = some seen.timed.worker :=
    (BudgetedOutput.wire_iff (program := pg.guarded.image.pipeline) (ctx := env pin l.route)
      (context := c) (file := packet.file) observed).mpr ⟨fit,rfl⟩
  let e : Decisions.Session s packet.file := ⟨q,b,seen.timed.worker,wide,bounded,parsed,prepared,accepted⟩
  exact ⟨q,e,rfl,rfl,rfl,Outcome.decided_iff e,Outcome.stop_iff e,Outcome.incompatible e,
    Outcome.prefix_proof e⟩


theorem bounded (price : quote pg l a.fees = some p)
    (ok : permits (env pin l.route) early a l p = true) (executed : Ran pg limits l raw pk) :
    Built (env pin l.route) a.fees l.route.val.fields.request p.input (a.heap - carry early a l) ∧
    Walked pin l a.fees p.input p.graphs pk ∧
    Published (env pin l.route) a.fees l.route.val.fields.request p.graphs pk ∧
    Calls pg l p.input p.graphs pk ∧
    Explains (PinDelta.authority limits) l.route pk pk.file := by
  have aligned := (split ok).1
  have plan := (quote_iff.mp price).1
  obtain ⟨calls,walk,proof⟩ := evidence plan aligned executed
  exact ⟨constructed price ok,walk,published executed plan aligned,calls,proof⟩

end RegexRel.SourceRelation.Checked.MeteredRoute
