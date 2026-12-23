module
public import RegexRel.SourceMatch.Fix04.Route

public import RegexRel.SourceMatch.Trust.MatchRoute

public import RegexRel.SourceMatch.Trust.LexicalRoute
public import RegexRel.SourceMatch.Trust.CompileRoute
public import RegexRel.SourceMatch.Trust.GraphRoute
public import RegexRel.SourceRelation.Checked.KeyRoute

public import RegexRel.SourceRelation.Checked.NativeStorage
public import RegexRel.SourceRelation.Checked.CheckedReceipts
public import RegexRel.SourceRelation.Checked.HeaderRoute
public import RegexRel.SourceMatch.Resource.ParserLifetime

/-! Resource preflight and independent evidence for the printed configuration
route. The budget is computed before inspecting the evidence, report, clock
readings or write receipts. The target observation, service costs, writer,
clap, config services, compiler and allocation contracts remain external.
This reader accepts an evidence file only for a reached analysis. A failed
header write and startup diagnostics use the separate no-file readers. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.BudgetedHeaders

open SourceMatch RelationEvidence
open RouteEnvelope (env erase)
open OutputStorage (Fees)
open NativeStorage (policy)
open HeaderRoute (Launch)
open MatchRelG3CliEndpoint (Format)
open RegexScalarCodec (QueryInput)
open RegexAbsenceCertificate (Prepared)
open SourceMatch.Resource.ParserLifetime (Rates)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

structure Limit where
  fees : Fees
  parser : Rates
  heap : Nat
  stack : Nat

def hold (a : Limit) (l : Launch) :=
  OutputStorage.string policy a.fees l.header.size

def parseBytes (a : Limit) (l : Launch) :=
  a.parser.bytes (SourceMatch.Resource.ParserLifetime.relationFrames l.route.val.cfg.policy
    l.route.val.fields.request)

def permits (a : Limit) (l : Launch) : Bool :=
  decide (hold a l ≤ a.heap ∧ a.heap < 2^63 ∧ 0 < a.parser.frame ∧ parseBytes a l ≤ a.stack)

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin} {a : Limit}
  {target : String} {svc : Startup.Services} {argv : List String}
  {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S}
  {l : Launch} {q : QueryInput} {b : Prepared}
  {limits : Schema.Limits} {io : Emit.Service} {raw : List ClockSites.Reading}
  {file : ByteArray} {claim : Delivery.Seen} {pk : CommandTrace.Packet}

def plan (pg : CheckedReceipts.Program pin) (target : String) (a : Limit)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : Format I S) : Option (Launch × QueryInput × Prepared) := do
  if NativeTarget.admitted target then
    let .ok l ← HeaderRoute.start pg.guarded.image svc argv fs fmt | none
    if permits a l then
      let pair ← OutputStorage.plan (env pin l.route) pg.guarded.image policy a.fees
        l.route.val.fields.request (a.heap - hold a l) a.stack
      return (l,pair)
    else none
  else none

abbrev Starts (pg : CheckedReceipts.Program pin) (svc : Startup.Services)
    (argv : List String) (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) (l : Launch) :=
  HeaderRoute.start pg.guarded.image svc argv fs fmt = some (.ok l)

abbrev Planned (pg : CheckedReceipts.Program pin) (a : Limit) (l : Launch) (q : QueryInput)
    (b : Prepared) :=
  OutputStorage.plan (env pin l.route) pg.guarded.image policy a.fees l.route.val.fields.request
    (a.heap - hold a l) a.stack = some (q,b)

theorem plan_iff :
    plan pg target a svc argv fs fmt = some (l,q,b) ↔
      NativeTarget.admitted target = true ∧ Starts pg svc argv fs fmt l ∧
      permits a l = true ∧ Planned pg a l q b := by
  constructor
  · intro ok
    unfold plan at ok
    split at ok
    · rename_i valid
      obtain ⟨z,start,h⟩ := Option.bind_eq_some_iff.mp ok
      cases z with
      | error => contradiction
      | ok u =>
        dsimp only at h
        split at h
        · rename_i admitted
          obtain ⟨pair,paid,e⟩ := Option.bind_eq_some_iff.mp h
          change some (u,pair) = some (l,q,b) at e
          cases e
          exact ⟨valid,start,admitted,paid⟩
        · contradiction
    · contradiction
  · rintro ⟨valid,start,admitted,paid⟩
    unfold Starts at start
    unfold Planned at paid
    simp only [plan,valid,ite_true,start,Bind.bind,Option.bind_some,admitted,paid,pure]

/-- Exact thresholds of this admission test. They bound its explicit
charges and need not equal a physical peak. -/
def heapNeed (pin : Canonical.Capture) (a : Limit) (l : Launch) (q : QueryInput) (b : Prepared) :=
  hold a l + OutputStorage.heapNeed (env pin l.route) policy a.fees l.route.val.fields.request q b

def stackNeed (a : Limit) (l : Launch) :=
  max (parseBytes a l) (OutputStorage.stackNeed a.fees)

theorem threshold :
    plan pg target a svc argv fs fmt = some (l,q,b) ↔
      NativeTarget.admitted target = true ∧ Starts pg svc argv fs fmt l ∧
      BudgetedOutput.plan (env pin l.route) pg.guarded.image.pipeline policy
        l.route.val.fields.request = some (q,b) ∧
      0 < a.fees.alignment ∧ 0 < a.fees.frame ∧ 0 < a.parser.frame ∧
      heapNeed pin a l q b ≤ a.heap ∧ a.heap < 2^63 ∧
      stackNeed a l ≤ a.stack ∧ a.stack < 2^63 := by
  rw [plan_iff,Planned]
  erw [OutputStorage.plan_iff,OutputStorage.check_iff]
  simp only [permits,decide_eq_true_eq,heapNeed,stackNeed,max_le_iff]
  constructor
  · rintro ⟨admitted,start,⟨_,_,_,_⟩,ready,_,_,_,_,_,_⟩
    exact ⟨admitted,start,ready,by omega,by omega,by omega,by omega,by omega,⟨by omega,by omega⟩,by omega⟩
  · rintro ⟨admitted,start,ready,_,_,_,_,_,⟨_,_⟩,_⟩
    exact ⟨admitted,start,⟨by omega,by omega,by omega,by omega⟩,ready,
      by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem resize (ok : plan pg target a svc argv fs fmt = some (l,q,b)) (heap stack : Nat) :
    plan pg target {a with heap,stack} svc argv fs fmt = some (l,q,b) ↔
      heapNeed pin a l q b ≤ heap ∧ heap < 2^63 ∧ stackNeed a l ≤ stack ∧ stack < 2^63 := by
  obtain ⟨admitted,start,ready,align,frame,rate,_⟩ := threshold.mp ok
  exact ⟨fun other => (threshold.mp other).2.2.2.2.2.2,
    fun fits => threshold.mpr ⟨admitted,start,ready,align,frame,rate,fits⟩⟩

theorem permitted (ok : permits a l = true) :
    hold a l ≤ a.heap ∧ a.heap < 2^63 ∧ 0 < a.parser.frame ∧ parseBytes a l ≤ a.stack :=
  of_decide_eq_true ok

def allowance (pin : Canonical.Capture) (l : Launch) (q : QueryInput) (b : Prepared) :=
  BudgetedOutput.budget (env pin l.route) policy l.route.val.fields.request q b

theorem parser (ok : permits a l = true) (planned : Planned pg a l q b) :
    SourceMatch.Resource.ParserLifetime.prepareRelation a.parser l.route.val.cfg
      (FrontendStorage.reserve q) l.route.val.fields.request (allowance pin l q b) a.stack = some q := by
  have ready := BudgetedOutput.ready (OutputStorage.plan_iff.mp planned).1
  have allowed := (QualifiedProcess.preflight_iff.mp ready).2
  exact SourceMatch.Resource.ParserLifetime.prepare_relation_iff.mpr
    ⟨(permitted ok).2.2.2,(QualifiedProcess.prepared ready).1,
      ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp allowed).1).1⟩

theorem retained (ok : permits a l = true) (planned : Planned pg a l q b) :
    hold a l + allowance pin l q b ≤ a.heap ∧ a.heap + a.stack < 2^64 := by
  obtain ⟨_,_,room,_,_,stack⟩ := (OutputStorage.check_iff ..).mp (OutputStorage.plan_iff.mp planned).2
  have base := permitted ok
  have le : allowance pin l q b ≤ OutputStorage.prior a.fees (allowance pin l q b) :=
    Nat.le_mul_of_pos_right _ (by omega)
  unfold OutputStorage.heapNeed at room
  unfold allowance at *
  omega

theorem header_charge (planned : Planned pg a l q b) {n : Nat}
    (history : NativeTarget.History l.header.size n) :
    OutputStorage.charged a.fees n ≤ hold a l := by
  have pos := ((OutputStorage.check_iff ..).mp (OutputStorage.plan_iff.mp planned).2).1
  apply ((OutputStorage.round_bounds _ pos n).2).trans
  unfold hold OutputStorage.string OutputStorage.block
  rw [Nat.one_mul]
  have le := history.fits
  change n + _ ≤ 128 + 2 * l.header.size + _
  unfold NativeTarget.capacity at le
  omega

theorem available (ok : permits a l = true) (planned : Planned pg a l q b) :
    hold a l + FrontendStorage.retained (FrontendStorage.reserve q) q +
      SearchStorage.peak policy b.query l.route.val.cfg.cap.toNat ≤ a.heap := by
  have ready := BudgetedOutput.ready (OutputStorage.plan_iff.mp planned).1
  have allowed := (QualifiedProcess.preflight_iff.mp ready).2
  obtain ⟨pair,checked⟩ := (Bool.and_eq_true _ _).mp allowed
  have retainedLe : FrontendStorage.retained (FrontendStorage.reserve q) q ≤ allowance pin l q b :=
    of_decide_eq_true ((Bool.and_eq_true _ _).mp pair).2
  have room : SearchStorage.peak policy b.query l.route.val.cfg.cap.toNat ≤
      allowance pin l q b - FrontendStorage.retained (FrontendStorage.reserve q) q :=
    ((SearchStorage.check_iff ..).mp checked).2.2.2
  have total := (retained ok planned).1
  omega

theorem step (ok : permits a l = true) (planned : Planned pg a l q b)
    {before : RustSearchInit.State b.query} {source : RustSearchMachine.Key b.query}
    {sets : SearchStorage.Sets}
    (ready : RustSearchExpand.Ready b.profile l.route.val.cfg.cap.toNat before)
    (valid : RustSearchMachine.Valid b.query source)
    (read : RustSearchExpand.outgoing b.query source = some sets) :
    NativeStorage.Bounded l.route.val.cfg.cap.toNat before.store sets
      (a.heap - hold a l - FrontendStorage.retained (FrontendStorage.reserve q) q) := by
  apply NativeStorage.checked_step ready valid read
  have total := available ok planned
  omega

/-- The executable side follows only the bounded reader, never the worker. -/
def check (pg : CheckedReceipts.Program pin) (target : String) (a : Limit) (limits : Schema.Limits)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : Format I S) (io : Emit.Service) (raw : List ClockSites.Reading)
    (file : ByteArray) (claim : Delivery.Seen) : Bool :=
  match plan pg target a svc argv fs fmt with
  | none => false
  | some (l,_,_) => (io .header l.header).fault.isNone &&
      HeaderRoute.check pg.guarded policy limits svc argv fs fmt io raw (some file) claim

def issued (pin : Canonical.Capture) (l : Launch) (pk : CommandTrace.Packet) (io : Emit.Service) :=
  HeaderRoute.continued io l (GuardedProcess.packet pin l.route (erase pk) io)

abbrev Ran (pg : CheckedReceipts.Program pin) (limits : Schema.Limits) (l : Launch)
    (raw : List ClockSites.Reading) (pk : CommandTrace.Packet) :=
  CommandTrace.run (env pin l.route) pg.guarded.image policy
    (SourceDelivery.evidence (PinDelta.authority limits) l.route.val) raw = some pk

theorem check_iff :
    check pg target a limits svc argv fs fmt io raw file claim = true ↔
    ∃ l q b pk, plan pg target a svc argv fs fmt = some (l,q,b) ∧
      (io .header l.header).fault = none ∧ Ran pg limits l raw pk ∧
      file = pk.file ∧ Delivery.seen (issued pin l pk io).trace = claim := by
  constructor
  · intro ok
    unfold check at ok
    cases start : plan pg target a svc argv fs fmt with
    | none => simp [start] at ok
    | some pair =>
      obtain ⟨l,q,b⟩ := pair
      rw [start] at ok
      obtain ⟨fault,accept⟩ := (Bool.and_eq_true _ _).mp ok
      have good := Option.isNone_iff_eq_none.mp fault
      obtain ⟨d,made,bytes,seen⟩ :=
        (HeaderRoute.checked_continuation (plan_iff.mp start).2.1 good).mp accept
      obtain ⟨pk,ran,rfl⟩ := RouteEnvelope.produce_iff.mp made
      exact ⟨l,q,b,pk,rfl,good,ran,Option.some.inj bytes,seen⟩
  · rintro ⟨l,q,b,pk,start,good,ran,bytes,seen⟩
    unfold check
    rw [start]
    exact (Bool.and_eq_true _ _).mpr ⟨Option.isNone_iff_eq_none.mpr good,
      (HeaderRoute.checked_continuation (plan_iff.mp start).2.1 good).mpr
        ⟨erase pk,RouteEnvelope.produce_iff.mpr ⟨pk,ran,rfl⟩,congrArg some bytes,seen⟩⟩

theorem unique {other : ByteArray} {second : Delivery.Seen}
    (x : check pg target a limits svc argv fs fmt io raw file claim = true)
    (y : check pg target a limits svc argv fs fmt io raw other second = true) :
    file = other ∧ claim = second := by
  obtain ⟨_,_,_,_,first,_,r,one,c⟩ := check_iff.mp x
  obtain ⟨_,_,_,_,next,_,s,two,d⟩ := check_iff.mp y
  cases first.symm.trans next
  cases r.symm.trans s
  exact ⟨one.trans two.symm,c.symm.trans d⟩

abbrev Calls (pg : CheckedReceipts.Program pin) (l : Launch) (q : QueryInput) (b : Prepared)
    (pk : CommandTrace.Packet) :=
  let ctx := CheckedReceipts.context pin l.route q pk
  let x := l.route.val.fields.request
  CallRoute.Qualified ctx pg.guarded.image (CheckedReceipts.normalized pg.actual) x q b pk.result.reply
    (RelationModel.Request.holds ctx.cfg.policy x)

/-- Both proofs use the report read from exactly the same bounded prefix.
In particular, the decoded file does not supply either parsed operand. -/
theorem evidence (planned : Planned pg a l q b) (executed : Ran pg limits l raw pk) :
    Calls pg l q b pk ∧ Explains (PinDelta.authority limits) l.route pk pk.file := by
  obtain ⟨events,_,produced⟩ := Option.bind_eq_some_iff.mp executed
  obtain ⟨x,g,seen,plan,observed,_,fit,rfl⟩ := CommandTrace.produce_iff.mp produced
  cases (OutputStorage.plan_iff.mp planned).1.symm.trans plan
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
  refine ⟨calls,?_⟩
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

def output (pin : Canonical.Capture) (l : Launch) (pk : CommandTrace.Packet) (io : Emit.Service) :=
  let d := erase pk
  let opts := (GuardedProcess.config pin l.route d).options
  let body := GuardedProcess.render pin l.route d
  Delivery.prepend ((io .header l.header).bytes l.header)
    (Delivery.commit true (Publication.code opts d.reply) body (io (Emit.body opts.json) body))

/-- For an untrusted file, service observations and a claimed process trace,
the exact producer run is a logical consequence of acceptance. This includes
returned short writes and a possible abort on the second write. -/
theorem complete :
    check pg target a limits svc argv fs fmt io raw file claim = true ↔
    ∃ l q b pk,
      NativeTarget.admitted target = true ∧ Starts pg svc argv fs fmt l ∧
      permits a l = true ∧ Planned pg a l q b ∧ (io .header l.header).fault = none ∧
      Ran pg limits l raw pk ∧ file = pk.file ∧
      SourceMatch.Resource.ParserLifetime.prepareRelation a.parser l.route.val.cfg
        (FrontendStorage.reserve q) l.route.val.fields.request (allowance pin l q b) a.stack = some q ∧
      OutputStorage.Covered (env pin l.route) policy a.fees l.route.val.fields.request q b
        (a.heap - hold a l) a.stack pk ∧
      hold a l + FrontendStorage.retained (FrontendStorage.reserve q) q +
        SearchStorage.peak policy b.query l.route.val.cfg.cap.toNat ≤ a.heap ∧
      a.heap + a.stack < 2^64 ∧
      Calls pg l q b pk ∧ Explains (PinDelta.authority limits) l.route pk file ∧
      GuardedProcess.Formats pin l.route (erase pk) (GuardedProcess.proposal pin l.route (erase pk)) ∧
      HeaderRoute.run pg.guarded policy limits svc argv fs fmt io raw = some (issued pin l pk io) ∧
      raw = ClockSites.readings pk.clock ∧ claim = output pin l pk io := by
  rw [check_iff]
  constructor
  · rintro ⟨l,q,b,pk,paid,good,ran,rfl,seen⟩
    obtain ⟨bound,start,allowed,planned⟩ := plan_iff.mp paid
    obtain ⟨calls,explained⟩ := evidence planned ran
    have draft : HeaderRoute.draft pg.guarded policy limits l raw = some (erase pk) :=
      RouteEnvelope.produce_iff.mpr ⟨pk,ran,rfl⟩
    exact ⟨l,q,b,pk,bound,start,allowed,planned,good,ran,rfl,parser allowed planned,
      OutputStorage.preflight ran planned,available allowed planned,(retained allowed planned).2,
      calls,explained,GuardedProcess.formats pg.guarded l.route (erase pk),
      (HeaderRoute.run_continued start good).mpr ⟨_,draft,rfl⟩,
      (CommandTrace.clock_exact ran).1,
      seen.symm.trans (HeaderRoute.two_writes pg.guarded l (erase pk) io good).2⟩
  · rintro ⟨l,q,b,pk,bound,start,allowed,planned,good,ran,bytes,_,_,_,_,_,_,_,_,_,seen⟩
    exact ⟨l,q,b,pk,plan_iff.mpr ⟨bound,start,allowed,planned⟩,good,ran,bytes,
      (HeaderRoute.two_writes pg.guarded l (erase pk) io good).2.trans seen.symm⟩


/-! Source-side replacement for accepted receipts. The functions below can
also be executed directly. A verifier needs only the decoders and the
bounded reader, never the replacement worker itself. -/
namespace Substitution

open SourceMatch.Trust
open RustNfaArena (Resources checkNfa checkNfa_iff)
open MatchRelG3RawNfa (NativeConfig)

structure Slice (mir : String) where
  lex : LexicalRoute.Image mir
  compiler : CompileRoute.Program
  decoded : CompileRoute.decode mir = some compiler
  keys : KeyRoute.Program
  methods : KeyRoute.decode mir = some keys

def load (mir : String) : Option (Slice mir) := do
  let lex ← LexicalRoute.decode mir
  match h : CompileRoute.decode mir with
  | none => none
  | some comp =>
    match k : KeyRoute.decode mir with
    | none => none
    | some keys => some ⟨lex,comp,h,keys,k⟩

variable {mir : String}

def parserImage (s : Slice mir) (p : Pipeline.Program mir) : LexicalRoute.Image mir :=
  ⟨p.parser,s.lex.program,s.lex.extracted,s.lex.expected,s.lex.bound⟩

def operand (s : Slice mir) (p : Pipeline.Program mir) (rs : Resources) (expr : RustAstAdapter.Expr) :
    Option RustNfaBackend.Compiled :=
  if RustPublicInput.checkDirectAst rs expr = true ∧ RustNfaCompile.BuildEnvelope rs [] expr then do
    let graph ← CompileRoute.fromExpr s.compiler p.base.frontend.compiler rs expr
    if ok : checkNfa rs graph = true then
      let proof := (checkNfa_iff rs graph).mp ok
      some ⟨graph,⟨rs,rs.stateSlots,proof,proof.stateSlots⟩⟩
    else none
  else none

theorem operand_exact (s : Slice mir) (p : Pipeline.Program mir) (rs : Resources) (expr : RustAstAdapter.Expr) :
    operand s p rs expr = Frontend.operand p.base.frontend rs expr := by
  unfold operand Frontend.operand
  rw [CompileRoute.from_expr_exact s.decoded p.base.frontend.compiled]

def build (s : Slice mir) (p : Pipeline.Program mir) (rs : Resources) : QueryInput → Option Prepared
  | .single a => do
    let g ← operand s p rs a.ast
    pure ⟨.single g.nfa,g.side⟩
  | .paired k a b => do
    let g ← operand s p rs a.ast
    let h ← operand s p rs b.ast
    pure ⟨.product k g.nfa h.nfa,(g.side,h.side)⟩

theorem build_exact (s : Slice mir) (p : Pipeline.Program mir) (rs : Resources) (x : QueryInput) :
    build s p rs x = Frontend.build p.base.frontend rs x := by
  cases x <;> simp only [build,Frontend.build,operand_exact]

def prepare (s : Slice mir) (p : Pipeline.Program mir) (cfg : NativeConfig) (rs : Resources)
    (x : RelationModel.Request) : Option (QueryInput × Prepared) := do
  let .ok q ← LexicalRoute.read (parserImage s p) cfg x | none
  let b ← build s p rs q
  if Resource.prepareCheck cfg.cap.toNat b then some (q,b) else none

theorem prepare_exact (s : Slice mir) (p : Pipeline.Program mir) (cfg : NativeConfig) (rs : Resources)
    (x : RelationModel.Request) :
    prepare s p cfg rs x = Frontend.checked p.base.frontend cfg rs x := by
  unfold prepare Frontend.checked
  rw [LexicalRoute.read_exact,ClassEscape.read_exact _ _ _ _ (show
    (parserImage s p).parser.base = p.base.frontend.grammar from p.same)]
  simp only [build_exact]
  rfl

theorem planned (s : Slice pin.mir) (ready : Planned pg a l q b) :
    prepare s pg.guarded.image.pipeline l.route.val.cfg (FrontendStorage.reserve q)
      l.route.val.fields.request = some (q,b) := by
  rw [prepare_exact]
  exact (QualifiedProcess.preflight_iff.mp (BudgetedOutput.ready
    (OutputStorage.plan_iff.mp ready).1)).1

variable {σ : Type} [BEq σ]

def finish (ctx : Canonical.Context) (s : Slice ctx.pin.mir) (p : Pipeline.Program ctx.pin.mir)
    (digest : KeyRoute.Feed → σ) (b : Prepared) : Option AnalysisReturn := do
  let found ← KeyRoute.workers s.keys p digest b.query b.profile ctx.cfg.cap.toNat
    ctx.cfg.deadline.toNat ctx.clock
  let checked ← WitnessReplay.validateRun p.validator b ctx.cfg.cap.toNat found
  pure (match checked with
    | .ok report => .success report
    | .error text => .invalidWitness text)

def analyze (ctx : Canonical.Context) (s : Slice ctx.pin.mir) (p : Pipeline.Program ctx.pin.mir)
    (digest : KeyRoute.Feed → σ) (x : RelationModel.Request) : Option AnalysisReturn := do
  let selector ← SourceBridgeSelector.decode SourceMatch.Fix04.runner
  let route ← selector.resolve ctx.route
  if route ≠ canonical then none else
    match ← LexicalRoute.read (parserImage s p) ctx.cfg x with
    | .error error => return .frontend error
    | .ok query =>
      let b ← build s p ctx.first query
      if Resource.prepareCheck ctx.cfg.cap.toNat b then finish ctx s p digest b else none

variable [LawfulBEq σ]

theorem finish_exact (ctx : Canonical.Context) (s : Slice ctx.pin.mir)
    (p : Pipeline.Program ctx.pin.mir) (digest : KeyRoute.Feed → σ) (b : Prepared) :
    finish ctx s p digest b = Pipeline.finish ctx p b := by
  unfold finish Pipeline.finish
  rw [KeyRoute.workers_agree s.methods]
  rfl

theorem analyze_exact (ctx : Canonical.Context) (s : Slice ctx.pin.mir)
    (p : Pipeline.Program ctx.pin.mir) (digest : KeyRoute.Feed → σ) (x : RelationModel.Request) :
    analyze ctx s p digest x = Pipeline.analyze ctx p x := by
  simp only [analyze,Pipeline.analyze,Pipeline.guarded,LexicalRoute.read_exact,build_exact,finish_exact]
  rfl

theorem projected (s : Slice pin.mir) (digest : KeyRoute.Feed → σ)
    (calls : Calls pg l q b pk) :
    analyze (CheckedReceipts.context pin l.route q pk) s pg.guarded.image.pipeline digest
      l.route.val.fields.request = some (.success pk.result.reply) := by
  let ctx := CheckedReceipts.context pin l.route q pk
  have eq := CallRoute.analyze_exact ctx pg.guarded.image (CheckedReceipts.paired pg).1 l.route.val.fields.request
  exact (analyze_exact ctx s pg.guarded.image.pipeline digest _).trans (eq.symm.trans calls.cliCall)

/-- The same file and trace imply the same report even if all key hashes
collide. A normal-return digest service must respect its equality tests. -/
theorem accepted (s : Slice pin.mir) (digest : KeyRoute.Feed → σ)
    (ok : check pg target a limits svc argv fs fmt io raw file claim = true) :
    ∃ l q b pk, plan pg target a svc argv fs fmt = some (l,q,b) ∧
      prepare s pg.guarded.image.pipeline l.route.val.cfg (FrontendStorage.reserve q)
        l.route.val.fields.request = some (q,b) ∧
      analyze (CheckedReceipts.context pin l.route q pk) s pg.guarded.image.pipeline digest
        l.route.val.fields.request = some (.success pk.result.reply) ∧
      Calls pg l q b pk ∧ Explains (PinDelta.authority limits) l.route pk file ∧
      file = pk.file ∧ raw = ClockSites.readings pk.clock ∧ claim = output pin l pk io := by
  obtain ⟨l,q,b,pk,ready,good,ran,rfl,seen⟩ := check_iff.mp ok
  have paid := (plan_iff.mp ready).2.2.2
  obtain ⟨calls,proof⟩ := evidence paid ran
  exact ⟨l,q,b,pk,ready,planned s paid,projected s digest calls,calls,proof,rfl,
    (CommandTrace.clock_exact ran).1,seen.symm.trans (HeaderRoute.two_writes pg.guarded l (erase pk) io good).2⟩

end Substitution


/-! The non-printing route retains no configuration string. Reuse the
same target policy, parser rates and substituted analyzer. Here the
ordinary process receipt requires a complete body write. -/
namespace Ordinary

def parseCost (a : Limit) (r : SourceDelivery.Launch) :=
  a.parser.bytes (SourceMatch.Resource.ParserLifetime.relationFrames r.val.cfg.policy
    r.val.fields.request)

def check (pg : CheckedReceipts.Program pin) (target : String) (a : Limit) (limits : Schema.Limits)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (io : Emit.Service) (raw : List ClockSites.Reading) (file : ByteArray)
    (out : MatchCLI.Process) : Bool :=
  match CheckedReceipts.plan pg policy a.fees a.heap a.stack svc argv fs with
  | none => false
  | some (r,_,_) => NativeTarget.admitted target &&
      decide (0 < a.parser.frame ∧ parseCost a r ≤ a.stack) &&
      GuardedProcess.check pg.guarded policy limits svc argv fs io raw file out

variable {out : MatchCLI.Process}

theorem checked :
    check pg target a limits svc argv fs io raw file out = true ↔
      ∃ r q b, CheckedReceipts.plan pg policy a.fees a.heap a.stack svc argv fs = some (r,q,b) ∧
        NativeTarget.admitted target = true ∧ 0 < a.parser.frame ∧ parseCost a r ≤ a.stack ∧
        GuardedProcess.check pg.guarded policy limits svc argv fs io raw file out = true := by
  constructor
  · intro h
    unfold check at h
    cases e : CheckedReceipts.plan pg policy a.fees a.heap a.stack svc argv fs with
    | none => simp [e] at h
    | some triple =>
      obtain ⟨r,q,b⟩ := triple
      rw [e] at h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      exact ⟨r,q,b,rfl,h.1.1,h.1.2.1,h.1.2.2,h.2⟩
  · rintro ⟨r,q,b,made,bound,frame,room,delivered⟩
    simp [check,made,bound,frame,room,delivered]

theorem complete {σ : Type} [BEq σ] [LawfulBEq σ] (s : Substitution.Slice pin.mir)
    (digest : KeyRoute.Feed → σ) (clap : HeaderRoute.Clap svc argv) (fmt : Format I S) :
    check pg target a limits svc argv fs io raw file out = true ↔
    ∃ r q b pk, NativeTarget.admitted target = true ∧ 0 < a.parser.frame ∧
      parseCost a r ≤ a.stack ∧
      CheckedReceipts.Agrees pg policy a.fees a.heap a.stack limits svc argv fs io raw file out r q b pk ∧
      SourceMatch.Resource.ParserLifetime.prepareRelation a.parser r.val.cfg
        (FrontendStorage.reserve q) r.val.fields.request
        (BudgetedOutput.budget (env pin r) policy r.val.fields.request q b) a.stack = some q ∧
      Substitution.prepare s pg.guarded.image.pipeline r.val.cfg (FrontendStorage.reserve q)
        r.val.fields.request = some (q,b) ∧
      Substitution.analyze (CheckedReceipts.context pin r q pk) s pg.guarded.image.pipeline digest
        r.val.fields.request = some (.success pk.result.reply) := by
  constructor
  · intro accepted
    obtain ⟨r,q,b,plan,bound,frame,room,delivered⟩ := checked.mp accepted
    obtain ⟨other,z,g,pk,account⟩ := (CheckedReceipts.complete clap fmt).mp
      (CheckedReceipts.check_iff.mpr ⟨⟨r,q,b,plan⟩,delivered⟩)
    have same := plan.symm.trans account.1
    cases same
    have planned := (CheckedReceipts.plan_iff.mp plan).2
    have ready := BudgetedOutput.ready (OutputStorage.plan_iff.mp planned).1
    obtain ⟨front,ok⟩ := QualifiedProcess.preflight_iff.mp ready
    have guard := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).1).1
    refine ⟨r,q,b,pk,bound,frame,room,account,
      SourceMatch.Resource.ParserLifetime.prepare_relation_iff.mpr
        ⟨room,(QualifiedProcess.prepared ready).1,guard⟩,?_,?_⟩
    · rw [Substitution.prepare_exact]
      exact front
    · exact Substitution.projected (pg := pg) (l := ⟨r,ByteArray.empty⟩) (q := q) (b := b) (pk := pk)
        s digest account.2.2.2.1
  · rintro ⟨r,q,b,pk,bound,frame,room,account,_⟩
    have accept := (CheckedReceipts.complete clap fmt).mpr ⟨r,q,b,pk,account⟩
    exact checked.mpr ⟨r,q,b,account.1,bound,frame,room,(CheckedReceipts.check_iff.mp accept).2⟩

end Ordinary

end RegexRel.SourceRelation.Checked.BudgetedHeaders

/-! Run the captured Match analyzer using the lexical, label ownership and
graph callback projections over its own captured library image. Startup,
worker advance and validator replay use the same graph service. -/



namespace RegexRel.SourceMatch.Trust.SharedRoute

open MatchRelG3Analyze (captured contract)
open MatchRelG3ApiEntry (defaultBackend)
open MatchRelG3Lift (Wire checked)
open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Nfa Resources NfaWF)
open RustPublicParsedMatch (sourceWord)
open RustParserAnchors (eraseAnchors)

structure Certificate (files : PublicPin.Files) where
  outer : MatchRoute.Certificate files
  lexical : LexicalRoute.Image outer.core.exec.base.report.text
  compiler : CompileRoute.Program
  compiled : CompileRoute.decode outer.core.exec.base.report.text = some compiler
  graph : GraphRoute.Certificate outer.core.exec.base.report.text

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  let outer ← MatchRoute.certify files
  let image := outer.core.exec.base.report.text
  let lexical ← LexicalRoute.decode image
  let graph ← GraphRoute.decode image
  match compiled : CompileRoute.decode image with
  | none => none
  | some compiler => return ⟨outer, lexical, compiler, compiled, graph⟩

variable {files : PublicPin.Files}

theorem same_capture (c : Certificate files) :
    String.fromUTF8? files.nfa.mir = some c.outer.core.exec.base.report.text :=
  c.outer.core.exec.base.report.captured

def prepare (c : Certificate files) (rs : Resources) (cfg : NativeConfig) (pattern : String) :
    Option MatchPipeline.Prepared := do
  match ← LexicalRoute.parse c.lexical cfg pattern with
  | .error diagnostic => return .error diagnostic
  | .ok tree =>
    let graph ← CompileRoute.fromExpr c.compiler c.outer.core.exec.base.compiler rs
      (eraseAnchors tree.expr)
    return .ok (tree, graph)

theorem prepare_exact (c : Certificate files) (rs : Resources) (cfg : NativeConfig)
    (pattern : String) :
    prepare c rs cfg pattern = Frontend.Match.prepare c.outer.core rs cfg pattern := by
  simp only [prepare, Frontend.Match.prepare, LexicalRoute.substitute, ClassEscape.substitute,
    RecursiveParser.parse, RecursiveParser.substitute,
    CompileRoute.from_expr_exact c.compiled c.outer.core.exec.base.compilerDecoded]
  rfl

theorem compiled_valid {mir : String} {p : CompileRoute.Program} {c : Compiler.Program}
    (ok : CompileRoute.decode mir = some p) (compiler : Compiler.decode mir = some c)
    {rs : Resources} {expr : RustAstAdapter.Expr} {g : Nfa}
    (ran : CompileRoute.fromExpr p c rs expr = some g) : NfaWF rs g := by
  rw [CompileRoute.from_expr_exact ok compiler, Compiler.from_expr_exact compiler] at ran
  have built : RustNfaCompile.build (RustNfaCompile.plan rs.wordMax expr).depth rs [] expr =
      some g := ran
  obtain ⟨admitted, _, _, room⟩ := RustNfaCompile.build_requirements built
  obtain ⟨expected, exactGraph, valid, _, _, _⟩ :=
    RustNfaCompile.from_expr_contract rs expr admitted room
  have same := Option.some.inj (exactGraph.symm.trans ran)
  subst g
  exact valid

theorem prepared_valid (c : Certificate files) (rs : Resources) (cfg : NativeConfig)
    (pattern : String) {tree : RustParserRecursive.Parsed} {g : Nfa}
    (ok : prepare c rs cfg pattern = some (.ok (tree,g))) : NfaWF rs g := by
  unfold prepare at ok
  obtain ⟨parsed, _, returned⟩ := Option.bind_eq_some_iff.mp ok
  cases parsed with
  | error => cases returned
  | ok parsed =>
    obtain ⟨built, ran, same⟩ := Option.bind_eq_some_iff.mp returned
    cases same
    exact compiled_valid c.compiled c.outer.core.exec.base.compilerDecoded ran

def consume (result : Option MatchPipeline.Prepared) (next : Nfa → Option MatchPipeline.Analyzed) :
    Option MatchPipeline.Analyzed := do
  match ← result with
  | .error diagnostic => return .error diagnostic
  | .ok (_, graph) => next graph

theorem consume_congr (result : Option MatchPipeline.Prepared)
    (f g : Nfa → Option MatchPipeline.Analyzed)
    (agreement : ∀ tree graph, result = some (.ok (tree,graph)) → f graph = g graph) :
    consume result f = consume result g := by
  cases result with
  | none => rfl
  | some result =>
    cases result with
    | error => rfl
    | ok pair =>
      rcases pair with ⟨tree,graph⟩
      exact agreement tree graph rfl

def analyze (c : Certificate files) (rs : Resources) (time : Public.Time) (cfg : NativeConfig)
    (pattern input : String) : Option MatchPipeline.Analyzed :=
  consume (prepare c rs cfg pattern) fun graph =>
    MatchExecution.analyzePrepared c.outer.core.exec (GraphRoute.methods c.graph) rs time cfg graph input

theorem baseline (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) :
    consume (Frontend.Match.prepare c.outer.core rs cfg pattern) (fun graph =>
      MatchExecution.analyzePrepared c.outer.core.exec c.outer.core.exec.base.link rs time cfg graph input) =
      Frontend.Match.analyze c.outer.core rs time cfg pattern input := by
  rw [Frontend.Match.analyze, Frontend.Match.methods_exact c.outer.core]
  rfl

/-- The guarded compiler supplies graph well-formedness on its successful arm. -/
theorem analyze_exact (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) (width : (sourceWord input).length < 2^64) :
    analyze c rs time cfg pattern input = Frontend.Match.analyze c.outer.core rs time cfg pattern input := by
  let f := fun graph => MatchExecution.analyzePrepared c.outer.core.exec (GraphRoute.methods c.graph)
    rs time cfg graph input
  let g := fun graph => MatchExecution.analyzePrepared c.outer.core.exec c.outer.core.exec.base.link
    rs time cfg graph input
  have same : ∀ tree graph, prepare c rs cfg pattern = some (.ok (tree,graph)) → f graph = g graph := by
    intro tree graph returned
    have valid := prepared_valid c rs cfg pattern returned
    exact GraphRoute.prepared_agrees c.outer.core.exec c.graph rs time cfg graph input
      valid valid.stateSlots width
  exact (consume_congr (prepare c rs cfg pattern) f g same).trans
    ((congrArg (fun result => consume result g) (prepare_exact c rs cfg pattern)).trans
      (baseline c rs time cfg pattern input))

def replay (c : Certificate files) (rs : Resources) (time : Public.Time)
    (graph : Nfa) (input : String) (draft : MatchReport.Record) :
    Option (MatchReport.Record × Except MatchRelA4ValidateDecode.Error Unit) :=
  let report := c.outer.core.exec.base.report
  (decodedValidation report.report
    (replayFromMatches report.validator (GraphRoute.methods c.graph) rs.stateSlots)
    (reportServicesFromTimings report.timings MatchRelG3Diagnostic.debugString
      (MatchSource.millis time.validationNs))
    (MatchRelA4ValidateRefine.ofRecord draft) graph input).map
      (fun (updated,status) => (MatchRelA4ValidateRefine.toRecord updated,status))

def dispatch (c : Certificate files) (rs : Resources) (time : Public.Time) (cfg : NativeConfig)
    (graph : Nfa) (input : String) :=
  MatchExecution.execute c.outer.core.exec.program (Seen.calls Public.collisions)
    (GraphRoute.methods c.graph) (Public.invocation rs time.worker cfg graph input)

def services (c : Certificate files) (rs : Resources) (time : Public.Time)
    (pattern input : String) : MatchRoute.Service :=
  { MatchRoute.services c.outer.core c.outer.machine rs time pattern input with
    parse := fun pat cfg => LexicalRoute.parse c.lexical cfg pat
    compile := fun tree => CompileRoute.fromExpr c.compiler c.outer.core.exec.base.compiler rs
      (eraseAnchors tree.expr)
    dispatch := fun backend _ graph s cfg =>
      if backend = defaultBackend then (dispatch c rs time cfg graph s).toOption.map (·.live.report)
      else none
    validate := fun report graph s => match report with
      | .inl draft => (replay c rs time graph s draft).map checked
      | .inr _ => none }

def execute (c : Certificate files) (rs : Resources) (time : Public.Time) (cfg : NativeConfig)
    (pattern input : String) : Wire :=
  MatchRelG3Analyze.run c.outer.machine.entry (services c rs time pattern input)
    ⟨pattern,input,cfg,defaultBackend⟩

def run (files : PublicPin.Files) (rs : Resources) (time : Public.Time) (cfg : NativeConfig)
    (pattern input : String) : Wire := do
  execute (← certify files) rs time cfg pattern input

theorem report_path (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (graph : Nfa) (input : String) (backend : MatchRelC3Timed.BackendResult) :
    (MatchRoute.draft c.outer.machine cfg graph input backend time.measured.parsingMs
      time.measured.buildMs).bind (replay c rs time graph input) =
    MatchExecution.validate c.outer.core.exec (GraphRoute.methods c.graph) cfg time.measured
      (Public.invocation rs time.worker cfg graph input) backend := by
  rw [MatchRoute.exact_program c.outer]
  rfl

/-- Interpret the full analyzer with all three replacements, including the
typed early return and the worker's record passed to validation. -/
theorem execute_eq (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) :
    execute c rs time cfg pattern input =
      (analyze c rs time cfg pattern input).bind (MatchRoute.finish time cfg pattern input) := by
  rw [execute, show c.outer.machine.entry = captured from
    congrArg MatchRoute.Program.entry (MatchRoute.exact_program c.outer),
    MatchRelG3Analyze.captured_analyzer_refines]
  simp only [contract, services, MatchRoute.services, ite_true, analyze, consume, prepare,
    Option.bind_eq_bind, Option.bind_assoc, Option.bind_map, Function.comp_def]
  apply congrArg (Option.bind _)
  funext parsed
  cases parsed with
  | error e =>
    simp only [Option.bind_some, pure, MatchRoute.finish, decide_eq_true_eq, MatchRoute.reject_path]
    rfl
  | ok tree =>
    simp only [pure, Option.bind_assoc, Option.bind_some]
    apply congrArg (Option.bind _)
    funext graph
    simp only [MatchExecution.analyzePrepared, Option.bind_eq_bind, Option.bind_assoc]
    apply congrArg (Option.bind _)
    funext out
    rw [← report_path]
    simp only [Option.map_bind, Option.bind_assoc, Function.comp_def, Option.bind_map]
    apply congrArg (Option.bind _)
    funext record
    apply congrArg (Option.bind _)
    funext result
    rcases result with ⟨record,(_|⟨⟩)⟩ <;> rfl

theorem execute_agrees (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) (width : (sourceWord input).length < 2^64) :
    execute c rs time cfg pattern input = MatchRoute.execute c.outer rs time cfg pattern input := by
  rw [execute_eq, analyze_exact c rs time cfg pattern input width, MatchRoute.execute_eq]

theorem early (c : Certificate files) (rs : Resources) (time : Public.Time) (cfg : NativeConfig)
    (pattern input : String) (size : pattern.utf8ByteSize < 2^64)
    {diagnostic : MatchRelA4Unsupported.FrontendError}
    (failed : Parse.run cfg pattern = .error diagnostic) :
    execute c rs time cfg pattern input = MatchRoute.finish time cfg pattern input (.error diagnostic) := by
  rw [execute_eq, analyze]
  simp [consume, prepare, LexicalRoute.parse_exact c.lexical cfg pattern size, failed, Bind.bind, Option.bind]

theorem unavailable (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String)
    (refused : prepare c rs cfg pattern = none) :
    execute c rs time cfg pattern input = none := by
  simp [execute_eq, analyze, consume, refused]

variable {rs : Resources} {time : Public.Time} {cfg : NativeConfig} {pattern input : String}

theorem public_eq (c : Certificate files) (domain : Public.Domain rs time cfg pattern input) :
    execute c rs time cfg pattern input = Public.analyze files rs time cfg pattern input := by
  rw [execute_agrees c rs time cfg pattern input domain.scalarWidth, MatchRoute.public_eq c.outer domain]

theorem complete (c : Certificate files) (domain : Public.Domain rs time cfg pattern input) :
    Public.Result files.nfa rs time cfg pattern input (execute c rs time cfg pattern input) := by
  rw [public_eq c domain]
  exact analyze_match_source_complete c.outer.core.exec.base.report.pinned domain

theorem run_complete (admitted : (certify files).isSome)
    (domain : Public.Domain rs time cfg pattern input) :
    Public.Result files.nfa rs time cfg pattern input (run files rs time cfg pattern input) := by
  obtain ⟨c, accepted⟩ := Option.isSome_iff_exists.mp admitted
  rw [run, accepted]
  exact complete c domain

end RegexRel.SourceMatch.Trust.SharedRoute
