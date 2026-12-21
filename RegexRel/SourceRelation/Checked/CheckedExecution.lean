module

public import RegexRel.SourceMatch.Trust.EscapeRoute
public import RegexRel.SourceMatch.Trust.ConstructorRoute
public import RegexRel.SourceRelation.Checked.OriginalValidation
public import RegexRel.SourceRelation.Checked.ReconstructionRoute
public import RegexRel.SourceMatch.Resource.ResidualCheck
public import RegexRel.SourceRelation.Checked.PublicationRoute
public import RegexRel.SourceRelation.Checked.ReceiptDetail

/-! The evidence reader and the projected producer share the same frontend.
The reader checks local rows. The separate producer uses the prepared
search, walks the predecessors of the accepted FIFO head, and validates
on the original graphs. An accepted detail certifies the producer even
when the key service maps every entry to the same digest. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.CheckedExecution

open SourceMatch SourceMatch.Trust RelationEvidence
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open HeaderRoute (Launch)
open BudgetedHeaders (Limit Calls Ran)
open BudgetedHeaders.Substitution (Slice)
open RouteEnvelope (env)
open MeteredRoute (Price)
open ReceiptDetail (Detail Supports)
open RustNfaArena (Resources checkNfa checkNfa_iff)
open RelationModel (Request)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Format)
open RustNfaBackend (BackendReport)

set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

variable {pin : Canonical.Capture}

structure Program (pg : CheckedReceipts.Program pin) where
  route : IntegratedRoute.Program pg
  escapes : EscapeRoute.Image pin.mir
  nodes : ConstructorRoute.Program
  constructors : ConstructorRoute.decode pin.mir = some nodes
  original : OriginalValidation.Image pin.mir
  path : ReconstructionRoute.Program
  reconstruction : ReconstructionRoute.decode pin.mir = some path

def extend {pg : CheckedReceipts.Program pin} (route : IntegratedRoute.Program pg) :
    Option (Program pg) := do
  let escapes ← EscapeRoute.attach route.classes
  let original ← OriginalValidation.decode pin.mir
  match h : ConstructorRoute.decode pin.mir with
  | none => none
  | some nodes =>
    match r : ReconstructionRoute.decode pin.mir with
    | none => none
    | some path => return ⟨route,escapes,nodes,h,original,path,r⟩

def load (pg : CheckedReceipts.Program pin) (probe : String) : Option (Program pg) :=
  (IntegratedRoute.load pg probe).bind extend

variable {pg : CheckedReceipts.Program pin}
    {a : Limit} {early : Bool} {target : String} {svc : Startup.Services} {argv : List String}
    {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S} {limits : Schema.Limits}
    {io : Emit.Service} {raw : List ClockSites.Reading} {claim : Delivery.Seen} {file : ByteArray}
    {p : Price} {l : Launch} {pk : CommandTrace.Packet} {answer : Detail}

section Front

variable {mir : String}

def operand (c : ConstructorRoute.Program) (s : Slice mir) (pg : Pipeline.Program mir)
    (rs : Resources) (expr : RustAstAdapter.Expr) : Option RustNfaBackend.Compiled :=
  if RustPublicInput.checkDirectAst rs expr = true ∧ RustNfaCompile.BuildEnvelope rs [] expr then do
    let graph ← ConstructorRoute.fromExpr c s.compiler pg.base.frontend.compiler Build.witness rs expr
    if ok : checkNfa rs graph = true then
      let proof := (checkNfa_iff rs graph).mp ok
      some ⟨graph,⟨rs,rs.stateSlots,proof,proof.stateSlots⟩⟩
    else none
  else none

theorem operand_exact {c : ConstructorRoute.Program} (h : ConstructorRoute.decode mir = some c)
    (s : Slice mir) (p : Pipeline.Program mir) (rs : Resources) (expr : RustAstAdapter.Expr) :
    operand c s p rs expr = BudgetedHeaders.Substitution.operand s p rs expr := by
  unfold operand BudgetedHeaders.Substitution.operand
  rw [ConstructorRoute.from_expr_exact h p.base.frontend.compiled]

def build (c : ConstructorRoute.Program) (s : Slice mir) (route : Pipeline.Program mir)
    (rs : Resources) : QueryInput → Option Prepared
  | .single x => do
    let a ← operand c s route rs x.ast
    pure ⟨.single a.nfa,a.side⟩
  | .paired k x y => do
    let a ← operand c s route rs x.ast
    let b ← operand c s route rs y.ast
    pure ⟨.product k a.nfa b.nfa,(a.side,b.side)⟩

theorem build_exact {c : ConstructorRoute.Program} (h : ConstructorRoute.decode mir = some c)
    (s : Slice mir) (p : Pipeline.Program mir) (rs : Resources) (q : QueryInput) :
    build c s p rs q = BudgetedHeaders.Substitution.build s p rs q := by
  cases q <;> simp only [build,BudgetedHeaders.Substitution.build,operand_exact h]

def parser (program : Program pg) : EscapeRoute.Image pin.mir :=
  {program.escapes with cls := {program.route.classes with
    cursor := RouteCertificate.cursor program.route.base}}

def prepare (program : Program pg) (cfg : NativeConfig) (rs : Resources) (x : Request) :
    Option (QueryInput × Prepared) := do
  let .ok q ← EscapeRoute.read (parser program) cfg x | none
  let b ← build program.nodes program.route.base.slice pg.guarded.image.pipeline rs q
  if Resource.prepareCheck cfg.cap.toNat b then some (q,b) else none

theorem substitute (program : Program pg) (cfg : NativeConfig) (rs : Resources) (x : Request) :
    prepare program cfg rs x = IntegratedRoute.prepare program.route cfg rs x := by
  simp only [prepare,EscapeRoute.read_exact,build_exact program.constructors]
  rfl

theorem prepare_exact (program : Program pg) (cfg : NativeConfig) (rs : Resources) (x : Request)
    (width : Observed.InRange x) :
    prepare program cfg rs x = Frontend.checked pg.guarded.image.pipeline.base.frontend cfg rs x := by
  rw [substitute,IntegratedRoute.prepare_exact _ _ _ _ width]

def preflight (program : Program pg) (target : String) (early : Bool) (fees : OutputStorage.Fees)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : Format I S) : Option (Launch × Price) := do
  if NativeTarget.admitted target then
    let l ← IntegratedRoute.start program.route early svc argv fs fmt
    let p ← MeteredRoute.quote pg l fees
    let _ ← prepare program l.route.val.cfg (FrontendStorage.reserve p.input) l.route.val.fields.request
    return (l,p)
  else none

theorem preflight_exact (program : Program pg) (fees : OutputStorage.Fees) :
    preflight program target early fees svc argv fs fmt =
      IntegratedRoute.preflight program.route target early fees svc argv fs fmt := by
  simp only [preflight,IntegratedRoute.preflight,substitute]

theorem prepared (program : Program pg) {fees : OutputStorage.Fees}
    (price : MeteredRoute.quote pg l fees = some p) :
    prepare program l.route.val.cfg (FrontendStorage.reserve p.input) l.route.val.fields.request =
      some (p.input,p.graphs) := by
  rw [substitute]
  exact IntegratedRoute.prepared program.route price

end Front

variable {σ : Type} [BEq σ] [LawfulBEq σ]

/-- Execute both the predecessor chain and the original-operand validation.
Only this producer uses a worker. -/
def produce (program : Program pg) (digest : KeyRoute.Feed → σ)
    (ctx : Canonical.Context) (x : Request) : Option (BackendReport × WitnessReplay.Trace) := do
  let (_,b) ← prepare program ctx.cfg ctx.first x
  let worker ← KeyRoute.workers program.route.base.slice.keys pg.guarded.image.pipeline digest
    b.query b.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock
  let d ← ReconstructionRoute.draft program.path (WitnessReplay.allowance ctx.cfg.cap.toNat) worker
  let v ← OriginalValidation.execute program.original b d
  return (d,v)

def Executed (program : Program pg) (digest : KeyRoute.Feed → σ) (l : Launch) (p : Price)
    (pk : CommandTrace.Packet) : Prop :=
  let x := l.route.val.fields.request
  let ctx := CheckedReceipts.context pin l.route p.input pk
  let calls := CheckedReceipts.normalized pg.actual
  (∃ d trace, produce program digest ctx x = some (d,trace) ∧
    trace.result = .ok pk.result.reply ∧
    (∀ text, d.witness = some text → OriginalValidation.Classification p.input text trace)) ∧
  OriginalValidation.analyze ctx pg.guarded.image calls program.original x =
    some (.success pk.result.reply) ∧
  OriginalValidation.direct ctx pg.guarded.image calls program.original x =
    some (.success pk.result.reply)

theorem execution (program : Program pg) (digest : KeyRoute.Feed → σ)
    (price : MeteredRoute.quote pg l a.fees = some p)
    (calls : Calls pg l p.input p.graphs pk) : Executed program digest l p pk := by
  obtain ⟨parsed,built,_⟩ :=
    QualifiedProcess.prepared (BudgetedOutput.ready (MeteredRoute.quote_iff.mp price).1)
  obtain ⟨worker,_,ran,steps,_,_,valid⟩ := calls.owned
  have approved : OriginalValidation.validate program.original p.graphs
      (beforeValidation worker) = some (.ok pk.result.reply) := by
    rw [OriginalValidation.validate_exact,
        OriginalValidation.validator_substitution program.original.sites pg.guarded.image.pipeline.validator]
    exact valid
  obtain ⟨trace,worked,passed⟩ := Option.map_eq_some_iff.mp approved
  refine ⟨⟨beforeValidation worker,trace,?_,passed,fun text h =>
      OriginalValidation.classified program.original built h worked⟩,?_,?_⟩
  · let ctx := CheckedReceipts.context pin l.route p.input pk
    have front : prepare program ctx.cfg ctx.first l.route.val.fields.request =
        some (p.input,p.graphs) := prepared program price
    unfold produce
    rw [front]
    simp only [Bind.bind,Option.bind_some,KeyRoute.workers_agree program.route.base.slice.methods]
    apply Option.bind_eq_some_iff.mpr
    refine ⟨worker,ran,?_⟩
    apply Option.bind_eq_some_iff.mpr
    refine ⟨beforeValidation worker,?_,?_⟩
    · exact (ReconstructionRoute.draft_exact program.reconstruction steps _).trans
        (WitnessReplay.draft_exact steps)
    · exact Option.bind_eq_some_iff.mpr ⟨trace,worked,rfl⟩
  · exact (OriginalValidation.analyze_exact (CheckedReceipts.context pin l.route p.input pk)
      pg.guarded.image (CheckedReceipts.normalized pg.actual) program.original _).trans calls.cliCall
  · exact (OriginalValidation.direct_exact (CheckedReceipts.context pin l.route p.input pk)
      pg.guarded.image (CheckedReceipts.normalized pg.actual) program.original _).trans calls.directCall
/-- The reader cannot access the digest or the producer. It takes a
complete proposed process observation, including the exit or write fault. -/
def check (program : Program pg) (target : String) (early : Bool) (a : Limit) (limits : Schema.Limits)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : Format I S) (io : Emit.Service) (raw : List ClockSites.Reading) (file : ByteArray)
    (claim : Delivery.Seen) : Option Detail := do
  let (l,p) ← preflight program target early a.fees svc argv fs fmt
  ReceiptDetail.review pg early a limits l p io raw file claim

theorem check_exact (program : Program pg) :
    check program target early a limits svc argv fs fmt io raw file claim =
      ReceiptDetail.check program.route target early a limits svc argv fs fmt io raw file claim := by
  rw [check,ReceiptDetail.check,preflight_exact]

theorem complete (program : Program pg) (digest : KeyRoute.Feed → σ) :
    check program target early a limits svc argv fs fmt io raw file claim = some answer ↔
    ∃ l p pk, IntegratedRoute.Agreement program.route digest target early a limits svc argv fs fmt
        io raw file claim l p pk ∧ Supports limits l p pk file answer ∧
      Executed program digest l p pk := by
  rw [check_exact,ReceiptDetail.complete program.route digest]
  constructor
  · rintro ⟨l,p,pk,agree,detail⟩
    have price := ((IntegratedRoute.preflight_iff program.route).mp agree.1).2.2
    have calls := (MeteredRoute.bounded price agree.2.1 agree.2.2.2.1).2.2.2.1
    exact ⟨l,p,pk,agree,detail,execution program digest price calls⟩
  · rintro ⟨l,p,pk,agree,detail,_⟩
    exact ⟨l,p,pk,agree,detail⟩

theorem unique (program : Program pg) {other : ByteArray} {second : Delivery.Seen} {otherDetail : Detail}
    (x : check program target early a limits svc argv fs fmt io raw file claim = some answer)
    (y : check program target early a limits svc argv fs fmt io raw other second = some otherDetail) :
    file = other ∧ claim = second ∧ answer = otherDetail := by
  rw [check_exact] at x y
  obtain ⟨rfl,rfl⟩ := IntegratedRoute.unique program.route
    ((ReceiptDetail.check_iff program.route).mp (Option.isSome_iff_exists.mpr ⟨_,x⟩))
    ((ReceiptDetail.check_iff program.route).mp (Option.isSome_iff_exists.mpr ⟨_,y⟩))
  exact ⟨rfl,rfl,Option.some.inj (x.symm.trans y)⟩

open PublicationRoute (afterExpansion expandedArgs)

def benchmark (program : Program pg) (target : String) (early : Bool) (a : Limit)
    (limits : Schema.Limits) (svc : Startup.Services) (files : FailureRoute.Reads J) (args : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) (io : Emit.Service)
    (raw : List ClockSites.Reading) (file : ByteArray) (claim : Delivery.Seen) : Option Detail := do
  let replacement ← expandedArgs program.route svc files args
  check program target early a limits (afterExpansion svc) replacement fs fmt io raw file claim

variable {files : FailureRoute.Reads J} {args : List String}

theorem benchmark_iff (program : Program pg) (digest : KeyRoute.Feed → σ) :
    benchmark program target early a limits svc files args fs fmt io raw file claim = some answer ↔
    ∃ replacement l p pk, expandedArgs program.route svc files args = some replacement ∧
      IntegratedRoute.Agreement program.route digest target early a limits (afterExpansion svc) replacement
        fs fmt io raw file claim l p pk ∧ Supports limits l p pk file answer ∧
      Executed program digest l p pk := by
  constructor
  · intro h
    obtain ⟨rep,expanded,ok⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l,p,pk,cert⟩ := (complete program digest).mp ok
    exact ⟨rep,l,p,pk,expanded,cert⟩
  · rintro ⟨rep,l,p,pk,expanded,cert⟩
    exact Option.bind_eq_some_iff.mpr ⟨rep,expanded,(complete program digest).mpr ⟨l,p,pk,cert⟩⟩

theorem delivered (program : Program pg) (digest : KeyRoute.Feed → σ)
    (clap : ∀ replacement, expandedArgs program.route svc files args = some replacement →
      HeaderRoute.Clap svc replacement)
    (ok : benchmark program target early a limits svc files args fs fmt io raw file claim = some answer) :
    ∃ replacement l p pk, expandedArgs program.route svc files args = some replacement ∧
      IntegratedRoute.Agreement program.route digest target early a limits (afterExpansion svc) replacement
        fs fmt io raw file claim l p pk ∧ Supports limits l p pk file answer ∧
      Executed program digest l p pk ∧
      Delivery.seen (Emit.play io (FailureRoute.guarded pg.guarded program.route.candidate svc files args fs fmt
        (fun _ _ => PublicationRoute.body pg l pk))) = claim := by
  obtain ⟨rep,l,p,pk,expansion,agree,detail,exec⟩ := (benchmark_iff program digest).mp ok
  have started := ((IntegratedRoute.preflight_iff program.route).mp agree.1).2.1
  have seen := PublicationRoute.publication (pk := pk) program.route expansion
    (clap rep expansion) started agree.2.2.1
  exact ⟨rep,l,p,pk,expansion,agree,detail,exec,seen.trans agree.2.2.2.2.2.1⟩

end RegexRel.SourceRelation.Checked.CheckedExecution
namespace RegexRel.SourceMatch.Trust.ConstructorMatch
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Lift (Wire)
open RustNfaArena (Resources)
open RustParserAnchors (eraseAnchors)

structure Certificate (files : PublicPin.Files) where
  prior : IteratedMatch.Certificate files
  escapes : EscapeRoute.Image prior.base.shared.outer.core.exec.base.report.text
  nodes : ConstructorRoute.Program
  bound : ConstructorRoute.decode prior.base.shared.outer.core.exec.base.report.text = some nodes

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  let prior ← IteratedMatch.certify files
  let escapes ← EscapeRoute.attach prior.classes
  match h : ConstructorRoute.decode prior.base.shared.outer.core.exec.base.report.text with
  | none => none
  | some nodes => return ⟨prior,escapes,nodes,h⟩

variable {files : PublicPin.Files}

def prepare (c : Certificate files) (rs : Resources) (cfg : NativeConfig)
    (pattern : String) : Option MatchPipeline.Prepared := do
  let image := {c.escapes with cls := {c.prior.classes with cursor := CombinedMatch.parser c.prior.base}}
  match ← EscapeRoute.parse image cfg pattern with
  | .error e => return .error e
  | .ok tree =>
    let g ← ConstructorRoute.fromExpr c.nodes c.prior.base.shared.compiler
      c.prior.base.shared.outer.core.exec.base.compiler Build.witness rs (eraseAnchors tree.expr)
    return .ok (tree,g)

theorem prepare_exact (c : Certificate files) (rs : Resources) (cfg : NativeConfig)
    (pattern : String) :
    prepare c rs cfg pattern = IteratedMatch.prepare c.prior rs cfg pattern := by
  simp only [prepare,EscapeRoute.substitute,ConstructorRoute.from_expr_exact c.bound
    c.prior.base.shared.outer.core.exec.base.compilerDecoded]
  rfl

def execute (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Wire :=
  (SharedRoute.consume (prepare c rs cfg pattern) fun g =>
    IterationRoute.analyzePrepared c.prior.base.shared.outer.core.exec
      {c.prior.iter with edges := CombinedMatch.stepper c.prior.base} rs time cfg g input).bind
        (MatchRoute.finish time cfg pattern input)

theorem execute_exact (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) :
    execute c rs time cfg pattern input = IteratedMatch.execute c.prior rs time cfg pattern input := by
  rw [execute,prepare_exact]
  rfl

variable {rs : Resources} {time : Public.Time} {cfg : NativeConfig} {pattern input : String}

theorem public_eq (c : Certificate files) (domain : Public.Domain rs time cfg pattern input) :
    execute c rs time cfg pattern input = Public.analyze files rs time cfg pattern input := by
  rw [execute_exact]
  exact IteratedMatch.public_eq c.prior domain

theorem complete (c : Certificate files) (domain : Public.Domain rs time cfg pattern input) :
    Public.Result files.nfa rs time cfg pattern input (execute c rs time cfg pattern input) := by
  rw [execute_exact]
  exact IteratedMatch.complete c.prior domain

theorem early (c : Certificate files) (size : pattern.utf8ByteSize < 2^64)
    {diagnostic : MatchRelA4Unsupported.FrontendError} (failed : Parse.run cfg pattern = .error diagnostic) :
    execute c rs time cfg pattern input = MatchRoute.finish time cfg pattern input (.error diagnostic) := by
  rw [execute_exact]
  exact IteratedMatch.early c.prior size failed

end RegexRel.SourceMatch.Trust.ConstructorMatch
