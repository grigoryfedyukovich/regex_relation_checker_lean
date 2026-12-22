module

public import RegexRel.SourceMatch.Trust.CharsetMatch
public import RegexRel.SourceRelation.Checked.ReportLanguages

/-! Run the decoded charset frontend on unary and paired relation inputs.
Reservation, worker, witness validation and receipt checking retain the
same graph and observed resource and clock events as the verified route. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.CharsetRelation

open SourceRelation SourceRelation.Checked RelationEvidence Resource
open SourceRelation.Checked.HeaderRoute (Launch)
open SourceRelation.Checked.BudgetedHeaders (Limit)
open SourceRelation.Checked.MeteredRoute (Price)
open RegexScalarCodec (QueryInput)
open RegexAbsenceCertificate (Prepared)
open RustNfaArena (Resources)
open RustNfaBackend (BackendReport)
open RelationModel (Request)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Format)

set_option maxHeartbeats 680000
set_option maxRecDepth 16000

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
variable {I S : Type}

structure Program (pg : CheckedReceipts.Program pin) where
  base : VerifiedRoute.Program pg
  scanner : CharsetMatch.Image pin.mir

def attach (base : VerifiedRoute.Program pg) : Option (Program pg) := do
  let scanner ← ClassMatch.Normalization.attach (VerifiedRoute.parser base)
  return ⟨base, ← CharsetMatch.attach scanner⟩

def load (pg : CheckedReceipts.Program pin) (probe : String) : Option (Program pg) :=
  (VerifiedRoute.load pg probe).bind attach

def parser (program : Program pg) : CharsetMatch.Image pin.mir :=
  {program.scanner with norm := {program.scanner.norm with classes := VerifiedRoute.parser program.base}}

def read (scanner : CharsetMatch.Image mir) (cfg : NativeConfig) :
    Request → Option (Except FrontendFailure QueryInput)
  | .empty input => do
    match ← CharsetMatch.parse scanner cfg input with
    | .error err => return .error (frontendFailure .regex err)
    | .ok result => return .ok (.single (.source input result.expr))
  | .pair kind left right => do
    match ← CharsetMatch.parse scanner cfg left with
    | .error err => return .error (frontendFailure .left err)
    | .ok a =>
      match ← CharsetMatch.parse scanner cfg right with
      | .error err => return .error (frontendFailure .right err)
      | .ok b => return .ok (.paired kind (.source left a.expr) (.source right b.expr))

theorem read_exact (scanner : CharsetMatch.Image mir) (cfg : NativeConfig) (x : Request) :
    read scanner cfg x = ClassCompilation.read scanner.norm.classes cfg x := by
  cases x <;> simp only [read, ClassCompilation.read, CharsetMatch.parse_substitute,
    ClassMatch.parse_substitute] <;> rfl

def prepare (program : Program pg) (cfg : NativeConfig) (rs : Resources) (x : Request) :
    Option (QueryInput × Prepared) := do
  let .ok input ← read (parser program) cfg x | none
  let graph ← CheckedExecution.build program.base.base.nodes program.base.base.route.base.slice
    pg.guarded.image.pipeline rs input
  if Resource.prepareCheck cfg.cap.toNat graph then some (input, graph) else none

theorem prepare_exact (program : Program pg) (cfg : NativeConfig) (rs : Resources) (x : Request) :
    prepare program cfg rs x = VerifiedRoute.prepare program.base cfg rs x := by
  simp only [prepare, VerifiedRoute.prepare, read_exact]
  rfl

def preflight (program : Program pg) (target : String) (early : Bool) (a : Limit)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : Format I S) : Option (Launch × Price) := do
  if NativeTarget.admitted target then
    let l ← IntegratedRoute.start program.base.base.route early svc argv fs fmt
    let p ← FrontendBlocks.quote pg l a.fees
    let _ ← prepare program l.route.val.cfg (FrontendStorage.reserve p.input) l.route.val.fields.request
    return (l,p)
  else none

variable {target : String} {early : Bool} {a : Limit}
  {svc : Startup.Services} {argv : List String} {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S}
  {lim : Schema.Limits} {raw : List ClockSites.Reading} {file : ByteArray} {claim : Delivery.Seen}
  {ans : PairedReceipt.Pair} {l : Launch} {p : Price}

theorem preflight_exact (program : Program pg) :
    preflight program target early a svc argv fs fmt =
      VerifiedRoute.preflight program.base target early a svc argv fs fmt := by
  simp only [preflight, VerifiedRoute.preflight, prepare_exact]

theorem prepared (program : Program pg)
    (started : preflight program target early a svc argv fs fmt = some (l,p)) :
    prepare program l.route.val.cfg (FrontendStorage.reserve p.input) l.route.val.fields.request =
      some (p.input, p.graphs) := by
  rw [prepare_exact, VerifiedRoute.prepare_exact]
  have ready := (VerifiedRoute.preflight_iff program.base).mp ((preflight_exact program).symm.trans started)
  exact CheckedExecution.prepared program.base.base
    ((IntegratedRoute.preflight_iff program.base.base.route).mp ready).2.2

def check (program : Program pg) (target : String) (early : Bool)
    (a : Limit) (lim : Schema.Limits) (svc : Startup.Services) (argv : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) (raw : List ClockSites.Reading)
    (file : ByteArray) (claim : Delivery.Seen) : Option PairedReceipt.Pair := do
  let (l,p) ← preflight program target early a svc argv fs fmt
  PairedReceipt.inspect pg early (VerifiedRoute.charge pin a l) lim l p raw file claim

theorem check_exact (program : Program pg) :
    check program target early a lim svc argv fs fmt raw file claim =
      VerifiedRoute.check program.base target early a lim svc argv fs fmt raw file claim := by
  simp only [check, VerifiedRoute.check, preflight_exact]

variable {σ : Type} [BEq σ]

def produce (program : Program pg) (digest : KeyRoute.Feed → σ) (ctx : Canonical.Context)
    (x : Request) : Option (BackendReport × WitnessReplay.Trace) := do
  let (_,graph) ← prepare program ctx.cfg ctx.first x
  let worker ← KeyRoute.workers program.base.base.route.base.slice.keys pg.guarded.image.pipeline digest
    graph.query graph.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock
  let draft ← ReconstructionRoute.draft program.base.base.path (WitnessReplay.allowance ctx.cfg.cap.toNat) worker
  let validation ← ScalarRoute.validateTrace program.base.base.original graph draft
  return (draft,validation)

theorem produce_exact (program : Program pg) (digest : KeyRoute.Feed → σ)
    (ctx : Canonical.Context) (x : Request) :
    produce program digest ctx x = VerifiedRoute.produce program.base digest ctx x := by
  simp only [produce, VerifiedRoute.produce, prepare_exact]

variable [LawfulBEq σ]

/-- In the admitted relation route the graph built with decoded charset
operations is the graph whose checked receipt describes the original
languages, including the least witness or exact resource stop. -/
theorem accepted (program : Program pg) (digest : KeyRoute.Feed → σ)
    (ok : check program target early a lim svc argv fs fmt raw file claim = some ans) :
    ∃ l p r,
      prepare program l.route.val.cfg (FrontendStorage.reserve p.input) l.route.val.fields.request =
        some (p.input,p.graphs) ∧
      VerifiedRoute.Agreement program.base digest target early a lim svc argv fs fmt raw file claim ans l p r ∧
      ReportLanguages.Returned program.base lim ans l p r := by
  obtain ⟨l,p,r,agreement,languages⟩ :=
    ReportLanguages.accepted program.base digest ((check_exact program).symm.trans ok)
  refine ⟨l,p,r,prepared program (target := target) (early := early) (a := a) (svc := svc)
    (argv := argv) (fs := fs) (fmt := fmt) ?_,agreement,languages⟩
  rw [preflight_exact]
  exact (VerifiedRoute.preflight_iff program.base).mpr agreement.1

end RegexRel.SourceMatch.Trust.CharsetRelation
