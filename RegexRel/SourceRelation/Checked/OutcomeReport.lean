module

public import RegexRel.SourceRelation.Checked.ReportLanguages
public import RegexRel.SourceRelation.Checked.AuxRoute

/-! Execute the terminal blocks of both relation outcome constructors.
The branch uses the backend status and caller query, then reads the verdict
and diagnostic from the selected tuple. The resulting witness constructor
and report base share the existing interpreted leaves. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.OutcomeReport

open SourceMatch RelationEvidence
open RelationModel (Request)
open RustNfaBackend (BackendReport)
open RegexAbsenceCertificate (Prepared)
open MatchJSON (Phases Settings)
open RustSearchMachine (ProductQuery)
open MatchRelA4ReportLeaves (witnessNew pinnedWitness standardWitnessCalls runWitness)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure Arm where
  pc : Nat
  verdict : MatchCLI.Status
  diagnostic : String × String
  witness : Bool
  deriving DecidableEq, Repr

structure Code where
  unary : List Arm
  binary : List Arm
  fallback : String
  deriving DecidableEq, Repr

def unarySites : List (Nat × Nat × Nat × Bool) :=
  [(2,15755,15757,false),(3,15762,15764,false),(4,15769,15771,false),
    (5,15776,15778,false),(6,15783,15798,true)]

def binarySites : List (Nat × Nat × Nat × Bool) :=
  [(2,15456,15458,false),(3,15463,15465,false),(4,15470,15472,false),
    (12,15510,15538,true),(13,15515,15532,true),(14,15520,15526,true),
    (20,15551,15553,false),(21,15558,15560,false),(22,15565,15567,false)]

def readArm (rows : Array String) (site : Nat × Nat × Nat × Bool) : Option Arm := do
  let (pc, verdictSite, diagnosticSite, witness) := site
  let [_, tail] := (← rows[verdictSite - 1]?).splitOn " = Verdict::" | none
  let [word, ""] := tail.splitOn ";" | none
  let verdict ← match word with
    | "Yes" => some .yes
    | "No" => some .no
    | "Unknown" => some .unknown
    | _ => none
  return ⟨pc,verdict,← AuxRoute.readDiagnostic rows diagnosticSite,witness⟩

def readCode (rows : Array String) : Option Code := do
  let fallback ← AuxRoute.between (← rows[15487-1]?) "        _18 = const \"" "\";"
  return ⟨← unarySites.mapM (readArm rows),← binarySites.mapM (readArm rows),fallback⟩

def unsupportedMessage : String :=
  "this backend does not implement this entry point directly (internal error)"

def expected : Code :=
  ⟨[⟨2,.unknown,("RR_UNSUPPORTED",unsupportedMessage),false⟩,
      ⟨3,.unknown,("RR_TIMEOUT","analysis reached the configured timeout"),false⟩,
      ⟨4,.unknown,("RR_STATE_LIMIT","analysis reached the configured state limit"),false⟩,
      ⟨5,.yes,("RR_EMPTY","the language is empty"),false⟩,
      ⟨6,.no,("RR_EMPTY_WITNESS","the language is not empty"),true⟩],
    [⟨2,.unknown,("RR_UNSUPPORTED",unsupportedMessage),false⟩,
      ⟨3,.unknown,("RR_TIMEOUT","analysis reached the configured timeout"),false⟩,
      ⟨4,.unknown,("RR_STATE_LIMIT","analysis reached the configured product-state limit"),false⟩,
      ⟨12,.no,("RR_EQUIV_COUNTEREXAMPLE","the two languages are not equivalent"),true⟩,
      ⟨13,.no,("RR_INCLUDE_COUNTEREXAMPLE","the left language is not included in the right language"),true⟩,
      ⟨14,.yes,("RR_OVERLAP_NONEMPTY","the two languages overlap"),true⟩,
      ⟨20,.yes,("RR_EQUIVALENT","the two languages are equivalent"),false⟩,
      ⟨21,.yes,("RR_INCLUDED","the left language is included in the right language"),false⟩,
      ⟨22,.no,("RR_OVERLAP_EMPTY","the two languages are disjoint"),false⟩],"counterexample"⟩

structure Image (mir cli : String) where
  dispatch : DispatchRoute.Image mir cli
  auxiliary : AuxRoute.Program
  auxiliaryBound : AuxRoute.decode mir = some auxiliary
  code : Code
  codeBound : readCode (Artifact.rows mir).toArray = some code
  codeExact : code = expected

def decode (mir cli : String) : Option (Image mir cli) := do
  let dispatch ← DispatchRoute.decode mir cli
  match aux : AuxRoute.decode mir with
  | none => none
  | some auxiliary =>
    match body : readCode (Artifact.rows mir).toArray with
    | none => none
    | some c =>
      if h : c = expected then some ⟨dispatch,auxiliary,aux,c,body,h⟩ else none

def tag (out : BackendReport) : Nat :=
  match out.status with
  | .decided => if out.witness.isSome then 0 else 1
  | .stateLimit => 2
  | .timeout => 3

def Code.select (c : Code) (calls : CallRoute.Program) (x : Request) (status : Nat) : Option Arm :=
  match x with
  | .empty _ => do
    let pc ← calls.statusU[status]?
    c.unary.find? (fun arm => arm.pc == pc)
  | .pair k .. => do
    let pc ← calls.statusB[status]?
    let arm ← match pc with
      | 5 => calls.statusB[7 + CallRoute.pairTag k]?
      | 6 => calls.statusB[13 + CallRoute.pairTag k]?
      | _ => some pc
    c.binary.find? (fun row => row.pc == arm)

def verdict (x : Request) (out : BackendReport) : MatchCLI.Status :=
  match out.status with
  | .timeout | .stateLimit => .unknown
  | .decided => match x with
    | .pair .overlap .. => if out.witness.isSome then .yes else .no
    | _ => if out.witness.isSome then .no else .yes

def expectedPC (x : Request) (out : BackendReport) : Nat :=
  match out.status, x with
  | .timeout, _ => 3
  | .stateLimit, _ => 4
  | .decided, .empty _ => if out.witness.isSome then 6 else 5
  | .decided, .pair k .. =>
    if out.witness.isSome then 14 - CallRoute.pairTag k else 22 - CallRoute.pairTag k

def found (out : BackendReport) : Bool := out.status == .decided && out.witness.isSome

variable {mir cli : String}

theorem select_exact (p : Image mir cli) (x : Request) (out : BackendReport) :
    p.code.select p.dispatch.receiver.calls x (tag out) =
      some ⟨expectedPC x out, verdict x out, Rendering.diagnostic x out, found out⟩ := by
  rw [p.codeExact,(CallRoute.decode_iff.mp (ReceiverRoute.calls_bound p.dispatch.receiverBound)).2]
  obtain ⟨stop,v,w,rel,n,m⟩ := out
  cases x with
  | empty => cases stop <;> cases w <;> rfl
  | pair k => cases k <;> cases stop <;> cases w <;> rfl

def Code.initialRelation (c : Code) (x : Request) (relation : Option RustSearchFound.RelationTag) :
    String :=
  match x with
  | .empty _ => "in_language"
  | .pair .. => (relation.map Rendering.tagName).getD c.fallback

def Code.constructWitness (c : Code) (arm : Arm) (x : Request) (out : BackendReport) :
    Option (Option MatchReport.Evidence) :=
  if arm.witness then
    (runWitness pinnedWitness standardWitnessCalls (out.witness.getD "")
      (c.initialRelation x out.relation)).map some
  else some none

def expectedWitness (x : Request) (out : BackendReport) : Option MatchReport.Evidence :=
  if found out then
    some (witnessNew (out.witness.getD "") (expected.initialRelation x out.relation))
  else none

theorem witness_exact (p : Image mir cli) (x : Request) (out : BackendReport) :
    p.code.constructWitness ⟨expectedPC x out,verdict x out,Rendering.diagnostic x out,found out⟩
      x out = some (expectedWitness x out) := by
  rw [p.codeExact]
  unfold Code.constructWitness expectedWitness
  split
  · rw [MatchRelA4ReportLeaves.witness_new_exact]
    rfl
  · rfl

def runtime (backend : AuxRoute.BackendCode) (selection : Option Nat) (assumptions : List String) :
    MatchRelA4BaseReport.Runtime :=
  ⟨id,id,0,backend.name,backend.version,backend.orientation,
    (selection.map fun n => MatchRelA4BaseReport.Value.number n).getD .absent,
    backend.witnessOrder,.strings assumptions,true⟩

/-- Build the actual base report on the caller's receiver before replaying
its witness. The native elapsed values are inputs to the same timing body. -/
def report (p : Image mir cli) (viaCLI : Bool) (x : Request) (cfg : Settings) (built : Prepared)
    (out : BackendReport) (times : Phases) : Option AuxRoute.ReportFields := do
  let (_,metadata) ← DispatchRoute.resolve p.dispatch viaCLI canonical x
  let arm ← p.code.select p.dispatch.receiver.calls x (tag out)
  let proof ← p.code.constructWitness arm x out
  let assumptions ← AuxRoute.assumptions p.auxiliary cfg
  let r := runtime metadata.fields metadata.selection assumptions
  let args := AuxRoute.arguments arm.diagnostic cfg built out times proof
  let _ ← CallRoute.reportSlots p.dispatch.receiver.calls x
  let value ← AuxRoute.runBase r {args with verdict := arm.verdict} x
  AuxRoute.project value

def model (x : Request) (cfg : Settings) (built : Prepared) (out : BackendReport)
    (times : Phases) : AuxRoute.ReportFields :=
  {AuxRoute.model x cfg built out times with verdict := verdict x out, witness := expectedWitness x out}

/-- The constructor stores the worker's encoded scalars and counts scalar
values. This also distinguishes Some of the empty word from no witness. -/
theorem worker_witness (x : Request) (built : Prepared)
    (worker : RustSearchDriver.Report built.query) :
    (expectedWitness x (RustNfaBackend.project built.profile worker)).map
        (fun evidence => (evidence.value,evidence.codepoints)) =
      match worker.reason with
      | .found word => some (RustSearchWitness.encode word,word.length)
      | _ => none := by
  cases h : worker.reason with
  | found word =>
    have length := (RustSearchWitness.encode_decode_witness word).2
    simp [expectedWitness,found,RustNfaBackend.project,h,witnessNew,length]
  | exhausted | timeoutHead | timeoutExpansion | stateLimit =>
    simp [expectedWitness,found,RustNfaBackend.project,h]

theorem report_exact (p : Image mir cli) (viaCLI : Bool) (x : Request) (cfg : Settings)
    (built : Prepared) (out : BackendReport) (times : Phases) :
    report p viaCLI x cfg built out times =
      if AuxRoute.baseTotal times < 2^128 then some (model x cfg built out times) else none := by
  simp only [report,DispatchRoute.resolve_exact,select_exact,witness_exact,
    AuxRoute.assumptions_exact p.auxiliaryBound,CallRoute.reportSlots_exact
      (ReceiverRoute.calls_bound p.dispatch.receiverBound),Bind.bind,Option.bind_some]
  let a := {AuxRoute.arguments (Rendering.diagnostic x out) cfg built out times
        (expectedWitness x out) with verdict := verdict x out}
  let r := runtime AuxRoute.expectedBackend none (MatchRelA4BaseReport.assumptionStrings cfg)
  change (AuxRoute.runBase r a x).bind AuxRoute.project = _
  have total : (MatchRelA4MatchReport.modelBase a).total = AuxRoute.baseTotal times := by
    simp [MatchRelA4MatchReport.modelBase,a,AuxRoute.arguments,AuxRoute.outcome,
      AuxRoute.baseTotal,MatchJSON.sum,MatchReport.basePhases]
  have refreshed := MatchRelA4ReportLeaves.refresh_total_fields_exact
    (MatchRelA4MatchReport.modelBase a).phases 0 0
  change MatchRelA4ReportLeaves.runTiming MatchRelA4ReportLeaves.pinnedTiming (AuxRoute.initialTimes a) =
      (if (MatchRelA4MatchReport.modelBase a).total < 2^128 then
        some (MatchRelA4ReportLeaves.timingFields (MatchRelA4MatchReport.modelBase a).phases 0
          (MatchRelA4MatchReport.modelBase a).total) else none) at refreshed
  rw [AuxRoute.base_at_refresh,refreshed,total]
  split <;> rfl


open HeaderRoute (Launch)
open MeteredRoute (Price)
open BudgetedHeaders (Limit)
open MatchRelG3CliEndpoint (Format)

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  {I S σ : Type} [BEq σ] [LawfulBEq σ]

/-- The receipt's source report, worker, and measured phases give the same
base fields at both caller sites. The language and cutoff facts available
from receipt acceptance are retained. -/
theorem accepted (program : VerifiedRoute.Program pg)
    (image : Image pin.mir pg.guarded.image.cli) (digest : KeyRoute.Feed → σ)
    {target : String} {early : Bool} {limit : Limit} {limits : Schema.Limits}
    {svc : Startup.Services} {argv : List String} {fs : MatchRelG3ConfigFile.Services I S}
    {fmt : Format I S} {raw : List ClockSites.Reading} {file : ByteArray}
    {claim : Delivery.Seen} {ans : PairedReceipt.Pair}
    (ok : VerifiedRoute.check program target early limit limits svc argv fs fmt raw file claim = some ans) :
    ∃ (l : Launch) (p : Price) (r : Observed.Run p.graphs),
      ReportLanguages.Returned program limits ans l p r ∧
      let pk := ReceiptDetail.packet pin (PinTransport.extend limits) l p r
      let x := l.route.val.fields.request
      let cfg := l.route.val.cfg.settings
      let fields := model x cfg p.graphs pk.result.reply pk.clock.phases
      (∀ viaCLI, report image viaCLI x cfg p.graphs pk.result.reply pk.clock.phases = some fields) ∧
      fields.witness.map (fun w => (w.value,w.codepoints)) =
        match r.timed.worker.reason with
        | .found word => some (RustSearchWitness.encode word,word.length)
        | _ => none := by
  obtain ⟨l,p,r,agreement,returned⟩ := ReportLanguages.accepted program digest ok
  have price := ((IntegratedRoute.preflight_iff program.base.route).mp agreement.1).2.2
  have seen := (PinTransport.forward price agreement.2.2.1).2.2
  have clock := (CommandTrace.clock_exact seen).2.2
  refine ⟨l,p,r,returned,?_⟩
  dsimp only
  constructor
  · intro viaCLI
    rw [report_exact]
    have fits : AuxRoute.baseTotal r.timed.trace.phases < 2^128 := AuxRoute.base_fits clock
    exact ite_eq_left fits
  · exact worker_witness _ p.graphs r.timed.worker

end RegexRel.SourceRelation.Checked.OutcomeReport
