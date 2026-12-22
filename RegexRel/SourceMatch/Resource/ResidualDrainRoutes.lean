module

public import RegexRel.SourceMatch.Resource.ResidualDrain
public import RegexRel.SourceMatch.Resource.ResidualRoutes

/-! Process envelope for the Antimirov consuming collection. The source
body fixes the drop order. The source preflight charges the possible
Vec reservation above the survivor count before running the worker. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ResidualDrainRoutes

open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Domain (Receipt)
open MatchRelG3MeterWidths (DurationReading)
open MatchOrient (mode orient send)
open MatchConfig (Job)
open RustParserRecursive (Parsed)
open RustPublicParsedMatch (sourceWord)
open RegexConfig (Selection)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalForm Plan)
open MatchRelD1MirInit (antimirovInitial)
open MatchRelD3MemoWalk (TermKey)
open MatchRelD3MirRawConstruct (inspectedMemo)
open ResidentScratch (Budget grouped)
open Residual (Certificate Tables)
open ResidualCheck (Iterations)

def Plan.memory (p : ResidualRoutes.Plan) : RouteStorage.Account :=
  {p.base with working := max p.base.working (p.workspace.worker + ResidualDrain.floorPadding)}

def Plan.fits (p : ResidualRoutes.Plan) (heap stack : Nat) : Bool :=
  (Plan.memory p).accepts heap && decide (p.stack ≤ stack ∧ p.stack < 2^63)

theorem fit_iff {p : ResidualRoutes.Plan} {heap stack : Nat} :
    Plan.fits p heap stack = true ↔
      (Plan.memory p).total ≤ heap ∧ (Plan.memory p).total < 2^63 ∧ p.stack ≤ stack ∧ p.stack < 2^63 := by
  simp only [Plan.fits,Bool.and_eq_true,RouteStorage.accepts_iff,decide_eq_true_eq,and_assoc]

theorem base_room (p : ResidualRoutes.Plan) : p.memory.total ≤ (Plan.memory p).total := by
  have room : max p.base.working p.workspace.worker ≤
    max p.base.working (p.workspace.worker + ResidualDrain.floorPadding) :=
    max_le_max_left _ (Nat.le_add_right ..)
  unfold ResidualRoutes.Plan.memory Plan.memory RouteStorage.Account.total
  dsimp only
  omega

theorem worker_room (p : ResidualRoutes.Plan) :
    p.workspace.worker + ResidualDrain.floorPadding ≤ (Plan.memory p).working :=
  le_max_right _ _

theorem working_le_total (p : ResidualRoutes.Plan) : (Plan.memory p).working ≤ (Plan.memory p).total := by
  unfold RouteStorage.Account.total
  omega

def estimate (r : ResidualRoutes.Rates) (native : NativeConfig) (sel : Selection)
    (pattern subject : String) (json : Bool) (header : Nat) : Except Refusal (Option ResidualRoutes.Plan) :=
  if MatchOrient.worker sel.backend = .antimirov then
    ResidualRoutes.estimate r native sel pattern subject json header
  else
    .ok none

def precheck (r : ResidualRoutes.Rates) (native : NativeConfig) (sel : Selection)
    (pattern subject : String) (json : Bool) (header heap stack : Nat) : Bool :=
  match estimate r native sel pattern subject json header with
  | .ok (some p) => Plan.fits p heap stack
  | _ => false

theorem estimated {r : ResidualRoutes.Rates} {native : NativeConfig} {sel : Selection}
    {pattern subject : String} {json : Bool} {header : Nat} {p : ResidualRoutes.Plan} :
    estimate r native sel pattern subject json header = .ok (some p) ↔
      MatchOrient.worker sel.backend = .antimirov ∧
      ResidualRoutes.estimate r native sel pattern subject json header = .ok (some p) := by
  unfold estimate
  split <;> simp_all

theorem prechecked {r : ResidualRoutes.Rates} {native : NativeConfig} {sel : Selection}
    {pattern subject : String} {json : Bool} {header heap stack : Nat} :
    precheck r native sel pattern subject json header heap stack = true ↔
      ∃ p, estimate r native sel pattern subject json header = .ok (some p) ∧
        Plan.fits p heap stack = true := by
  unfold precheck
  cases estimate r native sel pattern subject json header with
  | error => simp
  | ok priced => cases priced <;> simp

def PartialCuts (r : ResidualCheck.Rates) (b : Budget) (p : ResidualLayout.Price) (heap : Nat)
    (hash : TermKey → UInt64) (key : NormalForm) (c : Scalar) (table : Tables NormalForm TermKey Plan) : Prop :=
  ResidualLayout.PartialBlocks r b p hash key c table ∧
  ∀ entries, entries.Perm (ResidualBudget.collected (grouped hash c key table.memo)) →
    ∃ finish : ResidualBudget.Completion r.finish b hash key c table entries p.worker.worker,
      ResidualDrain.Fits r.finish b hash key c table entries finish heap

private theorem refine_iterations {r : ResidualCheck.Rates} {b : Budget} {p : ResidualLayout.Price}
    {heap cap : Nat} {hash : TermKey → UInt64} {first : NormalForm} {sent : String}
    {result : Residual.Result NormalForm (MatchRelD3MemoWalk.FormMemo)}
    (iterations : Iterations .antimirov Residual.form Residual.edge (inspectedMemo hash)
      (Residual.formRule hash) cap first sent result (ResidualLayout.PartialBlocks r b p hash))
    (room : p.worker.worker + ResidualDrain.floorPadding ≤ heap) (signed : heap < 2^63) :
    Iterations .antimirov Residual.form Residual.edge (inspectedMemo hash)
      (Residual.formRule hash) cap first sent result (PartialCuts r b p heap hash) := by
  intro n charged
  obtain ⟨s,memo,c,move,history,index,scalar,step,suffix,call⟩ := iterations n charged
  refine ⟨s,memo,c,move,history,index,scalar,step,suffix,?_⟩
  intro absent
  obtain ⟨key,next,atKey,resolved,blocks⟩ := call absent
  refine ⟨key,next,atKey,resolved,blocks,?_⟩
  intro entries order
  obtain ⟨finish,_,_⟩ := blocks.2 entries order
  exact ⟨finish,ResidualDrain.completion finish room signed⟩

def Certified (r : ResidualCheck.Rates) (p : ResidualLayout.Price) (heap : Nat) (j : Job)
    (clock : Public.Time) (native : NativeConfig) (sel : Selection) (receipt : Receipt) : Prop :=
  let dir := mode sel.orientation
  let sent := send dir j.subject
  let expr := orient dir receipt.analysis.tree.expr
  let req := native.request j.pattern j.subject
  let cfg := Anti.config req
  let first := antimirovInitial (Reg.fromExpr expr) (Reg.fromExpr_normal expr)
  let b := ResidentScratch.antimirov first sent cfg.cap
  let h := Builtin.hashes.partials
  ∃ result,
    Certificate .antimirov Residual.form Residual.edge (Residual.formRule h)
      first sent cfg clock.worker (MatchRelD1MirCallKeyBudget.partialRouteCharge first sent) result ∧
    MatchOrient.receive dir (Anti.raw clock.worker expr sent req) = receipt.analysis.raw ∧
    ResidualLayout.CollectionCuts .antimirov Residual.form Residual.edge h cfg.cap
      (Residual.tables result.live result.memo) b.rows ∧
    Iterations .antimirov Residual.form Residual.edge (inspectedMemo h)
      (Residual.formRule h) cfg.cap first sent result (PartialCuts r b p heap h)

theorem certified {r : ResidualCheck.Rates} {p : ResidualLayout.Price} {heap : Nat} {j : Job}
    {clock : Public.Time} {native : NativeConfig} {sel : Selection} {receipt : Receipt}
    (route : MatchOrient.worker sel.backend = .antimirov)
    (layout : ResidualLayout.Certified r p j clock native sel receipt)
    (room : p.worker.worker + ResidualDrain.floorPadding ≤ heap) (signed : heap < 2^63) :
    Certified r p heap j clock native sel receipt := by
  unfold ResidualLayout.Certified at layout
  dsimp only at layout
  rw [route] at layout
  obtain ⟨result,cert,answer,cuts,iterations⟩ := layout
  exact ⟨result,cert,answer,cuts,refine_iterations iterations room signed⟩

variable {I S : Type} {files : ProcessPin.Files} {image : MatchRelA1MirDecode.Lookup}
  {request : Input} {fs : Services I S} {fmt : Format I S} {header : ByteArray}
  {native : NativeConfig} {svc : Argv.Services} {args : List String} {ns : Nat} {clock : Public.Time}

theorem live_with_drain {rates : RouteStorage.Rates} {tree : Parsed} {p : ResidualRoutes.Plan} {receipt : Receipt}
    (phase : RouteStorage.Phases rates files request fs native header clock ns tree p.base receipt) :
    ∀ parser : ParserPayload, parser.Fits (scalarSlots request.pattern) →
    ∀ validator : NfaReserve.Buffers receipt.analysis.graph.states.length,
    let dir := mode request.options.selection.orientation
    let reply := Publish.answer request fs (planFor tree).states (planFor tree).edges clock ns receipt
    parser.bytes + retainedAstBytes tree.expr + builderBytes tree +
      (Build.payload receipt.analysis.graph.states +
        (if dir = .reversed then Build.payload (MatchArena.routedGraph receipt.analysis.graph dir).states else 0)) +
      (request.subject.utf8ByteSize + (send dir request.subject).utf8ByteSize +
        4 * (sourceWord (send dir request.subject)).length) +
      (validator.bytes + request.subject.utf8ByteSize + 11) + (Plan.memory p).working +
      2 * (Publish.bytes request reply).size +
      2 * (header ++ Publish.bytes request reply).size ≤ (Plan.memory p).total := by
  intro parser parserFits validator
  have prior := phase.live parser parserFits validator
  unfold Plan.memory RouteStorage.Account.total at *
  dsimp only at *
  omega

/-- The decoded process and its charged iterations use the same
parsed input, selected worker, receipt and publication. Every
Antimirov resolver miss has checked collection cuts for every permitted
enumeration order and capacity including the full-prefix overlap. -/
theorem process {r : ResidualRoutes.Rates} {heap stack : Nat}
    (pin : ProcessPin.load files = some image)
    (ordinary : Argv.Ordinary svc args request)
    (startup : Config.startup request fs fmt = .ok (native,header))
    (admission : precheck r native request.options.selection request.pattern request.subject
      request.options.json header.size heap stack = true)
    (time : clock.Valid request.subject.length) (rendered : DurationReading ns) :
    ∃ p tree receipt,
      estimate r native request.options.selection request.pattern request.subject request.options.json header.size =
        .ok (some p) ∧
      prepare native request.pattern request.subject = .ok tree ∧
      (Plan.memory p).total ≤ heap ∧ (Plan.memory p).total < 2^63 ∧
      p.stack ≤ stack ∧ p.stack < 2^63 ∧
      ResidualDrain.pinnedSchedule files.builtin.publicFiles.nfa.mir = true ∧
      Publish.Published files (planFor tree).states (planFor tree).edges
        clock ns svc args request fs fmt native header receipt ∧
      RouteStorage.Phases r.phases files request fs native header clock ns tree p.base receipt ∧
      Certified r.residual ⟨p.workspace,0⟩ (Plan.memory p).working
        (request.job fs (planFor tree).states (planFor tree).edges) clock native request.options.selection receipt := by
  obtain ⟨p,planned,fit⟩ := prechecked.mp admission
  obtain ⟨route,prior⟩ := estimated.mp planned
  obtain ⟨room,signed,stackRoom,stackSigned⟩ := fit_iff.mp fit
  have priorFit : p.fits heap stack = true :=
    ResidualRoutes.fits_iff.mpr ⟨(base_room p).trans room,(base_room p).trans_lt signed,stackRoom,stackSigned⟩
  obtain ⟨_,_,_,_,_,_,tree,receipt,_,_,ready,_,pubs,phase,_,_,_,_,_⟩ :=
    ResidualRoutes.process pin ordinary startup prior priorFit time rendered
  obtain ⟨other,parsed,_,space⟩ := ResidualRoutes.estimated.mp prior
  have same := Except.ok.inj (parsed.symm.trans ready)
  subst other
  have estimateLayout : ResidualLayout.estimate r.residual native request.options.selection
      request.pattern request.subject = .ok (some ⟨p.workspace,0⟩) := by
    simp only [ResidualLayout.estimate,ResidualLayout.priced,ready,Except.map,space,
      Option.map_some,ResidualLayout.collectorReserve,route]
  have workingSigned := (working_le_total p).trans_lt signed
  have localRoom := (worker_room p).trans ((working_le_total p).trans room)
  have localSigned := (worker_room p).trans_lt workingSigned
  have checkLayout : ResidualLayout.precheck r.residual native request.options.selection
      request.pattern request.subject heap stack = true := by
    simp only [ResidualLayout.precheck,estimateLayout,ResidualLayout.Price.accepts,
      ResidualLayout.Price.heap,Nat.add_zero]
    exact decide_eq_true ⟨by omega,by omega,stackRoom,stackSigned⟩
  obtain ⟨layout,estimatedLayout,_,_,_,_,steps⟩ :=
    ResidualLayout.checked pubs.detail (prepare_domain ready time) checkLayout
  have layoutEq := Option.some.inj (Except.ok.inj (estimatedLayout.symm.trans estimateLayout))
  subst layout
  exact ⟨p,tree,receipt,planned,ready,room,signed,stackRoom,stackSigned,
    ResidualDrain.schedule_bound pin,pubs,phase,certified route steps (worker_room p) workingSigned⟩

end RegexRel.SourceMatch.Resource.ResidualDrainRoutes
