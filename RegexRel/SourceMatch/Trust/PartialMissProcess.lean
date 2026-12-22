module

public import RegexRel.SourceMatch.Resource.PartialCollectorBudget
public import RegexRel.SourceMatch.Resource.DerivativeGraphBudget

/-! Antimirov's priced process uses the prepared orientation and cap.
The stack bound combines the parser with the smaller of two proved
sorting limits. The heap charges the actual maximum collection padding
on top of the existing worker allowance. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.PartialMissProcess

open Resource
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Domain (Receipt)
open MatchRelG3MeterWidths (DurationReading)
open MatchConfig (Job)
open MatchOrient (mode orient send worker)
open RegexConfig (Selection)
open RustParserRecursive (Parsed)
open RustPublicParsedMatch (sourceWord)
open RustAntimirovSearch (NormalForm Plan)
open RustResidualAlgebra (Reg)
open MatchRelD1MirInit (antimirovInitial)
open MatchRelD3MemoWalk (FormMemo TermKey)
open MatchRelD3MirRawConstruct (inspectedMemo)
open Residual (Certificate Tables)
open ResidentScratch (Budget grouped)
open ResidualCheck (Iterations)
open ResidualBudget (collected regFrames)
open PartialMissBudget (misses heapExtra stackPeak)
open ResidualRoutes (Rates)

structure Quote where
  route : ResidualRoutes.Plan
  base : RouteStorage.Account
  padding : Nat
  sorting : Nat
  deriving DecidableEq, Repr

def Quote.memory (p : Quote) : RouteStorage.Account :=
  {p.base with working := max p.base.working (p.route.workspace.worker + p.padding)}

def Quote.stack (p : Quote) :=
  max p.route.workspace.parser (min p.route.workspace.comparator p.sorting)

def Quote.fits (p : Quote) (heap stack : Nat) :=
  p.memory.accepts heap && decide (p.stack ≤ stack ∧ p.stack < 2^63)

def callSets (native : NativeConfig) (sel : Selection) (tree : Parsed) (pattern subject : String) :=
  let dir := mode sel.orientation
  let expr := orient dir tree.expr
  let first := antimirovInitial (Reg.fromExpr expr) (Reg.fromExpr_normal expr)
  let cfg := Anti.config (native.request pattern subject)
  misses Builtin.hashes.partials cfg.cap first (send dir subject)

def refineQuote (r : Rates) (native : NativeConfig) (sel : Selection) (tree : Parsed)
    (pattern subject : String) (p : ResidualRoutes.Plan) : Quote :=
  let sets := callSets native sel tree pattern subject
  ⟨p,DerivativeGraphBudget.refineAccount tree (mode sel.orientation) subject p.base,
    heapExtra sets,stackPeak r.residual sets⟩

def estimate (r : Rates) (native : NativeConfig) (sel : Selection)
    (pattern subject : String) (json : Bool) (header : Nat) : Except Refusal (Option Quote) :=
  if worker sel.backend = .antimirov then
    (prepare native pattern subject).map fun tree =>
      (ResidualRoutes.plan r native sel pattern subject json header tree).map
        (refineQuote r native sel tree pattern subject)
  else .ok none

def precheck (r : Rates) (native : NativeConfig) (sel : Selection)
    (pattern subject : String) (json : Bool) (header heap stack : Nat) : Bool :=
  match estimate r native sel pattern subject json header with
  | .ok (some p) => p.fits heap stack
  | _ => false

theorem fits_iff {p : Quote} {heap stack : Nat} :
    p.fits heap stack = true ↔
      p.memory.total ≤ heap ∧ p.memory.total < 2^63 ∧ p.stack ≤ stack ∧ p.stack < 2^63 := by
  simp only [Quote.fits,Bool.and_eq_true,RouteStorage.accepts_iff,decide_eq_true_eq,and_assoc]

private theorem prechecked {r : Rates} {native : NativeConfig} {sel : Selection}
    {pattern subject : String} {json : Bool} {header heap stack : Nat} :
    precheck r native sel pattern subject json header heap stack = true ↔
      ∃ p, estimate r native sel pattern subject json header = .ok (some p) ∧ p.fits heap stack = true := by
  unfold precheck
  cases estimate r native sel pattern subject json header with
  | error => simp
  | ok found => cases found <;> simp

theorem limits_iff {r : Rates} {native : NativeConfig} {sel : Selection}
    {pattern subject : String} {json : Bool} {header heap stack : Nat} {p : Quote}
    (priced : estimate r native sel pattern subject json header = .ok (some p)) :
    precheck r native sel pattern subject json header heap stack = true ↔
      p.memory.total ≤ heap ∧ p.memory.total < 2^63 ∧ p.stack ≤ stack ∧ p.stack < 2^63 := by
  simpa only [precheck,priced] using (fits_iff (p := p) (heap := heap) (stack := stack))

theorem estimated {r : Rates} {native : NativeConfig} {sel : Selection}
    {pattern subject : String} {json : Bool} {header : Nat} {p : Quote} :
    estimate r native sel pattern subject json header = .ok (some p) ↔
      worker sel.backend = .antimirov ∧ ∃ tree old,
        prepare native pattern subject = .ok tree ∧
        ResidualDrainRoutes.estimate r native sel pattern subject json header = .ok (some old) ∧
        p = refineQuote r native sel tree pattern subject old := by
  by_cases chosen : worker sel.backend = .antimirov
  · simp only [estimate,ResidualDrainRoutes.estimate,ResidualRoutes.estimate,chosen,ite_true,true_and]
    cases ready : prepare native pattern subject with
    | error => simp [Except.map]
    | ok tree =>
      simp only [Except.map,Except.ok.injEq]
      cases ResidualRoutes.plan r native sel pattern subject json header tree with
      | none => simp
      | some plan => simp [eq_comm]
  · simp [estimate,chosen]

theorem prior_admission {r : Rates} {native : NativeConfig} {sel : Selection}
    {pattern subject : String} {json : Bool} {header heap stack : Nat}
    (admission : ResidualDrainRoutes.precheck r native sel pattern subject json header heap stack = true) :
    precheck r native sel pattern subject json header heap stack = true := by
  obtain ⟨old,before,fit⟩ := ResidualDrainRoutes.prechecked.mp admission
  obtain ⟨route,earlier⟩ := ResidualDrainRoutes.estimated.mp before
  obtain ⟨tree,ready,base,_⟩ := ResidualRoutes.estimated.mp earlier
  let p := refineQuote r native sel tree pattern subject old
  have price := estimated.mpr ⟨route,tree,old,ready,before,rfl⟩
  obtain ⟨heapRoom,heapSigned,stackRoom,stackSigned⟩ := ResidualDrainRoutes.fit_iff.mp fit
  have physical := PartialMissBudget.heap_extra_le_floor (callSets native sel tree pattern subject)
  have heapLe : p.memory.total ≤ (ResidualDrainRoutes.Plan.memory old).total := by
    have h := max_le_max_left old.base.working (Nat.add_le_add_left physical old.workspace.worker)
    have parsed := (prepare_ok.mp ready).2.1
    have graphRoom := DerivativeGraphBudget.graph_le_input native pattern tree parsed (mode sel.orientation)
    have validationRoom := DerivativeGraphBudget.validation_le_input native pattern subject tree parsed
    unfold Quote.memory ResidualDrainRoutes.Plan.memory RouteStorage.Account.total p refineQuote
    dsimp only
    rw [← base] at h ⊢
    simp only [DerivativeGraphBudget.refineAccount,RouteStorage.account] at *
    omega
  have stackLe : p.stack ≤ old.stack :=
    max_le_max_left _ (min_le_left _ _)
  exact (limits_iff price).mpr
    ⟨heapLe.trans heapRoom,heapLe.trans_lt heapSigned,stackLe.trans stackRoom,stackLe.trans_lt stackSigned⟩

def CheckedCall (r : ResidualCheck.Rates) (b : Budget) (p : Quote)
    (hash : TermKey → UInt64) (key : NormalForm) (c : Scalar) (table : Tables NormalForm TermKey Plan) : Prop :=
  ∀ entries, entries.Perm (collected (grouped hash c key table.memo)) →
    ∃ finish : ResidualBudget.Completion r.finish b hash key c table entries p.route.workspace.worker,
      ResidualLayout.SortRegions entries finish.output ∧
      ResidualDrain.Fits r.finish b hash key c table entries finish p.memory.working ∧
      ResidualIterator.Recorded r.finish b hash key c table entries finish p.memory.working ∧
      ResidualWorkspace.sortStack r entries.length 0 ≤ p.stack ∧
      ∀ a ∈ entries, ∀ b ∈ entries,
        ResidualWorkspace.sortStack r entries.length (regFrames a b) ≤ p.stack

def Certified (r : ResidualCheck.Rates) (p : Quote) (job : Job) (clock : Public.Time)
    (native : NativeConfig) (sel : Selection) (receipt : Receipt) : Prop :=
  let dir := mode sel.orientation
  let sent := send dir job.subject
  let expr := orient dir receipt.analysis.tree.expr
  let req := native.request job.pattern job.subject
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
      (Residual.formRule h) cfg.cap first sent result (CheckedCall r b p h)

private theorem calls_certified {r : ResidualCheck.Rates} {start : NormalForm} {input : String}
    {cfg : MatchRelD3MirAntimirov.Config} {samples : MatchSource.Samples}
    {limit : Nat} {out : Residual.Result NormalForm FormMemo} {hash : TermKey → UInt64} {p : Quote}
    (cert : Certificate .antimirov Residual.form Residual.edge (Residual.formRule hash)
      start input cfg samples limit out)
    (rows : (partialRows start input cfg.cap).Covers (Residual.tables out.live out.memo))
    (workerCost : p.route.workspace.worker = ResidualBudget.allowance r.finish (ResidentScratch.antimirov start input cfg.cap))
    (oldCompare : p.route.workspace.comparator = ResidualWorkspace.sortStack r
      (2 * RouteStorage.plans (ResidentScratch.antimirov start input cfg.cap))
      (RouteStorage.keyLimit (RouteStorage.plans (ResidentScratch.antimirov start input cfg.cap))))
    (pad : p.padding = heapExtra (misses hash cfg.cap start input))
    (sort : p.sorting = stackPeak r (misses hash cfg.cap start input))
    (signed : p.memory.total < 2^63) :
    ResidualLayout.CollectionCuts .antimirov Residual.form Residual.edge hash cfg.cap
      (Residual.tables out.live out.memo) (ResidentScratch.antimirov start input cfg.cap).rows ∧
    Iterations .antimirov Residual.form Residual.edge (inspectedMemo hash) (Residual.formRule hash)
      cfg.cap start input out (CheckedCall r (ResidentScratch.antimirov start input cfg.cap) p hash) := by
  let b := ResidentScratch.antimirov start input cfg.cap
  have working : p.route.workspace.worker + p.padding ≤ p.memory.working := le_max_right _ _
  have workingSigned : p.memory.working < 2^63 := by
    unfold RouteStorage.Account.total at signed
    omega
  have localSigned : ResidualBudget.allowance r.finish b < 2^63 := by
    change ResidualBudget.allowance r.finish (ResidentScratch.antimirov start input cfg.cap) < 2^63
    omega
  have localFit : ResidualBudget.accepts r.finish b p.route.workspace.worker = true :=
    ResidualBudget.accepts_iff.mpr ⟨by rw [workerCost],localSigned⟩
  have ceilingSigned : ResidualLifetime.ceiling .antimirov b.rows < 2^63 :=
    (Nat.le_add_right ..).trans_lt ((Nat.le_add_right ..).trans_lt localSigned)
  refine ⟨ResidualLayout.collection_cuts rows ceilingSigned,?_⟩
  let work := fun key c (table : Tables NormalForm TermKey Plan) =>
    RouteStorage.plans b ≥ Deep.Partial.planWords (grouped hash c key table.memo) ∧
    ∀ entries, entries.Perm (collected (grouped hash c key table.memo)) →
      Nonempty (ResidualBudget.Completion r.finish b hash key c table entries p.route.workspace.worker)
  have actual : Iterations .antimirov Residual.form Residual.edge (inspectedMemo hash)
      (Residual.formRule hash) cfg.cap start input out work := by
    apply ResidualCheck.actual_iterations cert (Residual.form_writes hash)
    intro table key c tail present charged
    exact ⟨RouteStorage.grouped_bound (c := c) cert tail present,
      fun entries order => ResidualBudget.completion r.finish _ entries cert rows tail present charged order localFit⟩
  intro n charged
  obtain ⟨s,memo,c,move,history,index,scalar,step,suffix,call⟩ := actual n charged
  refine ⟨s,memo,c,move,history,index,scalar,step,suffix,?_⟩
  intro absent
  obtain ⟨key,next,atKey,resolved,planWidth,done⟩ := call absent
  refine ⟨key,next,atKey,resolved,?_⟩
  intro entries order
  obtain ⟨finish⟩ := done entries order
  have surveyed := PartialMissBudget.covered cert charged history scalar absent atKey
  have dataPad := PartialMissBudget.pad_member surveyed order
  have dataStack := PartialMissBudget.sort_member r surveyed order
  rw [← pad] at dataPad
  rw [← sort] at dataStack
  have fits := PartialCollectorBudget.completion finish (by omega : p.route.workspace.worker +
    PartialMissBudget.padding entries.length ≤ p.memory.working) workingSigned
  have stackRoom : min p.route.workspace.comparator p.sorting ≤ p.stack := le_max_right _ _
  have oldFrames {depth : Nat} (bound : depth ≤ RouteStorage.keyLimit (RouteStorage.plans b)) :
      ResidualWorkspace.sortStack r entries.length depth ≤ p.route.workspace.comparator := by
    rw [oldCompare]
    exact ResidualWorkspace.stack_mono r finish.proven.width bound
  exact ⟨finish,ResidualLayout.partial_sort_regions finish localSigned,fits,ResidualIterator.recorded fits,
    (le_min (oldFrames (Nat.zero_le _)) dataStack.1).trans stackRoom,
    fun a member b other => (le_min (oldFrames (ResidualBudget.comparator_frames order planWidth member))
      (dataStack.2 a member b other)).trans stackRoom⟩

variable {I S : Type} {files : ProcessPin.Files} {image : MatchRelA1MirDecode.Lookup}
  {request : Input} {fs : Services I S} {fmt : Format I S} {header : ByteArray}
  {native : NativeConfig} {svc : Argv.Services} {args : List String} {ns : Nat} {clock : Public.Time}

def Live (p : Quote) (tree : Parsed) (request : Input) (fs : Services I S)
    (header : ByteArray) (clock : Public.Time) (ns : Nat) (receipt : Receipt) : Prop :=
  ∀ parser : ParserPayload, parser.Fits (scalarSlots request.pattern) →
  ∀ validator : NfaReserve.Buffers receipt.analysis.graph.states.length,
  let dir := mode request.options.selection.orientation
  let reply := Publish.answer request fs (planFor tree).states (planFor tree).edges clock ns receipt
  parser.bytes + retainedAstBytes tree.expr + builderBytes tree +
    (Build.payload receipt.analysis.graph.states +
      (if dir = .reversed then Build.payload (MatchArena.routedGraph receipt.analysis.graph dir).states else 0)) +
    (request.subject.utf8ByteSize + (send dir request.subject).utf8ByteSize +
      4 * (sourceWord (send dir request.subject)).length) +
    (validator.bytes + request.subject.utf8ByteSize + 11) + p.memory.working +
    2 * (Publish.bytes request reply).size +
    2 * (header ++ Publish.bytes request reply).size ≤ p.memory.total

private theorem live {tree : Parsed} {p : Quote} {receipt : Receipt} {r : Rates}
    (published : Publish.Published files (planFor tree).states (planFor tree).edges
      clock ns svc args request fs fmt native header receipt)
    (ready : prepare native request.pattern request.subject = .ok tree)
    (partition : p.base = DerivativeGraphBudget.account r.phases native request.options.selection
      request.pattern request.subject request.options.json header.size tree)
    (signed : p.memory.total < 2^63) :
    Live p tree request fs header clock ns receipt := by
  intro parser fits buffers
  have start := parser_payload fits
  have retained := retained_ast_from_prepare ready
  have subject := RouteStorage.fits_subject request.options.selection request.subject
  have bounds := DerivativeGraphBudget.payload rfl ready published.detail
  have graphs := bounds.2.1
  have validator := bounds.2.2.2 buffers
  change buffers.bytes + request.subject.utf8ByteSize + 11 ≤
    DerivativeGraphBudget.validation tree request.subject at validator
  have small : p.memory.body < 2^63 := by
    unfold RouteStorage.Account.total at signed
    omega
  change p.base.body < 2^63 at small
  rw [partition] at small
  change RouteStorage.body request.options.selection request.options.json request.subject < 2^63 at small
  have encoded := RouteStorage.wire published (prepare_ok.mp ready).2.2.2.2 small
  dsimp only at encoded ⊢
  have body := encoded
  rw [ByteArray.size_append] at body
  have bodyRoom := Nat.le_of_add_le_add_left body
  unfold Quote.memory RouteStorage.Account.total
  rw [partition]
  simp only [DerivativeGraphBudget.account] at *
  omega

set_option maxHeartbeats 1500000 in
theorem process {r : Rates} {heap stack : Nat}
    (pin : ProcessPin.load files = some image)
    (ordinary : Argv.Ordinary svc args request)
    (startup : Config.startup request fs fmt = .ok (native,header))
    (admission : precheck r native request.options.selection request.pattern request.subject
      request.options.json header.size heap stack = true)
    (time : clock.Valid request.subject.length) (rendered : DurationReading ns) :
    ∃ p tree receipt,
      estimate r native request.options.selection request.pattern request.subject
        request.options.json header.size = .ok (some p) ∧
      prepare native request.pattern request.subject = .ok tree ∧
      p.memory.total ≤ heap ∧ p.memory.total < 2^63 ∧ p.stack ≤ stack ∧ p.stack < 2^63 ∧
      ResidualDrain.pinnedSchedule files.builtin.publicFiles.nfa.mir = true ∧
      Publish.Published files (planFor tree).states (planFor tree).edges
        clock ns svc args request fs fmt native header receipt ∧
      RouteStorage.Phases r.phases files request fs native header clock ns tree p.route.base receipt ∧
      Live p tree request fs header clock ns receipt ∧
      Certified r.residual p (request.job fs (planFor tree).states (planFor tree).edges)
        clock native request.options.selection receipt := by
  obtain ⟨p,price,fit⟩ := prechecked.mp admission
  obtain ⟨route,tree,prior,ready,oldPrice,eq⟩ := estimated.mp price
  obtain ⟨_,before⟩ := ResidualDrainRoutes.estimated.mp oldPrice
  obtain ⟨parsed,parsedReady,base,space⟩ := ResidualRoutes.estimated.mp before
  have same := Except.ok.inj (ready.symm.trans parsedReady)
  subst parsed
  obtain ⟨heapRoom,heapSigned,stackRoom,stackSigned⟩ := fits_iff.mp fit
  have partition : p.base = DerivativeGraphBudget.account r.phases native request.options.selection
      request.pattern request.subject request.options.json header.size tree := by
    rw [eq,refineQuote,DerivativeGraphBudget.account_eq,← base]
  have signedBody : p.base.body < 2^63 := by
    change p.memory.body < 2^63
    unfold RouteStorage.Account.total at heapSigned
    omega
  have domain := prepare_domain ready time
  have parsed := (prepare_ok.mp ready).2.1
  have admitted := (Parse.on_success _ _ _ ((Parse.run_ok ..).mpr parsed)).grammar
  obtain ⟨receipt,published,_⟩ := match_process_source_qualified (states := (planFor tree).states)
    (edges := (planFor tree).edges) pin ordinary startup domain admitted rendered
  have phase := RouteStorage.phases (l := r.phases) pin published ready time
    (by rw [partition] at signedBody; exact signedBody)
  have receiptTree := Except.ok.inj (published.detail.ideal.1.symm.trans parsed)
  have phases : RouteStorage.Phases r.phases files request fs native header clock ns tree p.route.base receipt := by
    rw [eq,refineQuote,← base]
    exact phase
  obtain ⟨result,cert,rows,answer⟩ := routed_partial_rows published.detail domain route
  refine ⟨p,tree,receipt,price,ready,heapRoom,heapSigned,stackRoom,stackSigned,
    ResidualDrain.schedule_bound pin,published,phases,live (r := r) published ready partition heapSigned,result,cert,answer,?_⟩
  simp only [ResidualWorkspace.selectedPlan,route,Option.some.injEq] at space
  apply calls_certified cert rows _ _ _ _ heapSigned
  · rw [eq,refineQuote,← space,receiptTree]
    rfl
  · rw [eq,refineQuote,← space,receiptTree]
    rfl
  · rw [eq,refineQuote,receiptTree]
    rfl
  · rw [eq,refineQuote,receiptTree]
    rfl

end RegexRel.SourceMatch.Trust.PartialMissProcess
