module

public import RegexRel.SourceMatch.Trust.DerivativeProcess
public import RegexRel.SourceMatch.Resource.DerivativeGraphBudget

/-! Post-parse charging for the derivative Match route. The old and new
plans use the same resolver and frame bounds. The revised graph and
validator charges use the prepared tree. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.DerivativeGraphProcess

open Resource
open DerivativeProcess (Rates Plan Certified fits_iff worker_room worker_le_total original_stack_room)
open DerivativeGraphBudget (refineAccount)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Domain (Receipt)
open MatchRelG3MeterWidths (DurationReading)
open MatchOrient (mode send worker)
open RegexConfig (Selection)
open RustParserRecursive (Parsed)
open RustPublicParsedMatch (sourceWord)

def refinePlan (tree : Parsed) (sel : Selection) (subject : String) (p : Plan) : Plan :=
  { p with base := refineAccount tree (mode sel.orientation) subject p.base }

def plan (r : Rates) (native : NativeConfig) (sel : Selection) (pattern subject : String)
    (json : Bool) (header : Nat) (tree : Parsed) : Option Plan :=
  let b := DerivativeProcess.budget native sel pattern subject tree
  (ResidualLayout.priced r.residual native sel pattern subject tree).map fun layout =>
    ⟨DerivativeGraphBudget.account r.phases native sel pattern subject json header tree,layout,
      DerivativeOperands.heapBytes b.key (ResidualWorkspace.derivativeWidth b),
      DerivativeOperands.stackBytes r.control b.key⟩

theorem plan_refines (r : Rates) (native : NativeConfig) (sel : Selection) (pattern subject : String)
    (json : Bool) (header : Nat) (tree : Parsed) :
    plan r native sel pattern subject json header tree =
      (DerivativeProcess.plan r native sel pattern subject json header tree).map
        (refinePlan tree sel subject) := by
  simp only [plan,DerivativeProcess.plan,Option.map_map]
  rfl

def estimate (r : Rates) (native : NativeConfig) (sel : Selection) (pattern subject : String)
    (json : Bool) (header : Nat) : Except Refusal (Option Plan) :=
  if worker sel.backend = .derivative then
    (prepare native pattern subject).map (plan r native sel pattern subject json header)
  else .ok none

def precheck (r : Rates) (native : NativeConfig) (sel : Selection) (pattern subject : String)
    (json : Bool) (header heap stack : Nat) : Bool :=
  match estimate r native sel pattern subject json header with
  | .ok (some p) => p.fits heap stack
  | _ => false

theorem prechecked {r : Rates} {native : NativeConfig} {sel : Selection}
    {pattern subject : String} {json : Bool} {header heap stack : Nat} :
    precheck r native sel pattern subject json header heap stack = true ↔
      ∃ p, estimate r native sel pattern subject json header = .ok (some p) ∧ p.fits heap stack = true := by
  unfold precheck
  cases estimate r native sel pattern subject json header with
  | error => simp
  | ok found => cases found <;> simp

theorem estimated {r : Rates} {native : NativeConfig} {sel : Selection}
    {pattern subject : String} {json : Bool} {header : Nat} {p : Plan} :
    estimate r native sel pattern subject json header = .ok (some p) ↔
      ∃ tree old, prepare native pattern subject = .ok tree ∧
        DerivativeProcess.estimate r native sel pattern subject json header = .ok (some old) ∧
        p = refinePlan tree sel subject old := by
  unfold estimate DerivativeProcess.estimate
  by_cases chosen : worker sel.backend = .derivative
  · simp only [chosen,ite_true]
    cases prepared : prepare native pattern subject with
    | error fault => simp [Except.map]
    | ok tree =>
      simp only [Except.map,plan_refines]
      cases DerivativeProcess.plan r native sel pattern subject json header tree with
      | none => simp
      | some old => simp [eq_comm]
  · simp [chosen]

theorem cheaper {r : Rates} {native : NativeConfig} {sel : Selection}
    {pattern subject : String} {json : Bool} {header : Nat} {p : Plan}
    (price : estimate r native sel pattern subject json header = .ok (some p)) :
    ∃ old, DerivativeProcess.estimate r native sel pattern subject json header = .ok (some old) ∧
      p.memory.total ≤ old.memory.total ∧ p.stack = old.stack := by
  obtain ⟨tree,old,ready,prior,rfl⟩ := estimated.mp price
  obtain ⟨_,parsed,prepared,base,_,_⟩ := DerivativeProcess.estimated prior
  have same := Except.ok.inj (ready.symm.trans prepared)
  subst parsed
  have baseEq : old.base = RouteStorage.account r.phases native sel pattern subject json header tree := by
    simpa only [RouteStorage.estimate,ready,Except.map,Except.ok.injEq] using base.symm
  have read := (prepare_ok.mp ready).2.1
  have graphs := DerivativeGraphBudget.graph_le_input native pattern tree read (mode sel.orientation)
  have validates := DerivativeGraphBudget.validation_le_input native pattern subject tree read
  refine ⟨old,prior,?_,rfl⟩
  unfold Plan.memory RouteStorage.Account.total refinePlan
  simp only
  rw [baseEq]
  unfold refineAccount RouteStorage.account
  dsimp only
  omega

/-- A budget admitted by the earlier checker remains admissible. -/
theorem prior_admission {r : Rates} {native : NativeConfig} {sel : Selection}
    {pattern subject : String} {json : Bool} {header heap stack : Nat}
    (admitted : DerivativeProcess.precheck r native sel pattern subject json header heap stack = true) :
    precheck r native sel pattern subject json header heap stack = true := by
  obtain ⟨old,prior,fits⟩ := DerivativeProcess.prechecked.mp admitted
  obtain ⟨_,tree,ready,_,_,_⟩ := DerivativeProcess.estimated prior
  let p := refinePlan tree sel subject old
  have planEq : estimate r native sel pattern subject json header = .ok (some p) :=
    estimated.mpr ⟨tree,old,ready,prior,rfl⟩
  obtain ⟨earlier,before,smaller,sameStack⟩ := cheaper planEq
  have same := Option.some.inj (Except.ok.inj (before.symm.trans prior))
  subst earlier
  obtain ⟨heapRoom,heapSigned,stackRoom,stackSigned⟩ := fits_iff.mp fits
  exact prechecked.mpr ⟨p,planEq,fits_iff.mpr
    ⟨smaller.trans heapRoom,smaller.trans_lt heapSigned,(by simpa only [sameStack] using stackRoom),(by simpa only [sameStack] using stackSigned)⟩⟩

variable {I S : Type} {files : ProcessPin.Files} {image : MatchRelA1MirDecode.Lookup}
  {request : Input} {fs : Services I S} {fmt : Format I S} {header : ByteArray}
  {native : NativeConfig} {svc : Argv.Services} {args : List String} {ns : Nat} {clock : Public.Time}
  {tree : Parsed} {receipt : Receipt}

private theorem body_signed {p : Plan} (signed : p.memory.total < 2^63) :
    p.base.body < 2^63 := by
  change p.memory.body < 2^63
  unfold RouteStorage.Account.total at signed
  omega

def Live (p : Plan) (tree : Parsed) (request : Input) (fs : Services I S)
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

theorem live {p : Plan}
    (published : Publish.Published files (planFor tree).states (planFor tree).edges
      clock ns svc args request fs fmt native header receipt)
    (ready : prepare native request.pattern request.subject = .ok tree)
    (partition : ∃ l, p.base = refineAccount tree (mode request.options.selection.orientation) request.subject
      (RouteStorage.account l native request.options.selection request.pattern request.subject
        request.options.json header.size tree))
    (signed : p.memory.total < 2^63) :
    Live p tree request fs header clock ns receipt := by
  intro parser fits buffers
  obtain ⟨l,partition⟩ := partition
  have start := parser_payload fits
  have retained := retained_ast_from_prepare ready
  have subject := RouteStorage.fits_subject request.options.selection request.subject
  have bounds := DerivativeGraphBudget.payload rfl ready published.detail
  have graphs := bounds.2.1
  have validator := bounds.2.2.2 buffers
  change buffers.bytes + request.subject.utf8ByteSize + 11 ≤
    DerivativeGraphBudget.validation tree request.subject at validator
  have small := body_signed signed
  rw [partition] at small
  change RouteStorage.body request.options.selection request.options.json request.subject < 2^63 at small
  have encoded := RouteStorage.wire published (prepare_ok.mp ready).2.2.2.2 small
  dsimp only at encoded ⊢
  have body := encoded
  rw [ByteArray.size_append] at body
  have bodyRoom := Nat.le_of_add_le_add_left body
  unfold Plan.memory RouteStorage.Account.total
  rw [partition]
  simp only [refineAccount,RouteStorage.account] at *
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
      DerivativeProcess.pinnedSchedule files.builtin.publicFiles.nfa.mir = true ∧
      Publish.Published files (planFor tree).states (planFor tree).edges
        clock ns svc args request fs fmt native header receipt ∧
      (∃ old,
        RouteStorage.Phases r.phases files request fs native header clock ns tree old receipt ∧
        p.base = refineAccount tree (mode request.options.selection.orientation) request.subject old) ∧
      Live p tree request fs header clock ns receipt ∧
      Certified r p (request.job fs (planFor tree).states (planFor tree).edges)
        clock native request.options.selection receipt := by
  obtain ⟨p,price,fit⟩ := prechecked.mp admission
  obtain ⟨tree,old,ready,prior,eq⟩ := estimated.mp price
  obtain ⟨route,parsed,prepared,basePrice,layoutPrice,cost⟩ := DerivativeProcess.estimated prior
  have same := Except.ok.inj (ready.symm.trans prepared)
  subst parsed
  obtain ⟨heapRoom,heapSigned,stackRoom,stackSigned⟩ := fits_iff.mp fit
  have oldBase : old.base = RouteStorage.account r.phases native request.options.selection
      request.pattern request.subject request.options.json header.size tree := by
    simpa only [RouteStorage.estimate,ready,Except.map,Except.ok.injEq] using basePrice.symm
  have partition : p.base = refineAccount tree (mode request.options.selection.orientation)
      request.subject (RouteStorage.account r.phases native request.options.selection request.pattern
        request.subject request.options.json header.size tree) := by
    rw [eq,refinePlan,oldBase]
  have small := body_signed heapSigned
  rw [partition] at small
  change RouteStorage.body request.options.selection request.options.json request.subject < 2^63 at small
  have domain := prepare_domain ready time
  have parsed := (prepare_ok.mp ready).2.1
  have admitted := (Parse.on_success _ _ _ ((Parse.run_ok ..).mpr parsed)).grammar
  obtain ⟨receipt,published,_⟩ := match_process_source_qualified (states := (planFor tree).states)
    (edges := (planFor tree).edges) pin ordinary startup domain admitted rendered
  have phases := RouteStorage.phases (l := r.phases) pin published ready time small
  have receiptTree := Except.ok.inj (published.detail.ideal.1.symm.trans parsed)
  have layoutLe := (Nat.le_add_right p.layout.heap p.operands).trans
    ((worker_room p).trans (worker_le_total p))
  have layoutEq : p.layout = old.layout := by rw [eq]; rfl
  have layoutPrice' :
      ResidualLayout.estimate r.residual native request.options.selection request.pattern request.subject =
        .ok (some p.layout) := layoutEq.symm ▸ layoutPrice
  have layoutCheck : ResidualLayout.precheck r.residual native request.options.selection
      request.pattern request.subject heap stack = true := by
    simp only [ResidualLayout.precheck,layoutPrice',ResidualLayout.Price.accepts]
    exact decide_eq_true ⟨layoutLe.trans heapRoom,layoutLe.trans_lt heapSigned,
      (original_stack_room p).trans stackRoom,(original_stack_room p).trans_lt stackSigned⟩
  obtain ⟨layout,selected,_,_,_,_,previous⟩ :=
    ResidualLayout.checked (r := r.residual) (heap := heap) (stack := stack)
      published.detail domain layoutCheck
  have sameLayout := Option.some.inj (Except.ok.inj (selected.symm.trans layoutPrice'))
  rw [sameLayout] at previous
  have publicationCost :
      let b := DerivativeProcess.budget native request.options.selection request.pattern request.subject
        receipt.analysis.tree
      p.operands = DerivativeOperands.heapBytes b.key (ResidualWorkspace.derivativeWidth b) ∧
      p.controls = DerivativeOperands.stackBytes r.control b.key := by
    rw [receiptTree,eq]
    exact cost
  have finished := ResidualIterator.DerivativeAlt.certified (r := r.residual)
    (p := p.layout) route previous
  exact ⟨p,tree,receipt,price,ready,heapRoom,heapSigned,stackRoom,stackSigned,
    DerivativeProcess.schedule_bound pin,published,⟨_,phases,partition⟩,
    live published ready ⟨r.phases,partition⟩ heapSigned,
    DerivativeProcess.certified finished publicationCost heapSigned⟩

end RegexRel.SourceMatch.Trust.DerivativeGraphProcess
