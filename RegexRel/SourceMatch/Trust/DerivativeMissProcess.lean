module

public import RegexRel.SourceMatch.Trust.DerivativePathProcess
public import RegexRel.SourceMatch.Resource.DerivativeMissBudget

/-! The derivative admission uses the no-clock sweep with the actual
state cap and both empty maps. The published worker may terminate
earlier on its supplied clock. The domain proof preserves earlier
admissions while the executable uses only the surveyed costs for the
derivative operand and control peaks. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.DerivativeMissProcess

open Resource
open DerivativeProcess (Rates Plan Certified fits_iff worker_room worker_le_total original_stack_room)
open DerivativeGraphBudget (refineAccount)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Domain (Receipt)
open MatchConfig (Job)
open MatchRelG3MeterWidths (DurationReading)
open MatchOrient (mode orient send worker)
open RegexConfig (Selection)
open RustParserRecursive (Parsed)
open RustPublicParsedMatch (sourceWord)
open RustResidualAlgebra (Reg)
open DerivativeOperands (controlBytes localBytes)
open ResidualLayout (inputBytes)

def heapLimit (cap : Nat) (key : Reg) (sent : String) :=
  DerivativeMissBudget.operandBytes Builtin.hashes.derivative cap key sent

def stackLimit (r : DerivativeOperands.Rates) (cap : Nat) (key : Reg) (sent : String) :=
  DerivativeMissBudget.controlPeak r Builtin.hashes.derivative cap key sent

def refinePlan (r : Rates) (native : NativeConfig) (sel : Selection) (tree : Parsed)
    (pattern subject : String) (p : Plan) : Plan :=
  let dir := mode sel.orientation
  let key := Reg.fromExpr (orient dir tree.expr)
  let sent := send dir subject
  let cap := (Anti.config (native.request pattern subject)).cap
  let misses := DerivativeMissTrace.misses Builtin.hashes.derivative cap key sent
  { p with operands := DerivativeMissBudget.priceOperands misses
           controls := DerivativeMissBudget.priceControls r.control misses }

def plan (r : Rates) (native : NativeConfig) (sel : Selection) (pattern subject : String)
    (json : Bool) (header : Nat) (tree : Parsed) : Option Plan :=
  (DerivativeGraphProcess.plan r native sel pattern subject json header tree).map
    (refinePlan r native sel tree pattern subject)

theorem plan_refines (r : Rates) (native : NativeConfig) (sel : Selection) (pattern subject : String)
    (json : Bool) (header : Nat) (tree : Parsed) :
    plan r native sel pattern subject json header tree =
      (DerivativePathProcess.plan r native sel pattern subject json header tree).map
        (refinePlan r native sel tree pattern subject) := by
  simp only [plan,DerivativePathProcess.plan,Option.map_map]; rfl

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

theorem limits_iff {r : Rates} {native : NativeConfig} {sel : Selection}
    {pattern subject : String} {json : Bool} {header heap stack : Nat} {p : Plan}
    (priced : estimate r native sel pattern subject json header = .ok (some p)) :
    precheck r native sel pattern subject json header heap stack = true ↔
      p.memory.total ≤ heap ∧ p.memory.total < 2^63 ∧ p.stack ≤ stack ∧ p.stack < 2^63 := by
  simp only [precheck,priced]
  exact fits_iff

theorem estimated {r : Rates} {native : NativeConfig} {sel : Selection}
    {pattern subject : String} {json : Bool} {header : Nat} {p : Plan} :
    estimate r native sel pattern subject json header = .ok (some p) ↔
      ∃ tree old, prepare native pattern subject = .ok tree ∧
        DerivativePathProcess.estimate r native sel pattern subject json header = .ok (some old) ∧
        p = refinePlan r native sel tree pattern subject old := by
  unfold estimate DerivativePathProcess.estimate
  by_cases chosen : worker sel.backend = .derivative
  · simp only [chosen,ite_true]
    cases prepared : prepare native pattern subject with
    | error fault => simp [Except.map]
    | ok tree =>
      simp only [Except.map,plan_refines]
      cases DerivativePathProcess.plan r native sel pattern subject json header tree with
      | none => simp
      | some old => simp [eq_comm]
  · simp [chosen]

theorem cheaper {r : Rates} {native : NativeConfig} {sel : Selection}
    {pattern subject : String} {json : Bool} {header : Nat} {p : Plan}
    (price : estimate r native sel pattern subject json header = .ok (some p)) :
    ∃ old, DerivativePathProcess.estimate r native sel pattern subject json header = .ok (some old) ∧
      p.memory.total ≤ old.memory.total ∧ p.stack ≤ old.stack := by
  obtain ⟨tree,old,ready,prior,rfl⟩ := estimated.mp price
  obtain ⟨parsed,_,prepared,_,pathEq⟩ := DerivativePathProcess.estimated.mp prior
  have same := Except.ok.inj (ready.symm.trans prepared)
  subst parsed
  have heap : (refinePlan r native sel tree pattern subject old).operands ≤ old.operands := by
    rw [pathEq]
    exact DerivativeMissBudget.operands_le_prior _ _ _ _
  have stack : (refinePlan r native sel tree pattern subject old).controls ≤ old.controls := by
    rw [pathEq]
    exact DerivativeMissBudget.controls_le_prior _ _ _ _ _
  refine ⟨old,prior,?_,?_⟩
  · have combined := max_le_max_left old.base.working (Nat.add_le_add_left heap old.layout.heap)
    change (refinePlan r native sel tree pattern subject old).memory.working ≤ old.memory.working at combined
    unfold RouteStorage.Account.total
    have unchanged : (refinePlan r native sel tree pattern subject old).base = old.base := rfl
    simp only [Plan.memory,unchanged] at combined ⊢
    omega
  · exact max_le_max_left _ (Nat.add_le_add_left stack _)

/-- Prior derivative path admissions meet both of the new limits. -/
theorem prior_admission {r : Rates} {native : NativeConfig} {sel : Selection}
    {pattern subject : String} {json : Bool} {header heap stack : Nat}
    (admitted : DerivativePathProcess.precheck r native sel pattern subject json header heap stack = true) :
    precheck r native sel pattern subject json header heap stack = true := by
  obtain ⟨old,prior,fits⟩ := DerivativePathProcess.prechecked.mp admitted
  obtain ⟨tree,_,ready,_,_⟩ := DerivativePathProcess.estimated.mp prior
  let p := refinePlan r native sel tree pattern subject old
  have planEq : estimate r native sel pattern subject json header = .ok (some p) :=
    estimated.mpr ⟨tree,old,ready,prior,rfl⟩
  obtain ⟨earlier,before,smaller,stackLe⟩ := cheaper planEq
  have same := Option.some.inj (Except.ok.inj (before.symm.trans prior))
  subst earlier
  obtain ⟨heapRoom,heapSigned,stackRoom,stackSigned⟩ := fits_iff.mp fits
  exact prechecked.mpr ⟨p,planEq,fits_iff.mpr
    ⟨smaller.trans heapRoom,smaller.trans_lt heapSigned,stackLe.trans stackRoom,stackLe.trans_lt stackSigned⟩⟩

variable {I S : Type} {files : ProcessPin.Files} {image : MatchRelA1MirDecode.Lookup}
  {request : Input} {fs : Services I S} {fmt : Format I S} {header : ByteArray}
  {native : NativeConfig} {svc : Argv.Services} {args : List String} {ns : Nat} {clock : Public.Time}
  {tree : Parsed} {receipt : Receipt}

theorem certified {r : Rates} {p : Plan} {j : Job} {clock : Public.Time} {native : NativeConfig}
    {sel : Selection} {receipt : Receipt}
    (prior : ResidualIterator.DerivativeAlt.Certified r.residual p.layout j clock native sel receipt)
    (cost :
      let key := Reg.fromExpr (orient (mode sel.orientation) receipt.analysis.tree.expr)
      let sent := send (mode sel.orientation) j.subject
      let cap := (Anti.config (native.request j.pattern j.subject)).cap
      p.operands = heapLimit cap key sent ∧ p.controls = stackLimit r.control cap key sent)
    (signed : p.memory.total < 2^63) :
    Certified r p j clock native sel receipt := by
  obtain ⟨result,cert,answer,cuts,iterations⟩ := prior
  refine ⟨result,cert,answer,cuts,?_⟩
  intro n charged
  obtain ⟨s,memo,c,move,history,index,scalar,step,suffix,call⟩ := iterations n charged
  refine ⟨s,memo,c,move,history,index,scalar,step,suffix,?_⟩
  intro absent
  obtain ⟨key,next,atKey,resolved,work⟩ := call absent
  refine ⟨key,next,atKey,resolved,work,?_⟩
  intro current slots depth adapters path
  have actual := DerivativeMissTrace.covered cert charged history scalar absent atKey
  obtain ⟨heapCharge,windows,stackCharge⟩ := DerivativeMissBudget.charged_path r.control actual path
  obtain ⟨heapCost,stackCost⟩ := cost
  unfold heapLimit at heapCost
  unfold stackLimit at stackCost
  rw [← heapCost] at heapCharge
  rw [← stackCost] at stackCharge
  have workingSigned := (worker_le_total p).trans_lt signed
  have working := worker_room p
  have allStack : p.layout.worker.comparator + p.controls ≤ p.stack := le_max_right _ _
  refine ⟨?_,?_,by omega⟩
  · intro cap capRoom
    have bytes := Nat.mul_le_mul_left MatchRelD1MirResidualLayouts.regStride capRoom
    exact ResidualLayout.input_slots (bytes.trans_lt (heapCharge.trans_lt (by omega)))
  · intro cut site
    have together := windows cut site
    rw [← heapCost] at together
    have room : p.layout.heap + inputBytes slots + localBytes cut ≤ p.memory.working := by omega
    have signedCut := room.trans_lt workingSigned
    refine ⟨room,signedCut,?_⟩
    intro cap member
    have bytes := DerivativeOperands.vector_charged member
    exact ResidualLayout.input_slots (bytes.trans_lt (by omega))

private theorem body_signed {p : Plan} (signed : p.memory.total < 2^63) :
    p.base.body < 2^63 := by
  change p.memory.body < 2^63
  unfold RouteStorage.Account.total at signed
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
      DerivativeGraphProcess.Live p tree request fs header clock ns receipt ∧
      Certified r p (request.job fs (planFor tree).states (planFor tree).edges)
        clock native request.options.selection receipt := by
  obtain ⟨p,price,fit⟩ := prechecked.mp admission
  obtain ⟨tree,old,ready,prior,eq⟩ := estimated.mp price
  obtain ⟨parsed,graph,prepared,graphPrice,pathEq⟩ := DerivativePathProcess.estimated.mp prior
  have same := Except.ok.inj (ready.symm.trans prepared)
  subst parsed
  obtain ⟨parsed,earliest,prepared,earlier,graphEq⟩ := DerivativeGraphProcess.estimated.mp graphPrice
  have same := Except.ok.inj (ready.symm.trans prepared)
  subst parsed
  obtain ⟨route,parsed,prepared,basePrice,layoutPrice,_,_⟩ := DerivativeProcess.estimated earlier
  have same := Except.ok.inj (ready.symm.trans prepared)
  subst parsed
  obtain ⟨heapRoom,heapSigned,stackRoom,stackSigned⟩ := fits_iff.mp fit
  have oldBase : earliest.base = RouteStorage.account r.phases native request.options.selection
      request.pattern request.subject request.options.json header.size tree := by
    simpa only [RouteStorage.estimate,ready,Except.map,Except.ok.injEq] using basePrice.symm
  have partition : p.base = refineAccount tree (mode request.options.selection.orientation)
      request.subject (RouteStorage.account r.phases native request.options.selection request.pattern
        request.subject request.options.json header.size tree) := by
    rw [eq,refinePlan,pathEq,DerivativePathProcess.refinePlan,graphEq,DerivativeGraphProcess.refinePlan,oldBase]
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
  have layoutEq : p.layout = earliest.layout := by rw [eq,pathEq,graphEq]; rfl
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
      let key := Reg.fromExpr (orient (mode request.options.selection.orientation) receipt.analysis.tree.expr)
      let sent := send (mode request.options.selection.orientation) request.subject
      let cap := (Anti.config (native.request request.pattern request.subject)).cap
      p.operands = heapLimit cap key sent ∧ p.controls = stackLimit r.control cap key sent := by
    rw [receiptTree,eq]
    exact ⟨rfl,rfl⟩
  have finished := ResidualIterator.DerivativeAlt.certified (r := r.residual)
    (p := p.layout) route previous
  exact ⟨p,tree,receipt,price,ready,heapRoom,heapSigned,stackRoom,stackSigned,
    DerivativeProcess.schedule_bound pin,published,⟨_,phases,partition⟩,
    DerivativeGraphProcess.live published ready ⟨r.phases,partition⟩ heapSigned,
    certified finished publicationCost heapSigned⟩

end RegexRel.SourceMatch.Trust.DerivativeMissProcess
