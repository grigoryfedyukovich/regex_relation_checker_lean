module

public import RegexRel.SourceMatch.Resource.DerivativeOperands

/-! The derivative process prices the recursive operand blocks and
control frames before execution, using the parsed and routed input.
The publication theorem uses the same input and same receipt as the
residual journal. Rates for native frames and the allocator policy
remain platform conditions. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.DerivativeProcess

open Resource
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Domain (Receipt)
open MatchRelG3MeterWidths (DurationReading)
open MatchOrient (mode orient send worker)
open MatchConfig (Job)
open RegexConfig (Selection)
open RustParserRecursive (Parsed)
open RustPublicParsedMatch (sourceWord)
open RustResidualAlgebra (Reg)
open MatchRelD2Steps (MemoKey)
open MatchRelD2MirDerivative (recursiveMemoWithConstructs)
open Residual (Certificate Tables)
open ResidualCheck (Iterations)
open ResidualWorkspace (derivativeWidth)
open ResidualLayout (inputBytes)
open DerivativeOperands (Path Sites localBytes controlBytes)
open ResidualIterator.DerivativeAlt (FinishedCalls)

def schedule : List PublicPin.Body :=
  [BuiltinPin.pin36294, BuiltinPin.pin36702, BuiltinPin.pin70363, BuiltinPin.pin70558]

def pinnedSchedule (mir : ByteArray) := PublicPin.checkImage mir schedule

theorem schedule_in_pin {b : PublicPin.Body} (h : b ∈ schedule) :
    b ∈ BuiltinPin.pinBodies := by
  simp only [schedule,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact List.mem_of_getElem? (i := 48) rfl
  · exact List.mem_of_getElem? (i := 49) rfl
  · exact List.mem_of_getElem? (i := 82) rfl
  · exact List.mem_of_getElem? (i := 83) rfl

theorem schedule_bound {files : ProcessPin.Files} {image : MatchRelA1MirDecode.Lookup}
    (pin : ProcessPin.load files = some image) :
    pinnedSchedule files.builtin.publicFiles.nfa.mir = true := by
  obtain ⟨source,utf8,details⟩ := (BuiltinPin.load_iff.mp (ProcessPin.builtin_bound pin)).1
  exact PublicPin.image_iff.mpr ⟨source,utf8,fun b member => details b (schedule_in_pin member)⟩

/-- The derivative map's trusted-length instantiation takes its
reservation before its fold invokes the recursive callback. A suffix
copy uses the actual slice length. The check supplements the pinned
first-party MIR with the selected library instructions. -/
def libraryChecks : List (String × List String) :=
  let reg := "regexrel::residual::Reg"
  let vec := "alloc::vec::Vec<" ++ reg ++ ">"
  let slice := "core::slice::iter::Iter<" ++ reg ++ ">"
  let callback := "<" ++ reg ++ ">::derivative::{closure#0}"
  let map := "core::iter::adapters::map::Map<" ++ slice ++ ", " ++ callback ++ ">"
  let iter := "core::iter::traits::iterator::Iterator"
  let collect := "<" ++ map ++ " as " ++ iter ++ ">::collect::<" ++ vec ++ ">"
  let fromIter := "<" ++ vec ++ " as core::iter::traits::collect::FromIterator<" ++ reg ++
    ">>::from_iter::<" ++ map ++ ">"
  let dispatch := "<" ++ vec ++ " as alloc::vec::spec_from_iter::SpecFromIter<" ++ reg ++
    ", " ++ map ++ ">>::from_iter"
  let trusted := "<" ++ vec ++ " as alloc::vec::spec_from_iter_nested::SpecFromIterNested<" ++ reg ++
    ", " ++ map ++ ">>::from_iter"
  let extend := "<" ++ vec ++ " as alloc::vec::spec_extend::SpecExtend<" ++ reg ++ ", " ++ map ++
    ">>::spec_extend"
  let trustedExtend := "<" ++ vec ++ ">::extend_trusted::<" ++ map ++ ">"
  let mapHint := "<" ++ map ++ " as " ++ iter ++ ">::size_hint"
  let sliceHint := "<" ++ slice ++ " as " ++ iter ++ ">::size_hint"
  let mapFold := "core::iter::adapters::map::map_fold::<&" ++ reg ++ ", " ++ reg ++
    ", (), " ++ callback ++ ", " ++ iter ++ "::for_each::call<" ++ reg ++
    ", " ++ (trustedExtend.replace "::extend_trusted::<" "::extend_trusted<") ++ "::{closure#0}>::{closure#0}>::{closure#0}"
  [
    ("; <" ++ reg ++ ">::derivative", [
      collect,"<" ++ reg ++ ">::alt",
      "(i64 8, i64 16)", "%_46 = call ptr",
      "ptr align 8 %parts, i64 1", "<[" ++ reg ++ "]>::to_vec",
      "(i64 8, i64 16)","%_28 = call ptr",
      "(i64 8, i64 16)","%_34 = call ptr"]),
    ("; " ++ collect, [fromIter]),
    ("; " ++ fromIter, [dispatch]),
    ("; " ++ dispatch, [trusted]),
    ("; " ++ trusted, [
      mapHint,"%upper = load i64, ptr %6, align 8",
      "(i64 %upper, i64 8, i64 8)", "store i64 0, ptr %9, align 8", extend]),
    ("; " ++ mapHint, [sliceHint]),
    ("; " ++ sliceHint, [
      "%3 = sub nuw i64 %1, %2", "%4 = udiv exact i64 %3, 8",
      "store i64 %4, ptr %exact, align 8", "store i64 %_7, ptr %_0, align 8",
      "store i64 1, ptr %5, align 8", "store i64 %_8.1, ptr %6, align 8"]),
    ("; " ++ extend, [trustedExtend]),
    ("; " ++ trustedExtend, [
      mapHint,"%additional = load i64, ptr %8, align 8",
      "ptr align 8 %self, i64 %additional", ">::for_each::"]),
    ("; <" ++ vec ++ ">::reserve", [
      "%len = load i64, ptr %0, align 8", "%_9 = sub i64 %1, %len",
      "%_7 = icmp ugt i64 %additional, %_9", "br i1 %_7, label %bb1, label %bb2",
      "bb2:", "ret void", "bb1:", "i64 %len, i64 %additional, i64 8, i64 8"]),
    ("; " ++ mapFold, [
      "; call " ++ callback, "%_7 = call ptr", "br label %bb1",
      "bb1:", ">::{closure#0}", "ptr %_7"]),
    ("; <[" ++ reg ++ "]>::to_vec", ["<" ++ reg ++ " as <[_]>::to_vec_in::ConvertVec>"]),
    ("; <" ++ reg ++ " as <[_]>::to_vec_in::ConvertVec>::to_vec::<alloc::alloc::Global>", [
      "(i64 %s.1, i64 8, i64 8)", "store i64 0, ptr %3, align 8",
      "getelementptr inbounds nuw ptr, ptr %s.0, i64 %s.1",
      "<" ++ reg ++ " as core::clone::Clone>::clone"])
  ]

def libraryShape (llvm : String) : Bool :=
  let rows := Artifact.rows llvm
  libraryChecks.all fun (title,pieces) =>
    match ResidualIterator.captureBody rows title with
    | none => false
    | some body => ResidualIterator.captureOrdered body pieces

def libraryExcerpt (llvm : String) : String :=
  let rows := Artifact.rows llvm
  Artifact.join (libraryChecks.flatMap fun (title,_) =>
    match ResidualIterator.captureBody rows title with
    | none => []
    | some body => title :: body ++ ["}"])

structure Rates where
  phases : RouteStorage.Rates
  residual : ResidualCheck.Rates
  control : DerivativeOperands.Rates

def budget (native : NativeConfig) (sel : Selection) (pattern subject : String) (tree : Parsed) :=
  let dir := mode sel.orientation
  ResidentScratch.derivative (Reg.fromExpr (orient dir tree.expr))
    (send dir subject) (Anti.config (native.request pattern subject)).cap

structure Plan where
  base : RouteStorage.Account
  layout : ResidualLayout.Price
  operands : Nat
  controls : Nat
  deriving DecidableEq, Repr

def Plan.memory (p : Plan) : RouteStorage.Account :=
  {p.base with working := max p.base.working (p.layout.heap + p.operands)}

def Plan.stack (p : Plan) :=
  max p.layout.worker.parser (p.layout.worker.comparator + p.controls)

def Plan.fits (p : Plan) (heap stack : Nat) :=
  p.memory.accepts heap && decide (p.stack ≤ stack ∧ p.stack < 2^63)

theorem fits_iff {p : Plan} {heap stack : Nat} :
    p.fits heap stack = true ↔
      p.memory.total ≤ heap ∧ p.memory.total < 2^63 ∧ p.stack ≤ stack ∧ p.stack < 2^63 := by
  simp only [Plan.fits,Bool.and_eq_true,RouteStorage.accepts_iff,decide_eq_true_eq,and_assoc]

theorem base_room (p : Plan) : p.base.total ≤ p.memory.total := by
  have room := le_max_left p.base.working (p.layout.heap + p.operands)
  unfold Plan.memory RouteStorage.Account.total
  dsimp only
  omega

theorem worker_room (p : Plan) : p.layout.heap + p.operands ≤ p.memory.working :=
  le_max_right _ _

theorem worker_le_total (p : Plan) : p.memory.working ≤ p.memory.total := by
  unfold RouteStorage.Account.total
  omega

theorem original_stack_room (p : Plan) : p.layout.worker.stack ≤ p.stack := by
  apply max_le_max_left
  exact Nat.le_add_right ..

def plan (r : Rates) (native : NativeConfig) (sel : Selection) (pattern subject : String)
    (json : Bool) (header : Nat) (tree : Parsed) : Option Plan :=
  let b := budget native sel pattern subject tree
  (ResidualLayout.priced r.residual native sel pattern subject tree).map fun layout =>
    ⟨RouteStorage.account r.phases native sel pattern subject json header tree,layout,
      DerivativeOperands.heapBytes b.key (derivativeWidth b),DerivativeOperands.stackBytes r.control b.key⟩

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

theorem estimated {r : Rates} {native : NativeConfig} {sel : Selection} {pattern subject : String}
    {json : Bool} {header : Nat} {p : Plan}
    (price : estimate r native sel pattern subject json header = .ok (some p)) :
    worker sel.backend = .derivative ∧ ∃ tree,
      prepare native pattern subject = .ok tree ∧
      RouteStorage.estimate r.phases native sel pattern subject json header = .ok p.base ∧
      ResidualLayout.estimate r.residual native sel pattern subject = .ok (some p.layout) ∧
      let b := budget native sel pattern subject tree
      p.operands = DerivativeOperands.heapBytes b.key (derivativeWidth b) ∧
      p.controls = DerivativeOperands.stackBytes r.control b.key := by
  unfold estimate at price
  split at price
  next route =>
    refine ⟨route,?_⟩
    cases ready : prepare native pattern subject with
    | error => simp [ready,Except.map] at price
    | ok tree =>
      cases localPlan : ResidualLayout.priced r.residual native sel pattern subject tree with
      | none => simp [ready,Except.map,plan,localPlan] at price
      | some layout =>
        simp only [ready,Except.map,plan,localPlan,Option.map_some,Except.ok.injEq,
          Option.some.injEq] at price
        subst p
        exact ⟨tree,rfl,by simp [RouteStorage.estimate,ready,Except.map],
          by simp [ResidualLayout.estimate,ready,Except.map,localPlan],rfl,rfl⟩
  next => simp at price

/-- At each reached outer miss the prior constructor result and sort
testimony is retained. The additional bounds include the derivative's
suspended operand storage and all normal local constructor cuts. -/
def Calls (r : Rates) (p : Plan) (b : ResidentScratch.Budget)
    (hash : MemoKey → UInt64) (key : Reg) (c : Scalar) (table : Tables Reg MemoKey Reg) : Prop :=
  FinishedCalls r.residual p.layout b hash key c table ∧
  ∀ current slots depth adapters, Path key current slots depth adapters →
    (∀ cap ≤ slots, ∀ i < cap,
      MatchRelD1MirResidualLayouts.regStride * i % MatchRelD1MirResidualLayouts.regStrideAlign = 0 ∧
      MatchRelD1MirResidualLayouts.regStride * i + MatchRelD1MirResidualLayouts.regStride ≤ inputBytes cap ∧
      MatchRelD1MirResidualLayouts.regStride * i + MatchRelD1MirResidualLayouts.regStride < 2^63) ∧
    (∀ cut, Sites c current cut →
      p.layout.heap + inputBytes slots + localBytes cut ≤ p.memory.working ∧
      p.layout.heap + inputBytes slots + localBytes cut < 2^63 ∧
      ∀ cap ∈ DerivativeOperands.vectors cut, ∀ i < cap,
        MatchRelD1MirResidualLayouts.regStride * i % MatchRelD1MirResidualLayouts.regStrideAlign = 0 ∧
        MatchRelD1MirResidualLayouts.regStride * i + MatchRelD1MirResidualLayouts.regStride ≤ inputBytes cap ∧
        MatchRelD1MirResidualLayouts.regStride * i + MatchRelD1MirResidualLayouts.regStride < 2^63) ∧
    controlBytes r.control depth adapters + r.control.constructorFrames + r.control.iteratorFrames +
      p.layout.worker.comparator ≤ p.stack

def Certified (r : Rates) (p : Plan) (j : Job)
    (clock : Public.Time) (native : NativeConfig) (sel : Selection) (receipt : Receipt) : Prop :=
  let dir := mode sel.orientation
  let sent := send dir j.subject
  let expr := orient dir receipt.analysis.tree.expr
  let key := Reg.fromExpr expr
  let req := native.request j.pattern j.subject
  let cfg := Anti.config req
  let b := budget native sel j.pattern j.subject receipt.analysis.tree
  let h := Builtin.hashes.derivative
  ∃ result,
    Certificate .brzozowski Residual.reg Residual.edge (Residual.derivativeRule h)
      key sent cfg clock.worker (MatchRelD1MirCallKeyBudget.derivativeRouteCharge key sent) result ∧
    MatchOrient.receive dir (Brzo.answer clock.worker expr sent req) = receipt.analysis.raw ∧
    ResidualLayout.CollectionCuts .brzozowski Residual.reg Residual.edge h cfg.cap
      (Residual.tables result.live result.memo) b.rows ∧
    Iterations .brzozowski Residual.reg Residual.edge (recursiveMemoWithConstructs h)
      (Residual.derivativeRule h) cfg.cap key sent result (Calls r p b h)

theorem certified {r : Rates} {p : Plan} {j : Job} {clock : Public.Time} {native : NativeConfig}
    {sel : Selection} {receipt : Receipt}
    (prior : ResidualIterator.DerivativeAlt.Certified r.residual p.layout j clock native sel receipt)
    (cost : let b := budget native sel j.pattern j.subject receipt.analysis.tree
      p.operands = DerivativeOperands.heapBytes b.key (derivativeWidth b) ∧
      p.controls = DerivativeOperands.stackBytes r.control b.key)
    (signed : p.memory.total < 2^63) :
    Certified r p j clock native sel receipt := by
  let b := budget native sel j.pattern j.subject receipt.analysis.tree
  obtain ⟨result,cert,answer,cuts,iterations⟩ := prior
  refine ⟨result,cert,answer,cuts,?_⟩
  intro n charged
  obtain ⟨s,memo,c,move,history,index,scalar,step,suffix,call⟩ := iterations n charged
  refine ⟨s,memo,c,move,history,index,scalar,step,suffix,?_⟩
  intro absent
  obtain ⟨key,next,atKey,resolved,work⟩ := call absent
  refine ⟨key,next,atKey,resolved,work,?_⟩
  intro current slots depth adapters path
  have present := List.mem_of_getElem? atKey
  have normal := cert.last.keys key ((ResidentScratch.writes_keep suffix).1.subset present)
  have small : Deep.words key ≤ b.key :=
    ideal_key_bound _ Deep.words _ _ (ResidentScratch.state_reachable cert suffix present)
  obtain ⟨heapCharge,stackCharge⟩ := DerivativeOperands.path_paid r.control small path
  have workingSigned := (worker_le_total p).trans_lt signed
  have working := worker_room p
  obtain ⟨heapCost,stackCost⟩ := cost
  change p.operands = DerivativeOperands.heapBytes b.key (derivativeWidth b) at heapCost
  change p.controls = DerivativeOperands.stackBytes r.control b.key at stackCost
  have operandRoom : inputBytes slots ≤ p.operands := by
    rw [heapCost]
    exact heapCharge.trans (Nat.le_add_right ..)
  have allStack : p.layout.worker.comparator + p.controls ≤ p.stack := le_max_right _ _
  refine ⟨?_,?_,by omega⟩
  · intro cap capRoom
    have bytes := Nat.mul_le_mul_left MatchRelD1MirResidualLayouts.regStride capRoom
    exact ResidualLayout.input_slots (bytes.trans_lt (operandRoom.trans_lt (by omega)))
  · intro cut site
    have together := (DerivativeOperands.window_paid small normal path r.control site).1
    rw [← heapCost] at together
    have room : p.layout.heap + inputBytes slots + localBytes cut ≤ p.memory.working := by omega
    have signedCut := room.trans_lt workingSigned
    refine ⟨room,signedCut,?_⟩
    intro cap member
    have bytes := DerivativeOperands.vector_charged member
    exact ResidualLayout.input_slots (bytes.trans_lt (by omega))

variable {I S : Type} {files : ProcessPin.Files} {image : MatchRelA1MirDecode.Lookup}
  {request : Input} {fs : Services I S} {fmt : Format I S} {header : ByteArray}
  {native : NativeConfig} {svc : Argv.Services} {args : List String} {ns : Nat} {clock : Public.Time}

/-- The joint memory partition accounts for both the caller's upstream
blocks and the selected constructor while retaining the validator,
parser, graph and publication charges of the original process. -/
theorem live_with_operands {r : Rates} {tree : Parsed} {p : Plan} {receipt : Receipt}
    (phase : RouteStorage.Phases r.phases files request fs native header clock ns tree p.base receipt) :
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
      2 * (header ++ Publish.bytes request reply).size ≤ p.memory.total := by
  intro parser parserFits validator
  have prior := phase.live parser parserFits validator
  unfold Plan.memory RouteStorage.Account.total at *
  dsimp only at *
  omega

set_option maxHeartbeats 1000000 in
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
      pinnedSchedule files.builtin.publicFiles.nfa.mir = true ∧
      Publish.Published files (planFor tree).states (planFor tree).edges
        clock ns svc args request fs fmt native header receipt ∧
      RouteStorage.Phases r.phases files request fs native header clock ns tree p.base receipt ∧
      Certified r p (request.job fs (planFor tree).states (planFor tree).edges)
        clock native request.options.selection receipt := by
  obtain ⟨p,price,fit⟩ := prechecked.mp admission
  obtain ⟨route,tree,ready,basePrice,layoutPrice,cost⟩ := estimated price
  obtain ⟨heapRoom,heapSigned,stackRoom,stackSigned⟩ := fits_iff.mp fit
  have baseFits := RouteStorage.accepts_iff.mpr
    ⟨(base_room p).trans heapRoom,(base_room p).trans_lt heapSigned⟩
  obtain ⟨_,_,parsed,receipt,parsedReady,published,phases,_⟩ :=
    RouteStorage.process (l := r.phases) (a := p.base) (available := heap)
      pin ordinary startup basePrice baseFits time rendered
  have same := Except.ok.inj (ready.symm.trans parsedReady)
  subst parsed
  have receiptTree := Except.ok.inj (published.detail.ideal.1.symm.trans (prepare_ok.mp ready).2.1)
  have layoutLe := (Nat.le_add_right p.layout.heap p.operands).trans
    ((worker_room p).trans (worker_le_total p))
  have layoutCheck : ResidualLayout.precheck r.residual native request.options.selection
      request.pattern request.subject heap stack = true := by
    simp only [ResidualLayout.precheck,layoutPrice,ResidualLayout.Price.accepts]
    exact decide_eq_true ⟨layoutLe.trans heapRoom,layoutLe.trans_lt heapSigned,
      (original_stack_room p).trans stackRoom,(original_stack_room p).trans_lt stackSigned⟩
  obtain ⟨layout,selected,_,_,_,_,previous⟩ :=
    ResidualLayout.checked (r := r.residual) (heap := heap) (stack := stack)
      published.detail (prepare_domain ready time) layoutCheck
  have layoutEq := Option.some.inj (Except.ok.inj (selected.symm.trans layoutPrice))
  rw [layoutEq] at previous
  have publicationCost :
      let b := budget native request.options.selection request.pattern request.subject receipt.analysis.tree
      p.operands = DerivativeOperands.heapBytes b.key (derivativeWidth b) ∧
      p.controls = DerivativeOperands.stackBytes r.control b.key := by
    rw [receiptTree]
    exact cost
  have recorded : Certified r p (request.job fs (planFor tree).states (planFor tree).edges)
      clock native request.options.selection receipt := by
    have finished := ResidualIterator.DerivativeAlt.certified (r := r.residual)
      (p := p.layout) route previous
    exact certified (r := r) (p := p) finished publicationCost heapSigned
  exact ⟨p,tree,receipt,price,ready,heapRoom,heapSigned,stackRoom,stackSigned,schedule_bound pin,
    published,phases,recorded⟩

end RegexRel.SourceMatch.Trust.DerivativeProcess
