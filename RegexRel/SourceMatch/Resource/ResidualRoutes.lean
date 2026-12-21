module

public import RegexRel.SourceMatch.Resource.ResidualWorkspace
public import RegexRel.SourceMatch.PublishRoutes

/-! One input price for the published residual routes. The base phase
account and the checked residual worker are two bounds on the same
worker phase, so its contribution is their maximum. The joint bound
retains the existing conservative coexistence of construction, retained
graphs, validation, and publication. The parser and sort stack reserves
are for disjoint phases. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ResidualRoutes

open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Domain (Receipt)
open MatchRelG3MeterWidths (DurationReading)
open MatchOrient (mode send worker)
open RegexConfig (Selection InnerBackend)
open RustParserRecursive (Parsed)
open RustPublicParsedMatch (sourceWord)
open MatchRelG3CliInnerAliases (withInner)

structure Rates where
  phases : RouteStorage.Rates
  residual : ResidualCheck.Rates

structure Plan where
  base : RouteStorage.Account
  workspace : ResidualCheck.Allowance
  deriving DecidableEq, Repr

def Plan.memory (p : Plan) : RouteStorage.Account :=
  {p.base with working := max p.base.working p.workspace.worker}

def Plan.stack (p : Plan) := p.workspace.stack

def Plan.fits (p : Plan) (heap stack : Nat) :=
  p.memory.accepts heap && decide (p.stack ≤ stack ∧ p.stack < 2^63)

theorem fits_iff {p : Plan} {heap stack : Nat} :
    p.fits heap stack = true ↔
      p.memory.total ≤ heap ∧ p.memory.total < 2^63 ∧ p.stack ≤ stack ∧ p.stack < 2^63 := by
  simp only [Plan.fits,Bool.and_eq_true,RouteStorage.accepts_iff,decide_eq_true_eq,and_assoc]

theorem base_room (p : Plan) : p.base.total ≤ p.memory.total := by
  have covered := le_max_left p.base.working p.workspace.worker
  unfold Plan.memory RouteStorage.Account.total
  dsimp only
  omega

theorem worker_room (p : Plan) : p.workspace.worker ≤ p.memory.total := by
  have covered := le_max_right p.base.working p.workspace.worker
  unfold Plan.memory RouteStorage.Account.total
  dsimp only
  omega

def plan (r : Rates) (native : NativeConfig) (sel : Selection) (pattern subject : String)
    (json : Bool) (header : Nat) (tree : Parsed) : Option Plan :=
  (ResidualWorkspace.selectedPlan r.residual native sel pattern subject tree).map fun a =>
    ⟨RouteStorage.account r.phases native sel pattern subject json header tree,a⟩

def estimate (r : Rates) (native : NativeConfig) (sel : Selection)
    (pattern subject : String) (json : Bool) (header : Nat) : Except Refusal (Option Plan) :=
  (prepare native pattern subject).map (plan r native sel pattern subject json header)

def precheck (r : Rates) (native : NativeConfig) (sel : Selection)
    (pattern subject : String) (json : Bool) (header heap stack : Nat) : Bool :=
  match estimate r native sel pattern subject json header with
  | .ok (some p) => p.fits heap stack
  | _ => false

theorem estimated {r : Rates} {native : NativeConfig} {sel : Selection} {pattern subject : String}
    {json : Bool} {header : Nat} {p : Plan} :
    estimate r native sel pattern subject json header = .ok (some p) ↔
      ∃ tree, prepare native pattern subject = .ok tree ∧
        RouteStorage.account r.phases native sel pattern subject json header tree = p.base ∧
        ResidualWorkspace.selectedPlan r.residual native sel pattern subject tree = some p.workspace := by
  unfold estimate plan
  cases read : prepare native pattern subject with
  | error => simp [Except.map]
  | ok tree =>
    cases found : ResidualWorkspace.selectedPlan r.residual native sel pattern subject tree with
    | none => simp [Except.map,found]
    | some a =>
      cases p
      simp [Except.map,found,eq_comm]

theorem prechecked {r : Rates} {native : NativeConfig} {sel : Selection} {pattern subject : String}
    {json : Bool} {header heap stack : Nat} :
    precheck r native sel pattern subject json header heap stack = true ↔
      ∃ p, estimate r native sel pattern subject json header = .ok (some p) ∧ p.fits heap stack = true := by
  unfold precheck
  cases estimate r native sel pattern subject json header with
  | error => simp
  | ok found => cases found <;> simp

theorem plan_none (r : Rates) (native : NativeConfig) (sel : Selection) (pattern subject : String)
    (json : Bool) (header : Nat) (tree : Parsed) :
    plan r native sel pattern subject json header tree = none ↔ worker sel.backend = .nfa := by
  unfold plan ResidualWorkspace.selectedPlan
  dsimp only
  cases worker sel.backend <;> simp

theorem selected_iff {r : Rates} {native : NativeConfig} {sel : Selection} {pattern subject : String}
    {json : Bool} {header : Nat} {tree : Parsed} (ready : prepare native pattern subject = .ok tree) :
    (∃ p, estimate r native sel pattern subject json header = .ok (some p)) ↔
      sel.backend = .derivatives ∨ sel.backend = .antimirov := by
  simp only [estimate,ready,Except.map,Except.ok.injEq]
  cases found : plan r native sel pattern subject json header tree with
  | none =>
    have contradictionRoute := (plan_none ..).mp found
    rw [show (sel.backend = .derivatives ∨ sel.backend = .antimirov) ↔
      worker sel.backend ≠ .nfa by cases sel.backend <;> decide]
    simp [contradictionRoute]
  | some p =>
    have good : worker sel.backend ≠ .nfa := by
      intro nfa
      have impossible := found.symm.trans ((plan_none ..).mpr nfa)
      cases impossible
    rw [show (sel.backend = .derivatives ∨ sel.backend = .antimirov) ↔
      worker sel.backend ≠ .nfa by cases sel.backend <;> decide]
    simp [good]

theorem estimate_inner (r : Rates) (native : NativeConfig) (sel : Selection) (inner : InnerBackend)
    (pattern subject : String) (json : Bool) (header : Nat) :
    estimate r native {sel with inner} pattern subject json header =
      estimate r native sel pattern subject json header := rfl

theorem representative (r : Rates) (native : NativeConfig) (sel : Selection)
    (pattern subject : String) (json : Bool) (header : Nat) :
    estimate r native (Builtin.key sel native.alphabet).1 pattern subject json header =
      estimate r native sel pattern subject json header := by
  unfold Builtin.key Builtin.representative
  split
  · rfl
  · exact estimate_inner ..

def eligible (sel : Selection) : Bool :=
  decide (sel.backend = .derivatives ∨ sel.backend = .antimirov)

theorem matrix_counts :
    (Builtin.Cases.matrix.filter (fun row => eligible row.1)).length = 72 ∧
    (Builtin.rows.filter (fun row => eligible row.1)).length = 12 ∧
    (Publish.selections.filter (fun row => eligible row.2.1)).length = 216 ∧
    (Publish.rows.filter (fun row => eligible row.2.1)).length = 36 := by
  decide +kernel

variable {I S : Type} {files : ProcessPin.Files} {image : MatchRelA1MirDecode.Lookup}
  {request : Input} {fs : Services I S} {fmt : Format I S} {header : ByteArray}
  {native : NativeConfig} {svc : Argv.Services} {args : List String} {ns : Nat} {clock : Public.Time}

/-- Replace the old phase's charge by the common worker ceiling. This
keeps the validator, retained operands and both publication copies in
the original bound, with each charged working byte used once. -/
theorem live_with_worker {rates : RouteStorage.Rates} {tree : Parsed} {p : Plan} {receipt : Receipt}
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
      (validator.bytes + request.subject.utf8ByteSize + 11) + p.memory.working +
      2 * (Publish.bytes request reply).size +
      2 * (header ++ Publish.bytes request reply).size ≤ p.memory.total := by
  intro parser parserFits validator
  have prior := phase.live parser parserFits validator
  unfold Plan.memory RouteStorage.Account.total at *
  dsimp only at *
  omega

/-- The published receipt and the priced residual certificate concern
the same request and clock. Matrix counts apply to every role, and the
renderer selected by the request preserves the emitted trace under the
inner-backend alias, including an arbitrary short-write service. -/
theorem process {r : Rates} {p : Plan} {heap stack : Nat}
    (pin : ProcessPin.load files = some image)
    (ordinary : Argv.Ordinary svc args request)
    (startup : Config.startup request fs fmt = .ok (native,header))
    (planned : estimate r native request.options.selection request.pattern request.subject
      request.options.json header.size = .ok (some p))
    (fit : p.fits heap stack = true)
    (time : clock.Valid request.subject.length) (rendered : DurationReading ns) :
    let sel := request.options.selection
    let rep := Builtin.key sel native.alphabet
    let representativeInput := withInner request (some rep.1.inner)
    p.memory.total ≤ heap ∧ p.memory.total < 2^63 ∧ p.stack ≤ stack ∧ p.stack < 2^63 ∧
    (∀ role, Publish.rows.count (role,rep) = 1 ∧ Publish.selections.count (role,sel,native.alphabet) = 1) ∧
    estimate r native rep.1 request.pattern request.subject request.options.json header.size = .ok (some p) ∧
    ∃ tree receipt cap deadline,
      prepare native request.pattern request.subject = .ok tree ∧
      thresholds native clock sel request.pattern request.subject = some (cap,deadline) ∧
      Publish.Published files (planFor tree).states (planFor tree).edges
        clock ns svc args request fs fmt native header receipt ∧
      RouteStorage.Phases r.phases files request fs native header clock ns tree p.base receipt ∧
      (ParserLifetime.measure native.policy request.pattern).result = .ok tree ∧
      p.workspace.parser = ParserLifetime.need r.residual.parser native.policy request.pattern ∧
      ResidualWorkspace.Certified r.residual p.workspace
        (request.job fs (planFor tree).states (planFor tree).edges) clock native sel receipt ∧
      (∀ io, Publish.cli files (planFor tree).states (planFor tree).edges clock ns svc args fs fmt io =
        some (Publish.execute files.builtin (planFor tree).states (planFor tree).edges
          clock ns representativeInput fs fmt args io)) ∧
      (cap ≤ native.cap.toNat → deadline ≤ native.deadline.toNat →
        let ans := Publish.answer request fs (planFor tree).states (planFor tree).edges clock ns receipt
        (MatchCLI.status ans = .yes ∨ MatchCLI.status ans = .no) ∧
        (MatchCLI.status ans = .yes ↔ Public.Member native request.pattern request.subject) ∧
        (MatchCLI.status ans = .no ↔ ¬ Public.Member native request.pattern request.subject)) := by
  dsimp only
  obtain ⟨room,signed,stackRoom,stackSigned⟩ := fits_iff.mp fit
  obtain ⟨tree,ready,base,checked⟩ := estimated.mp planned
  have basePrice := RouteStorage.estimated.mpr ⟨tree,ready,base⟩
  have baseFits : p.base.accepts heap = true := RouteStorage.accepts_iff.mpr
    ⟨(base_room p).trans room,(base_room p).trans_lt signed⟩
  obtain ⟨coverage,_,_,parsed,receipt,cap,deadline,prepared,threshold,published,phases,result⟩ :=
    builtin_live_payload pin ordinary startup basePrice baseFits time rendered
  have same := Except.ok.inj (ready.symm.trans prepared)
  subst parsed
  have domain := prepare_domain ready time
  have localFit : p.workspace.fits heap stack = true :=
    ResidualCheck.fits_iff.mpr ⟨(worker_room p).trans room,(worker_room p).trans_lt signed,stackRoom,stackSigned⟩
  have pre := ResidualWorkspace.prechecked.mpr ⟨tree,p.workspace,ready,checked,localFit⟩
  obtain ⟨w,workerPlan,_,_,_,_,_,parser,cert⟩ :=
    ResidualWorkspace.checked published.detail domain pre
  have price : ResidualWorkspace.estimate r.residual native request.options.selection request.pattern request.subject =
      .ok (some p.workspace) := by simp only [ResidualWorkspace.estimate,ready,Except.map,checked]
  have workspaceEq := Option.some.inj (Except.ok.inj (workerPlan.symm.trans price))
  subst w
  have representativeInput := Publish.representative_trace pin ordinary (planFor tree).states
    (planFor tree).edges clock ns fs fmt
  refine ⟨room,signed,stackRoom,stackSigned,coverage,(representative ..).trans planned,
    tree,receipt,cap,deadline,ready,threshold,published,phases,?_,parser,cert,
    fun io => (representativeInput io).2.2,result⟩
  exact (ParserLifetime.measure_result _ _).trans (prepare_ok.mp ready).2.1

end RegexRel.SourceMatch.Resource.ResidualRoutes
