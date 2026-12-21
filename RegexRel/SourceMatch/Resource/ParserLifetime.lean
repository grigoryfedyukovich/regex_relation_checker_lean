module

public import RegexRel.SourceRelation.Checked.FrontendStorage
public import RegexRel.SourceMatch.Resource.RouteStorage

/-! The recursive grammar specification represents concatenation and alternation
loops as recursive calls. The grammar stack charge counts four Rust frame types
(alternation, concatenation, repetition and atom). Sequential iterations
share their caller, and the anchor walk starts after the grammar has returned.

Frame bytes and the extra space needed by wrappers, diagnostic construction,
drop glue and library routines are supplied separately. The evaluator measures
the modeled call stack, including on grammar errors.

The Match heap certificate uses `ParserPayload.Fits` for the live index,
pending vectors, retained AST vectors, labels and boxes. The relation heap
certificate uses `FrontendStorage.Disciplined` for distinct owners, cursor
progress, high-water marks and relocation. Those snapshot contracts and
the native allocation and stack availability premises are supplied separately. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ParserLifetime

open RustParserRecursive (Parsed Sequence nextChar stopsConcat altNode concatNode)
open RustAstAdapter (Expr)
open MatchRelB2MirSyntaxBudget (treeSize forestSize)
open MatchRelG3RawNfa (NativeConfig)
open ParserSites (Layer Result)

structure Peak (α : Type) where
  result : Result α
  frames : Nat

/-- Upon returning from the first call, only its result is kept while
the second call runs. An error never enters the continuation. -/
def Peak.then (first : Peak α) (next : α → Peak β) : Peak β :=
  match first.result with
  | .error fault => ⟨.error fault,first.frames⟩
  | .ok x =>
    let later := next x
    ⟨later.result,max first.frames later.frames⟩

def Peak.enter (n : Nat) (work : Peak α) : Peak α :=
  ⟨work.result,n + work.frames⟩

def Peak.local (result : Result α) : Peak α := ⟨result,0⟩

theorem Peak.then_result (first : Peak α) (next : α → Peak β) :
    (first.then next).result = first.result >>= fun x => (next x).result := by
  unfold Peak.then
  cases first.result <;> rfl

theorem Peak.then_frames {first : Peak α} {next : α → Peak β} {limit : Nat}
    (a : first.frames ≤ limit)
    (b : ∀ x, first.result = .ok x → (next x).frames ≤ limit) :
    (first.then next).frames ≤ limit := by
  unfold Peak.then
  cases h : first.result with
  | error => exact a
  | ok x => exact max_le a (b x h)

structure Grammar where
  atom : Nat → Peak Parsed
  concatLoop : Nat → Peak Sequence
  branchesLoop : Nat → Peak Sequence
  alt : Nat → Peak Parsed

def Grammar.result (g : Grammar) : Layer :=
  ⟨fun i => (g.atom i).result, fun i => (g.concatLoop i).result,
    fun i => (g.branchesLoop i).result, fun i => (g.alt i).result⟩

def atom (p : RegexSourceLanguage.Policy) (s : String) (inner : Nat → Peak Parsed) (i : Nat) : Peak Parsed :=
  if nextChar s i = some '(' ∧ nextChar s (i+1) ≠ some '?' then
    let group := inner (i+1)
    ⟨ParserSites.atomStep p s (fun _ => group.result) i,1 + group.frames⟩
  else ⟨ParserSites.atomStep p s (fun j => .error (ParserSites.abortAt s j)) i,1⟩

theorem atom_result (p : RegexSourceLanguage.Policy) (s : String) (inner : Nat → Peak Parsed) (i : Nat) :
    (atom p s inner i).result =
      ParserSites.atomStep p s (fun j => (inner j).result) i := by
  unfold atom
  by_cases opening : nextChar s i = some '('
  · by_cases prefixed : nextChar s (i+1) = some '?'
    · simp [opening,prefixed,ParserSites.atomStep,ParserSites.groupAt]
    · simp [opening,prefixed,ParserSites.atomStep,ParserSites.groupAt]
  · simp only [opening,false_and,ite_false,ParserSites.atomStep]
    split
    · rfl
    · contradiction
    · rfl

/-- The caller charges the concat frame once. Each atom is entered
under a repeat frame, and the next iteration reuses the concat frame. -/
def concatLoop (p : RegexSourceLanguage.Policy) (s : String) (g : Grammar) (i : Nat) : Peak Sequence :=
  if stopsConcat s i then .local (.ok ⟨[],i⟩)
  else
    ((g.atom i).enter 1).then fun x =>
      (Peak.local (ParserSites.repeatAt p s x.expr x.next)).then fun (body,j) =>
        (g.concatLoop j).then fun tail =>
          .local (.ok ⟨body :: tail.expressions,tail.next⟩)

/-- The alternation frame stays with the caller. An additional branch
enters one concat frame before this loop continues. -/
def branchesLoop (s : String) (g : Grammar) (i : Nat) : Peak Sequence :=
  if nextChar s i = some '|' then
    ((g.concatLoop (i+1)).enter 1).then fun x =>
      (g.branchesLoop x.next).then fun xs =>
        .local (.ok ⟨concatNode s (i+1) x.next x.expressions :: xs.expressions,xs.next⟩)
  else .local (.ok ⟨[],i⟩)

def alt (s : String) (g : Grammar) (i : Nat) : Peak Parsed :=
  Peak.enter 1 <| ((g.concatLoop i).enter 1).then fun x =>
    (g.branchesLoop x.next).then fun xs =>
      .local (.ok ⟨altNode s i xs.next (concatNode s i x.next x.expressions) xs.expressions,
        xs.next⟩)

def grammar (p : RegexSourceLanguage.Policy) (s : String) : Nat → Grammar
  | 0 =>
    let stop (i : Nat) := ParserSites.abortAt s i
    ⟨fun i => .local (.error (stop i)),fun i => .local (.error (stop i)),
      fun i => .local (.error (stop i)),fun i => .local (.error (stop i))⟩
  | n+1 =>
    let g := grammar p s n
    ⟨atom p s g.alt,concatLoop p s g,branchesLoop s g,alt s g⟩

theorem grammar_result (p : RegexSourceLanguage.Policy) (s : String) (fuel : Nat) :
    (grammar p s fuel).result = ParserSites.layer p s fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    let g := grammar p s fuel
    change (⟨atom p s g.alt,concatLoop p s g,branchesLoop s g,alt s g⟩ : Grammar).result = _
    have eq : (⟨atom p s g.alt,concatLoop p s g,branchesLoop s g,alt s g⟩ : Grammar).result =
        ⟨ParserSites.atomStep p s g.result.alt,
         ParserSites.concatStep p s g.result.leaf g.result.cat,
         ParserSites.branchesStep s g.result.cat g.result.branches,
         ParserSites.altStep s g.result.cat g.result.branches⟩ := by
      simp only [Grammar.result]
      congr 1
      · funext i; exact atom_result p s g.alt i
      · funext i
        unfold concatLoop ParserSites.concatStep
        split <;> simp only [Peak.then_result,Peak.local,Peak.enter,pure,Except.pure]
      · funext i
        unfold branchesLoop ParserSites.branchesStep
        split <;> simp only [Peak.then_result,Peak.local,Peak.enter,pure,Except.pure]
      · funext i
        simp only [alt,ParserSites.altStep,Peak.then_result,Peak.local,Peak.enter,pure,Except.pure]
    rw [eq,show g.result = ParserSites.layer p s fuel from ih,ParserSites.layer]

theorem captured_grammar (site : MatchRelB2MirEndpoint.Address) (p : RegexSourceLanguage.Policy) (s : String)
    (fuel : Nat) :
    (grammar p s fuel).result = MatchRelB2MirEndpoint.layer site p s fuel :=
  (grammar_result p s fuel).trans (Parse.layer_exact site p s fuel).symm

theorem grammar_frames (p : RegexSourceLanguage.Policy) (s : String) (fuel : Nat) :
    let g := grammar p s fuel
    let n := scalarSlots s
    ∀ i ≤ n, (g.atom i).frames ≤ 4*(n-i)+1 ∧
      (g.concatLoop i).frames ≤ 4*(n-i)+2 ∧
      (g.branchesLoop i).frames ≤ 4*(n-i)+3 ∧
      (g.alt i).frames ≤ 4*(n-i)+4 := by
  induction fuel with
  | zero => simp [grammar,Peak.local]
  | succ fuel ih =>
    dsimp only
    intro i pos
    let n := scalarSlots s
    let g := grammar p s fuel
    have cat {j : Nat} {x : Sequence} (inside : j ≤ n) (read : (g.concatLoop j).result = .ok x) :
        j ≤ x.next ∧ x.next ≤ n := by
      change g.result.cat j = .ok x at read
      rw [grammar_result] at read
      exact Parse.after_concat inside read
    have piece {x : Parsed} {body : Expr} {j k : Nat}
        (read : (g.atom j).result = .ok x)
        (rep : ParserSites.repeatAt p s x.expr x.next = .ok (body,k)) : j < k ∧ k ≤ n := by
      change g.result.leaf j = .ok x at read
      rw [grammar_result] at read
      exact Parse.after_piece read rep
    change ∀ j ≤ n, (g.atom j).frames ≤ 4*(n-j)+1 ∧
      (g.concatLoop j).frames ≤ 4*(n-j)+2 ∧
      (g.branchesLoop j).frames ≤ 4*(n-j)+3 ∧
      (g.alt j).frames ≤ 4*(n-j)+4 at ih
    obtain ⟨atomHere,catHere,_,_⟩ := ih i pos
    rw [grammar]
    dsimp only
    constructor
    · rw [atom]
      split
      · rename_i group
        have enter : i+1 ≤ n := Parse.after_read group.1
        have peak := (ih (i+1) enter).2.2.2
        change 1 + (g.alt (i+1)).frames ≤ 4*(n-i)+1
        omega
      · simp
    constructor
    · unfold concatLoop
      split
      · exact Nat.zero_le _
      · apply Peak.then_frames
        · change 1 + (g.atom i).frames ≤ 4*(n-i)+2
          omega
        · intro x read
          apply Peak.then_frames (Nat.zero_le _)
          rintro ⟨body,j⟩ rep
          obtain ⟨forward,inside⟩ := piece read rep
          apply Peak.then_frames _ (fun _ _ => Nat.zero_le _)
          have peak := (ih j inside).2.1
          change (g.concatLoop j).frames ≤ 4*(n-i)+2
          omega
    constructor
    · unfold branchesLoop
      split
      · rename_i bar
        have enter : i+1 ≤ n := Parse.after_read bar
        apply Peak.then_frames
        · have peak := (ih (i+1) enter).2.1
          change 1 + (g.concatLoop (i+1)).frames ≤ 4*(n-i)+3
          omega
        · intro x read
          obtain ⟨forward,inside⟩ := cat enter read
          apply Peak.then_frames _ (fun _ _ => Nat.zero_le _)
          have peak := (ih x.next inside).2.2.1
          change (g.branchesLoop x.next).frames ≤ 4*(n-i)+3
          omega
      · exact Nat.zero_le _
    · unfold alt
      change 1 + _ ≤ 4*(n-i)+4
      refine (Nat.add_le_add_left (m := 4*(n-i)+3) ?_ 1).trans (by omega)
      apply Peak.then_frames
      · change 1 + (g.concatLoop i).frames ≤ 4*(n-i)+3
        omega
      · intro x read
        obtain ⟨forward,inside⟩ := cat pos read
        apply Peak.then_frames _ (fun _ _ => Nat.zero_le _)
        have peak := (ih x.next inside).2.2.1
        change (g.branchesLoop x.next).frames ≤ 4*(n-i)+3
        omega

/-! A stack bound for validation, including on a complete tree rejected
by the anchor check. Even the invalid case is a traversal of its parsed
tree. Sibling visits are sequential. -/
mutual
  def anchorHeight : Expr → Nat
    | .concat parts _ | .alt parts _ => 1 + anchorForestHeight parts
    | .repeat child _ _ _ => 1 + anchorHeight child
    | _ => 1
  termination_by e => sizeOf e
  decreasing_by all_goals (simp_wf; omega)

  def anchorForestHeight : List Expr → Nat
    | [] => 0
    | child :: rest => max (anchorHeight child) (anchorForestHeight rest)
  termination_by xs => sizeOf xs
  decreasing_by
    all_goals simp_wf
    omega
end

mutual
  theorem anchor_height : ∀ e, anchorHeight e ≤ (treeSize e).nodes
    | .empty _ | .literal _ _ | .charSet _ _ | .anchorStart _ | .anchorEnd _ => by
      simp [anchorHeight,treeSize]
    | .concat parts _ | .alt parts _ => by
      simp only [anchorHeight,treeSize]
      have := anchor_forest_height parts
      omega
    | .repeat e _ _ _ => by
      simp only [anchorHeight,treeSize]
      have := anchor_height e
      omega
  termination_by e => sizeOf e
  decreasing_by all_goals (simp_wf; omega)

  theorem anchor_forest_height : ∀ xs, anchorForestHeight xs ≤ (forestSize xs).nodes
    | [] => by simp [anchorForestHeight,forestSize]
    | child :: rest => by
      simp only [anchorForestHeight,forestSize]
      have a := anchor_height child
      have b := anchor_forest_height rest
      exact max_le (by omega) (by omega)
  termination_by xs => sizeOf xs
  decreasing_by
    all_goals simp_wf
    omega
end

/-- Active calls of the recursive anchor visitor. The dispatcher can
start at the root or visit a top-level concat member directly. -/
inductive AnchorPath : Expr → Nat → Prop where
  | enter (e : Expr) : AnchorPath e 1
  | concat {parts span child n} (inParts : child ∈ parts) (down : AnchorPath child n) :
    AnchorPath (.concat parts span) (1+n)
  | alt {parts span child n} (inParts : child ∈ parts) (down : AnchorPath child n) :
    AnchorPath (.alt parts span) (1+n)
  | body {child lo hi span n} (down : AnchorPath child n) :
    AnchorPath (.repeat child lo hi span) (1+n)

theorem child_height {child : Expr} {parts : List Expr} (inParts : child ∈ parts) :
    anchorHeight child ≤ anchorForestHeight parts := by
  induction parts with
  | nil => simp at inParts
  | cons first rest ih =>
    rw [anchorForestHeight]
    rcases List.mem_cons.mp inParts with rfl | later
    · exact Nat.le_max_left _ _
    · exact (ih later).trans (Nat.le_max_right _ _)

theorem anchor_path {e : Expr} {n : Nat} (path : AnchorPath e n) : n ≤ anchorHeight e := by
  induction path with
  | enter e =>
    cases e <;> simp only [anchorHeight] <;> omega
  | concat member _ ih | alt member _ ih =>
    rw [anchorHeight]
    exact Nat.add_le_add_left (ih.trans (child_height member)) 1
  | body _ ih =>
    rw [anchorHeight]
    exact Nat.add_le_add_left ih 1

def completeGrammar (p : RegexSourceLanguage.Policy) (s : String) : Peak Parsed :=
  ((grammar p s (6*(scalarSlots s+1))).alt 0).then fun t => .local (ParserSites.complete s t)

theorem complete_grammar_result (p : RegexSourceLanguage.Policy) (s : String) : (completeGrammar p s).result = ParserSites.whole p s := by
  unfold completeGrammar ParserSites.whole
  simp only [Peak.then_result,Peak.local]
  change ((grammar p s (6*(scalarSlots s+1))).result.alt 0 >>= ParserSites.complete s) = _
  rw [grammar_result,scalarSlots]

/-- Validation holds one frame for its dispatcher. The height charges
the deepest possible visit, even if an earlier anchor stops a walk. -/
def measure (p : RegexSourceLanguage.Policy) (s : String) : Peak Parsed :=
  (completeGrammar p s).then fun t => ⟨ParserSites.anchor t,1 + anchorHeight t.expr⟩

theorem measure_result (p : RegexSourceLanguage.Policy) (s : String) : (measure p s).result = ParserSites.parse p s := by
  rw [measure,Peak.then_result,complete_grammar_result]
  rfl

theorem anchor_in_measure {p : RegexSourceLanguage.Policy} {s : String} {t : Parsed} {n : Nat}
    (parsed : (completeGrammar p s).result = .ok t) (path : AnchorPath t.expr n) :
    1+n ≤ (measure p s).frames := by
  rw [measure,Peak.then,parsed]
  exact (Nat.add_le_add_left (anchor_path path) 1).trans (Nat.le_max_right _ _)

theorem measure_frames (p : RegexSourceLanguage.Policy) (s : String) :
    (measure p s).frames ≤ 4*(scalarSlots s+1) := by
  unfold measure
  apply Peak.then_frames
  · unfold completeGrammar
    apply Peak.then_frames _ (fun _ _ => Nat.zero_le _)
    have h := (grammar_frames p s (6*(scalarSlots s+1)) 0 (Nat.zero_le _)).2.2.2
    simpa [Nat.mul_add] using h
  · intro t parsed
    rw [complete_grammar_result] at parsed
    have whole := ParserSites.whole_eq p s
    rw [parsed] at whole
    have nodes := (MatchRelB2MirSyntaxBudget.whole_budget p s t whole.symm).1
    have height := anchor_height t.expr
    change 1 + anchorHeight t.expr ≤ 4*(scalarSlots s+1)
    change (treeSize t.expr).nodes ≤ scalarSlots s+2 at nodes
    omega

/-- Byte rates for the largest of the modeled Rust frames and a single
allowance for simultaneously live stack outside the measured grammar. -/
structure Rates where
  frame : Nat
  service : Nat

def Rates.bytes (r : Rates) (frames : Nat) : Nat := r.service + frames * r.frame

def need (r : Rates) (p : RegexSourceLanguage.Policy) (pattern : String) : Nat :=
  r.bytes (measure p pattern).frames

theorem need_le (r : Rates) (p : RegexSourceLanguage.Policy) (pattern : String) :
    need r p pattern ≤ Parse.stackNeed pattern r.frame r.service :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (measure_frames p pattern)) _

/-- A successful guarded Match preparation carries the exact parser
result together with the measured stack charge. Budget rejection is
orthogonal to the grammar diagnostic and the subsequent graph guard. -/
def prepareMatch (r : Rates) (cfg : NativeConfig) (pattern subject : String)
    (stack : Nat) : Option (Except Refusal Parsed) :=
  if parserGuard pattern then
    if need r cfg.policy pattern ≤ stack then some (prepare cfg pattern subject) else none
  else some (.error .parserWidth)

theorem prepare_match_iff {r : Rates} {cfg : NativeConfig} {pattern subject : String}
    {stack : Nat} {result : Except Refusal Parsed} :
    prepareMatch r cfg pattern subject stack = some result ↔
      if parserGuard pattern then
        need r cfg.policy pattern ≤ stack ∧ prepare cfg pattern subject = result
      else Except.error Refusal.parserWidth = result := by
  unfold prepareMatch
  split
  · split <;> simp_all
  · simp only [Option.some.injEq]

theorem match_preflight {r : Rates} {cfg : NativeConfig} {pattern subject : String}
    {stack : Nat} {t : Parsed} (passed : prepareMatch r cfg pattern subject stack = some (.ok t)) :
    (measure cfg.policy pattern).result = .ok t ∧
    r.bytes (measure cfg.policy pattern).frames ≤ stack ∧ Parse.Ready pattern := by
  have checked := prepare_match_iff.mp passed
  cases width : parserGuard pattern with
  | false => simp [width] at checked
  | true =>
    simp only [width,ite_true] at checked
    obtain ⟨ready,parsed,_⟩ := prepare_ok.mp checked.2
    exact ⟨(measure_result _ _).trans parsed,checked.1,ready⟩

open RustNfaArena (Resources)
open RegexScalarCodec (QueryInput)
open RegexRel.SourceRelation.Checked

def relationFrames (p : RegexSourceLanguage.Policy) : RelationModel.Request → Nat
  | .empty pattern => (measure p pattern).frames
  | .pair _ l r =>
    let left := measure p l
    match left.result with
    | .error _ => left.frames
    | .ok _ => max left.frames (measure p r).frames

theorem relation_left_error {p : RegexSourceLanguage.Policy} {l r : String} {kind} {fault}
    (bad : ParserSites.parse p l = .error fault) :
    relationFrames p (.pair kind l r) = (measure p l).frames := by
  simp [relationFrames,measure_result,bad]

theorem relation_pair_frames {p : RegexSourceLanguage.Policy} {l r : String} {kind} {t : Parsed}
    (parsed : RustParserAnchors.checkedWhole p l = .ok t) :
    relationFrames p (.pair kind l r) =
      max (measure p l).frames (measure p r).frames := by
  simp [relationFrames,measure_result,(ParserSites.parse_ok p l t).mpr parsed]

/-- Both operands share the same stack account. The first AST remains
charged on the heap by the existing frontend guard. -/
def prepareRelation (rates : Rates) (cfg : NativeConfig) (rs : Resources)
    (request : RelationModel.Request) (heap stack : Nat) : Option QueryInput := do
  if FrontendStorage.widths request then
    if rates.bytes (relationFrames cfg.policy request) > stack then none
    else
      let .ok query := RelationModel.parse cfg.policy request | none
      if FrontendStorage.guard rs request query heap then some query else none
  else none

theorem prepare_relation_iff {rates : Rates} {cfg : NativeConfig} {rs : Resources}
    {request : RelationModel.Request} {heap stack : Nat} {q : QueryInput} :
    prepareRelation rates cfg rs request heap stack = some q ↔
      rates.bytes (relationFrames cfg.policy request) ≤ stack ∧
      RelationModel.parse cfg.policy request = .ok q ∧
      FrontendStorage.guard rs request q heap = true := by
  unfold prepareRelation
  by_cases narrow : FrontendStorage.widths request = true
  · rw [ite_eq_left narrow]
    by_cases fit : rates.bytes (relationFrames cfg.policy request) ≤ stack
    · rw [ite_eq_right (Nat.not_lt.mpr fit)]
      cases parsed : RelationModel.parse cfg.policy request with
      | error => simp
      | ok actual =>
        by_cases room : FrontendStorage.guard rs request actual heap = true
        · simp only [room,ite_true,Option.some.injEq,fit,Except.ok.injEq,true_and]
          exact ⟨fun eq => ⟨eq,eq ▸ room⟩,And.left⟩
        · simp only [room,ite_false,reduceCtorEq,fit,Except.ok.injEq,true_and]
          exact ⟨False.elim,fun ⟨eq,h⟩ => room (eq.symm ▸ h)⟩
    · rw [ite_eq_left (Nat.lt_of_not_ge fit)]
      simp [fit]
  · rw [ite_eq_right narrow]
    constructor
    · intro bad
      cases bad
    · rintro ⟨_,_,h⟩
      have valid := ((FrontendStorage.guard_iff ..).mp h).1
      exact (narrow ((Bool.and_eq_true _ _).mp valid).1).elim

theorem relation_preflight {rates : Rates} {cfg : NativeConfig} {rs : Resources}
    {request : RelationModel.Request} {heap stack : Nat} {q : QueryInput}
    (passed : prepareRelation rates cfg rs request heap stack = some q) :
    rates.bytes (relationFrames cfg.policy request) ≤ stack ∧
    ∃ b, RegexAbsenceCertificate.prepare rs q = some b ∧
      FrontendStorage.Covered rs request q b heap := by
  obtain ⟨paid,parsed,heapFit⟩ := prepare_relation_iff.mp passed
  exact ⟨paid,FrontendStorage.sound (cfg := cfg) parsed heapFit⟩

theorem pair_preflight {rates : Rates} {cfg : NativeConfig} {rs : Resources}
    {kind} {l r : String} {heap stack : Nat} {q : QueryInput}
    (passed : prepareRelation rates cfg rs (.pair kind l r) heap stack = some q) :
    need rates cfg.policy l ≤ stack ∧ need rates cfg.policy r ≤ stack := by
  obtain ⟨fit,parsed,_⟩ := prepare_relation_iff.mp passed
  cases read : RustParserAnchors.checkedWhole cfg.policy l with
  | error => simp [RelationModel.parse,read] at parsed
  | ok t =>
    rw [relation_pair_frames read] at fit
    exact ⟨(Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)) _).trans fit,
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)) _).trans fit⟩

open RegexConfig (Selection)
open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open MatchRelG3MeterWidths (DurationReading)

/-- The parser stack, worker and publication payload, and decision
thresholds are all computed for the original selection. The payload
model still requires its buffer growth and parser ownership contracts.
Native frame layout, available stack, drop glue and library scratch
require the corresponding service bounds. -/
structure RoutePlan where
  memory : RouteStorage.Account
  stack : Nat
  cap : Nat
  deadline : Nat

def RoutePlan.fits (p : RoutePlan) (heap stack : Nat) : Bool :=
  p.memory.accepts heap && decide (p.stack ≤ stack)

def RoutePlan.decides (p : RoutePlan) (cfg : NativeConfig) : Bool :=
  decide (p.cap ≤ cfg.cap.toNat ∧ p.deadline ≤ cfg.deadline.toNat)

def estimateRoute (r : Rates) (layout : RouteStorage.Rates) (cfg : NativeConfig)
    (clock : Public.Time) (sel : Selection) (pattern subject : String)
    (json : Bool) (header : Nat) : Except Refusal RoutePlan :=
  (prepare cfg pattern subject).map fun tree =>
    let profile := decisionProfile sel tree subject
    ⟨RouteStorage.account layout cfg sel pattern subject json header tree,
      need r cfg.policy pattern,profile.need,MatchRelE3.leastDeadline clock.worker profile.attempts⟩

theorem route_estimated {r : Rates} {layout : RouteStorage.Rates} {cfg : NativeConfig}
    {clock : Public.Time} {sel : Selection} {pattern subject : String} {json : Bool}
    {header : Nat} {a : RoutePlan}
    (planned : estimateRoute r layout cfg clock sel pattern subject json header = .ok a) :
    RouteStorage.estimate layout cfg sel pattern subject json header = .ok a.memory ∧
      a.stack = need r cfg.policy pattern ∧
      thresholds cfg clock sel pattern subject = some (a.cap,a.deadline) := by
  unfold estimateRoute at planned
  cases prepared : prepare cfg pattern subject with
  | error => simp [prepared,Except.map] at planned
  | ok tree =>
    simp only [prepared,Except.map,Except.ok.injEq] at planned
    subst a
    refine ⟨(RouteStorage.estimated).mpr ⟨tree,prepared,rfl⟩,rfl,?_⟩
    unfold thresholds
    rw [(prepare_ok.mp prepared).2.1]
    rfl

theorem route_preflight {r : Rates} {layout : RouteStorage.Rates} {cfg : NativeConfig}
    {clock : Public.Time} {sel : Selection} {pattern subject : String} {json : Bool}
    {header heap stack : Nat} {a : RoutePlan}
    (planned : estimateRoute r layout cfg clock sel pattern subject json header = .ok a)
    (fit : a.fits heap stack = true) :
    RouteStorage.estimate layout cfg sel pattern subject json header = .ok a.memory ∧
      a.memory.accepts heap = true ∧ need r cfg.policy pattern ≤ stack ∧
      (a.decides cfg = true ↔ Reserve cfg clock sel pattern subject) := by
  obtain ⟨account,charge,threshold⟩ := route_estimated planned
  obtain ⟨room,stackFit⟩ := (Bool.and_eq_true _ _).mp fit
  have stackRoom : a.stack ≤ stack := of_decide_eq_true stackFit
  rw [charge] at stackRoom
  refine ⟨account,room,stackRoom,?_⟩
  simpa only [RoutePlan.decides,decide_eq_true_eq] using (thresholds_fit threshold).symm

variable {I S : Type} {files : ProcessPin.Files} {p : MatchRelA1MirDecode.Lookup}
  {request : Input} {fs : Services I S} {fmt : Format I S} {header : ByteArray}
  {native : NativeConfig} {svc : Argv.Services} {args : List String} {ns : Nat}
  {clock : Public.Time}

/-- Combine the measured parser stack with the selected worker's heap
plan and the sufficient cap and deadline for a definite Match verdict.
The same receipt retains the original live-payload contract. -/
theorem builtin_route {r : Rates} {layout : RouteStorage.Rates} {a : RoutePlan} {heap stack : Nat}
    (pin : ProcessPin.load files = some p)
    (ordinary : Argv.Ordinary svc args request)
    (startup : Config.startup request fs fmt = .ok (native,header))
    (planned : estimateRoute r layout native clock request.options.selection
      request.pattern request.subject request.options.json header.size = .ok a)
    (fit : a.fits heap stack = true) (decisive : a.decides native = true)
    (time : clock.Valid request.subject.length) (rendered : DurationReading ns) :
    need r native.policy request.pattern ≤ stack ∧
    a.memory.total ≤ heap ∧ a.memory.total < 2^63 ∧
    ∃ tree receipt, (measure native.policy request.pattern).result = .ok tree ∧
      prepare native request.pattern request.subject = .ok tree ∧
      Publish.Published files (planFor tree).states (planFor tree).edges
        clock ns svc args request fs fmt native header receipt ∧
      RouteStorage.Phases layout files request fs native header clock ns tree a.memory receipt ∧
      let ans := Publish.answer request fs (planFor tree).states (planFor tree).edges clock ns receipt
      (MatchCLI.status ans = .yes ∨ MatchCLI.status ans = .no) ∧
      (MatchCLI.status ans = .yes ↔ Public.Member native request.pattern request.subject) ∧
      (MatchCLI.status ans = .no ↔ ¬ Public.Member native request.pattern request.subject) := by
  obtain ⟨plan,room,stackRoom,decides⟩ := route_preflight planned fit
  obtain ⟨heapRoom,width,tree,receipt,prepared,published,phases,result⟩ :=
    RouteStorage.process pin ordinary startup plan room time rendered
  have parsed := (measure_result native.policy request.pattern).trans (prepare_ok.mp prepared).2.1
  exact ⟨stackRoom,heapRoom,width,tree,receipt,parsed,prepared,published,phases,
    result (decides.mp decisive)⟩

end RegexRel.SourceMatch.Resource.ParserLifetime
