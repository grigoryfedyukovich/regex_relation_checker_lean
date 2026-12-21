module

public import RegexRel.SourceMatch.Resource.ResidualBudget
public import RegexRel.SourceMatch.Resource.ParserLifetime

/-! A source-only worker preflight for both residual Match routes. The
charged iteration journal identifies the exact state key and scalar at
each resolver invocation. A cache hit has no resolver call. The
Antimirov sort may use any enumeration of that call's survivor set.
The parser and comparator allowances price their modeled frames.
Allocator success and other native frames remain service contracts. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ResidualCheck

open Residual (Action Certificate History Journal Key Move Rule Safe Tables Writes)
open MatchRelD1MirInit (Worker EdgeKey antimirovInitial)
open MatchRelD3MirAntimirov (Config)
open MatchRelD2MemoWalk (PrivateMemo)
open RustResidualMatch (Model)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalForm Plan)
open RustPublicParsedMatch (sourceWord)
open MatchRelD2Steps (Memo MemoKey)
open MatchRelD3MemoWalk (FormMemo TermKey)
open MatchRelD1MirCallKeyBudget (derivativeRouteCharge partialRouteCharge)

variable {K J V : Type} [DecidableEq K] [DecidableEq J]
  {m : Model K} {ops : PrivateMemo m (Residual.Memo J V)} {inner : Key K} {outer : Key EdgeKey}
  {rule : Rule ops} {cfg : Config} {worker : Worker} {first : K} {input : String}
  {samples : MatchSource.Samples} {limit : Nat} {out : Residual.Result K (Residual.Memo J V)}

omit [DecidableEq K] [DecidableEq J] in
private theorem miss_key {s : Residual.State K} {memo : Residual.Memo J V} {c : Scalar}
    {move : Move K (Residual.Memo J V)}
    (act : Action inner outer ops cfg.cap s memo c move)
    (absent : outer.get s.outer (s.current,c) = none) :
    ∃ key next, s.store.states[s.current]? = some key ∧
      ops.resolve memo key c = (next,move.memo) := by
  cases act with
  | hit found => rw [found] at absent; cases absent
  | share _ found resolved | refuse _ found resolved | fresh _ found resolved =>
    exact ⟨_,_,found,resolved⟩

/-- The `n`th charged iteration and, at an outer cache miss, its
resolver result. The state and memo come from the execution journal. -/
def Iterations (worker : Worker) (inner : Key K) (outer : Key EdgeKey) (ops : PrivateMemo m (Residual.Memo J V))
    (rule : Rule ops) (cap : Nat) (first : K) (input : String) (out : Residual.Result K (Residual.Memo J V))
    (work : K → Scalar → Tables K J V → Prop) : Prop :=
  ∀ n, n < out.live.generated →
    ∃ s memo c move,
      History inner outer ops cap (Residual.seed worker inner first) [] ((sourceWord input).take n) s memo ∧
      s.generated = n ∧ ((sourceWord input).take out.live.generated)[n]? = some c ∧
      Action inner outer ops cap s memo c move ∧
      Journal inner outer rule.hash cap (Residual.tables s memo) (Residual.tables out.live out.memo) ∧
      (outer.get s.outer (s.current,c) = none →
        ∃ key next, s.store.states[s.current]? = some key ∧
          ops.resolve memo key c = (next,move.memo) ∧ work key c (Residual.tables s memo))

theorem actual_iterations {letter : J → Scalar} {work : K → Scalar → Tables K J V → Prop}
    (cert : Certificate worker inner outer rule first input cfg samples limit out)
    (writes : Writes rule letter)
    (ready : ∀ table key c, Journal inner outer rule.hash cfg.cap table
      (Residual.tables out.live out.memo) → key ∈ table.states →
      c ∈ (sourceWord input).take out.live.generated → work key c table) :
    Iterations worker inner outer ops rule cfg.cap first input out work := by
  intro n counted
  obtain ⟨s,memo,beginning,suffix,index,safe,_,_⟩ := cert.at_prefix n counted.le
  let used := (sourceWord input).take out.live.generated
  have inside : n < used.length := by
    simpa only [used,List.length_take,Nat.min_eq_left cert.steps] using counted
  change History inner outer ops cfg.cap s memo (used.drop n) out.live out.memo at suffix
  rw [List.drop_eq_getElem_cons inside] at suffix
  have rest := suffix.journal safe writes
  cases suffix with
  | cons step _ =>
    refine ⟨s,memo,used[n],_,beginning,index,List.getElem?_eq_getElem inside,step,rest,?_⟩
    intro absent
    obtain ⟨key,next,found,solved⟩ := miss_key step absent
    exact ⟨key,next,found,solved,
      ready _ key _ rest (List.mem_of_getElem? found) (List.getElem_mem inside)⟩

structure Rates where
  finish : ResidualBudget.Rates
  parser : ParserLifetime.Rates
  compareFrame : Nat

structure Allowance where
  worker : Nat
  parser : Nat
  comparator : Nat
  deriving DecidableEq, Repr

def Allowance.stack (a : Allowance) := max a.parser a.comparator

def Allowance.fits (a : Allowance) (available stack : Nat) :=
  decide (a.worker ≤ available ∧ a.worker < 2^63 ∧ a.stack ≤ stack ∧ a.stack < 2^63)

theorem fits_iff {a : Allowance} {available stack : Nat} :
    a.fits available stack = true ↔
      a.worker ≤ available ∧ a.worker < 2^63 ∧ a.stack ≤ stack ∧ a.stack < 2^63 := by
  simp [Allowance.fits]

open MatchRelG3RawNfa (NativeConfig)
open RegexConfig (Selection)
open RustParserRecursive (Parsed)
open MatchOrient (mode orient send)
open ResidentScratch (antimirov derivative)

def derivativePlan (r : Rates) (native : NativeConfig) (pattern : String) (cfg : Config)
    (subject : String) (start : Reg) : Allowance :=
  ⟨ResidualLifetime.payload .brzozowski (derivative start subject cfg.cap) r.finish.word true false,
    ParserLifetime.need r.parser native.policy pattern,0⟩

def partialPlan (r : Rates) (native : NativeConfig) (pattern : String) (cfg : Config)
    (subject : String) (start : NormalForm) : Allowance :=
  let b := antimirov start subject cfg.cap
  ⟨ResidualBudget.allowance r.finish b,ParserLifetime.need r.parser native.policy pattern,
    r.compareFrame * RouteStorage.keyLimit (RouteStorage.plans b)⟩

/-- Parse and orient the original source before computing a worker
allowance. The plan does not inspect a report or worker clock sample. -/
def selected (r : Rates) (native : NativeConfig) (sel : Selection)
    (pattern subject : String) (tree : Parsed) : Option Allowance :=
  let direction := mode sel.orientation
  let e := orient direction tree.expr
  let key := Reg.fromExpr e
  let s := send direction subject
  let c := Anti.config (native.request pattern subject)
  match MatchOrient.worker sel.backend with
  | .nfa => none
  | .derivative => some (derivativePlan r native pattern c s key)
  | .antimirov => some (partialPlan r native pattern c s (antimirovInitial key (Reg.fromExpr_normal e)))

def estimate (r : Rates) (native : NativeConfig) (sel : Selection) (pattern subject : String) :
    Except Refusal (Option Allowance) :=
  (prepare native pattern subject).map (selected r native sel pattern subject)

theorem estimated {r : Rates} {native : NativeConfig} {sel : Selection}
    {pattern subject : String} {a : Allowance} :
    estimate r native sel pattern subject = .ok (some a) ↔
      ∃ tree, prepare native pattern subject = .ok tree ∧
        selected r native sel pattern subject tree = some a := by
  unfold estimate
  cases prepare native pattern subject <;> simp [Except.map]

def precheck (r : Rates) (native : NativeConfig) (sel : Selection) (pattern subject : String)
    (available stack : Nat) : Bool :=
  match estimate r native sel pattern subject with
  | .ok (some a) => a.fits available stack
  | _ => false

theorem prechecked {r : Rates} {native : NativeConfig} {sel : Selection}
    {pattern subject : String} {available stack : Nat} :
    precheck r native sel pattern subject available stack = true ↔
      ∃ a, estimate r native sel pattern subject = .ok (some a) ∧ a.fits available stack = true := by
  unfold precheck
  cases estimate r native sel pattern subject with
  | error => simp
  | ok p => cases p <;> simp

open ResidentScratch (Budget liveWords size copied)

def Moving (worker : Worker) (inner : Key K) (outer : Key EdgeKey) (hash : J → UInt64)
    (cap : Nat) (last : Tables K J V) (measure : K → Nat) (amount : Residual.Memo J V → Nat)
    (b : Budget) (rate heap : Nat) : Prop :=
  ∀ before after, Residual.Write inner outer hash cap before after →
    Journal inner outer hash cap after last →
    ResidualLifetime.relocation worker before after +
      rate * (liveWords true measure amount after + b.scratch) ≤ heap

omit [DecidableEq K] in
theorem moving_bound {hash : J → UInt64} {b : Budget} {measure : K → Nat} {amount : Residual.Memo J V → Nat}
    (covered : ResidualLifetime.Covered worker inner outer hash cfg.cap
      (Residual.tables (Residual.seed worker inner first) []) (Residual.tables out.live out.memo)
      measure amount b) (rate : Nat) :
    Moving worker inner outer hash cfg.cap (Residual.tables out.live out.memo)
      measure amount b rate (ResidualLifetime.payload worker b rate true false) := by
  intro before after step tail
  exact covered.moving before after step tail rate true false b.scratch le_rfl

def DerivativeWork (r : Rates) (heap : Nat) (hash : MemoKey → UInt64)
    (key : Reg) (c : Scalar) (table : Tables Reg MemoKey Reg) : Prop :=
  ResidualLifetime.resident .brzozowski table + r.finish.word *
    (liveWords true Deep.words Deep.owned table +
      ResidentScratch.executedDerivative hash table.memo key c) ≤ heap

def PartialWork (r : Rates) (b : Budget) (heap stack : Nat) (hash : TermKey → UInt64)
    (key : NormalForm) (c : Scalar) (table : Tables NormalForm TermKey Plan) : Prop :=
  ∀ entries, entries.Perm (ResidualBudget.collected (ResidentScratch.grouped hash c key table.memo)) →
    Nonempty (ResidualBudget.Completion r.finish b hash key c table entries heap) ∧
    ∀ left right, left ∈ entries → r.compareFrame * ResidualBudget.regFrames left right ≤ stack

open MatchRelD2MirDerivative (recursiveMemoWithConstructs)
open MatchRelD3MirRawConstruct (inspectedMemo)

theorem derivative_iterations {hash : MemoKey → UInt64} {start : Reg}
    {result : Residual.Result Reg Memo}
    (cert : Certificate .brzozowski Residual.reg Residual.edge (Residual.derivativeRule hash)
      start input cfg samples limit result)
    (rows : (derivativeRows start input cfg.cap).Covers (Residual.tables result.live result.memo))
    (r : Rates) :
    let b := derivative start input cfg.cap
    let heap := ResidualLifetime.payload .brzozowski b r.finish.word true false
    Moving .brzozowski Residual.reg Residual.edge hash cfg.cap (Residual.tables result.live result.memo)
      Deep.words Deep.owned b r.finish.word heap ∧
    Iterations .brzozowski Residual.reg Residual.edge (recursiveMemoWithConstructs hash)
      (Residual.derivativeRule hash) cfg.cap start input result (DerivativeWork r heap hash) := by
  refine ⟨moving_bound (ResidualLifetime.derivative_allocations cert rows) _,?_⟩
  apply actual_iterations cert (Residual.derivative_writes hash)
  intro table key c tail present _
  exact ResidualLifetime.derivative_call cert rows tail present c r.finish.word true false

theorem partial_iterations {hash : TermKey → UInt64} {start : NormalForm}
    {result : Residual.Result NormalForm FormMemo}
    (cert : Certificate .antimirov Residual.form Residual.edge (Residual.formRule hash)
      start input cfg samples limit result)
    (rows : (partialRows start input cfg.cap).Covers (Residual.tables result.live result.memo))
    (r : Rates) (heap stack : Nat)
    (fit : ResidualBudget.accepts r.finish (antimirov start input cfg.cap) heap = true)
    (frames : r.compareFrame * RouteStorage.keyLimit
      (RouteStorage.plans (antimirov start input cfg.cap)) ≤ stack) :
    let b := antimirov start input cfg.cap
    Moving .antimirov Residual.form Residual.edge hash cfg.cap (Residual.tables result.live result.memo)
      size copied b r.finish.word heap ∧
    Iterations .antimirov Residual.form Residual.edge (inspectedMemo hash)
      (Residual.formRule hash) cfg.cap start input result (PartialWork r b heap stack hash) := by
  have room := (ResidualBudget.accepts_iff.mp fit).1
  refine ⟨?_,?_⟩
  · intro before after changeStep tail
    apply Nat.le_trans (moving_bound (ResidualLifetime.partial_allocations cert rows)
      r.finish.word before after changeStep tail)
    exact (Nat.le_add_right ..).trans room
  · apply actual_iterations cert (Residual.form_writes hash)
    intro table key c tail present charged entries order
    refine ⟨ResidualBudget.completion r.finish heap entries cert rows tail present charged order fit,?_⟩
    intro left right member
    have bound := ResidualBudget.comparator_frames (b := right) order
      (RouteStorage.grouped_bound (c := c) cert tail present) member
    exact (Nat.mul_le_mul_left _ bound).trans frames

open MatchRelG3Domain (Receipt)
open MatchConfig (Job)

def Certified (r : Rates) (a : Allowance) (j : Job) (clock : Public.Time)
    (native : NativeConfig) (sel : Selection) (receipt : Receipt) : Prop :=
  let direction := mode sel.orientation
  let subject := send direction j.subject
  let expr := orient direction receipt.analysis.tree.expr
  let key := Reg.fromExpr expr
  let req := native.request j.pattern j.subject
  let c := Anti.config req
  match MatchOrient.worker sel.backend with
  | .nfa => False
  | .derivative =>
    let b := derivative key subject c.cap
    let h := Builtin.hashes.derivative
    ∃ result,
      Certificate .brzozowski Residual.reg Residual.edge (Residual.derivativeRule h)
        key subject c clock.worker (derivativeRouteCharge key subject) result ∧
      MatchOrient.receive direction (Brzo.answer clock.worker expr subject req) = receipt.analysis.raw ∧
      Moving .brzozowski Residual.reg Residual.edge h c.cap (Residual.tables result.live result.memo)
        Deep.words Deep.owned b r.finish.word a.worker ∧
      Iterations .brzozowski Residual.reg Residual.edge (recursiveMemoWithConstructs h)
        (Residual.derivativeRule h) c.cap key subject result (DerivativeWork r a.worker h)
  | .antimirov =>
    let start := antimirovInitial key (Reg.fromExpr_normal expr)
    let b := antimirov start subject c.cap
    let h := Builtin.hashes.partials
    ∃ result,
      Certificate .antimirov Residual.form Residual.edge (Residual.formRule h)
        start subject c clock.worker (partialRouteCharge start subject) result ∧
      MatchOrient.receive direction (Anti.raw clock.worker expr subject req) = receipt.analysis.raw ∧
      Moving .antimirov Residual.form Residual.edge h c.cap (Residual.tables result.live result.memo)
        size copied b r.finish.word a.worker ∧
      Iterations .antimirov Residual.form Residual.edge (inspectedMemo h)
        (Residual.formRule h) c.cap start subject result (PartialWork r b a.worker a.stack h)

/-- A passing input precheck applies to every checked write and every
charged resolver invocation of the selected built-in. A capacity stop
can still have a charged resolver call. A timeout before a scalar has
no charged iteration for that scalar. -/
theorem checked {files : BuiltinPin.Files} {ext : RegexConfig.Error → String}
    {j : Job} {clock : Public.Time} {native : NativeConfig} {sel : Selection} {receipt : Receipt}
    (detail : Builtin.Detail files ext j clock native sel receipt)
    (domain : Public.Domain j.rs clock native j.pattern j.subject)
    {r : Rates} {available stack : Nat}
    (admit : precheck r native sel j.pattern j.subject available stack = true) :
    ∃ a, estimate r native sel j.pattern j.subject = .ok (some a) ∧
      a.worker ≤ available ∧ a.worker < 2^63 ∧ a.stack ≤ stack ∧ a.stack < 2^63 ∧
      (ParserLifetime.measure native.policy j.pattern).result = .ok receipt.analysis.tree ∧
      a.parser = ParserLifetime.need r.parser native.policy j.pattern ∧
      Certified r a j clock native sel receipt := by
  obtain ⟨a,plan,fit⟩ := prechecked.mp admit
  obtain ⟨tree,prepared,priced⟩ := estimated.mp plan
  have read := (prepare_ok.mp prepared).2.1
  have same := Except.ok.inj (detail.ideal.1.symm.trans read)
  subst tree
  refine ⟨a,plan,(fits_iff.mp fit).1,(fits_iff.mp fit).2.1,(fits_iff.mp fit).2.2.1,
    (fits_iff.mp fit).2.2.2,(ParserLifetime.measure_result _ _).trans read,?_,?_⟩
  · unfold selected at priced
    cases use : MatchOrient.worker sel.backend <;> simp [use,Option.some.injEq] at priced
    all_goals rw [← priced]; rfl
  · unfold Certified selected at *
    dsimp only at priced ⊢
    cases use : MatchOrient.worker sel.backend with
    | nfa => simp [use] at priced
    | derivative =>
      rw [use,Option.some.injEq] at priced
      subst a
      obtain ⟨result,cert,rows,answer⟩ := routed_derivative_rows detail domain use
      obtain ⟨move,steps⟩ := derivative_iterations cert rows r
      exact ⟨result,cert,answer,move,steps⟩
    | antimirov =>
      rw [use,Option.some.injEq] at priced
      subst a
      obtain ⟨result,cert,rows,answer⟩ := routed_partial_rows detail domain use
      have room : ResidualBudget.accepts r.finish _ _ = true :=
        ResidualBudget.accepts_iff.mpr ⟨le_rfl,(fits_iff.mp fit).2.1⟩
      obtain ⟨move,steps⟩ := partial_iterations cert rows r _ _ room (le_max_right _ _)
      exact ⟨result,cert,answer,move,steps⟩

end RegexRel.SourceMatch.Resource.ResidualCheck
