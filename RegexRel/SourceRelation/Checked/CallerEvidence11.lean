module

public import RegexRel.SourceRelation.Checked.CommandPin
public import RegexRel.SourceRelation.Checked.Reach11
public import RegexRel.SourceRelation.Checked.CommandMatch
public import RegexRel.SourceMatch.Trust.Constructor11
public import RegexRel.SourceMatch.Trust.Handoff11
public import RegexRel.SourceMatch.Trust.ParserHandoff11

/-! Compose the decoded call sites with the same clock, parser, graphs and
worker config used by the public entry. A backend is observed at the call,
before validation. Theorems about this observation quantify over the later
continuation and never require a successful result from it. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.CallerEvidence11

open SourceMatch SourceMatch.Trust
open MatchRelG3RawNfa (NativeConfig)
open BuilderDispatch (Memory)
open RustNfaArena (Nfa)
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput Operand)
open RelationModel (Request)
open Command42 (Certificate MatchReadings)
open Relation42 (Time)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000
variable {pin : Canonical.Capture} {m : Memory} {cfg : NativeConfig} {x : Request}

def samples (t : Time) : BudgetRun11.Ticks := ⟨t.read 0,t.read 1,t.read 2,t.read 3⟩

theorem clocks (t : Time) (r : MatchReadings) :
    BudgetRun11.millis (samples t).parsing = t.frontend.parsing.millis ∧
    BudgetRun11.millis (samples t).building = t.buildMillis ∧
    BudgetRun11.millis (samples t).building = (r.time t).measured.buildMs :=
  ⟨rfl,rfl,(r.frontend_exact t).2.symm⟩

abbrev Validator := BudgetRun11.Validation (Option Nfa) →
  Except String (BudgetRun11.Report (Option Nfa))

def services (c : Certificate pin) (m : Memory) (cfg : NativeConfig)
    (validate : Validator) : BudgetRun11.Services (Option Nfa) :=
  ⟨ThompsonBlocks.run c.relation.frontend.blocks.builder m (Size.arena cfg.cap.toNat),validate⟩

def run (c : Certificate pin) (m : Memory) (cfg : NativeConfig) (t : Time) (id : Nat)
    (validate : Validator) (req : Request) (subject : Option String) :=
  (Handoff11.execute c.matcher.live.guards c.callers.analyzers (services c m cfg validate) cfg id (samples t)
    (Handoff11.arguments req subject)).map Handoff11.observe

/-- This theorem includes the two error orders, both dimension checks,
the full timeout branch and the actual arguments of the backend call. -/
theorem run_exact (c : Certificate pin) (m : Memory) (cfg : NativeConfig) (t : Time) (id : Nat)
    (validate : Validator) (req : Request) (subject : Option String) :
    run c m cfg t id validate req subject = some
      (Handoff11.target (services c m cfg validate) id subject (Guarded.prepare cfg req t.buildMillis)) := by
  rw [run, Handoff11.execute_exact, Option.map_some, Handoff11.model_target,
    (clocks t .built).2.1]

def graphs (b : Prepared) : List (Option Nfa) :=
  match b.query with
  | .single g => [some g]
  | .product _ a b => [some a,some b]

theorem operand (im : ThompsonBlocks.Image mir) (mem : m.Valid) {rs : RustNfaArena.Resources}
    {e : RustAstAdapter.Expr} {a : RustNfaBackend.Compiled}
    (built : RegexAbsenceCertificate.compileOperand rs e = some a) :
    ThompsonBlocks.run im m rs e = some a.nfa := by
  rw [ThompsonBlocks.run_exact im mem]
  unfold RegexAbsenceCertificate.compileOperand at built
  split at built
  · obtain ⟨g,compiled,rest⟩ := Option.bind_eq_some_iff.mp built
    split at rest
    · cases rest
      exact compiled
    · contradiction
  · contradiction

theorem graph_operands (c : Certificate pin) (mem : m.Valid) (validate : Validator)
    {q : QueryInput} {b : Prepared}
    (built : RegexAbsenceCertificate.prepare (Size.arena cfg.cap.toNat) q = some b) :
    (q.operands.map Operand.ast).map (services c m cfg validate).compile = graphs b := by
  cases q with
  | single a =>
    rw [RegexAbsenceCertificate.prepare] at built
    obtain ⟨g,ran,eq⟩ := Option.bind_eq_some_iff.mp built
    cases eq
    exact congrArg (fun o => [o]) (operand c.relation.frontend.blocks.builder mem ran)
  | paired k a d =>
    rw [RegexAbsenceCertificate.prepare] at built
    obtain ⟨g,ran,rest⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨h,ran',eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp only [services,QueryInput.operands,List.map_cons,List.map_nil,
      operand c.relation.frontend.blocks.builder mem ran,
      operand c.relation.frontend.blocks.builder mem ran']
    rfl

def Relation (c : Certificate pin) (m : Memory) (cfg : NativeConfig)
    (req : Request) (t : Time) (id : Nat) (validate : Validator) : Prop :=
  let actual := run c m cfg t id validate req none
  match Guarded.prepare cfg req t.buildMillis with
  | .error issue =>
    actual = some (Handoff11.failure issue) ∧
    Relation42.prepare c.relation m cfg req t.buildMillis = some (.error issue)
  | .ok ready =>
    let args := Handoff11.backend (services c m cfg validate) id none ready
    actual = some (.search args) ∧ args.worker = ready.worker ∧
    ∃ b, args.graphs = graphs b ∧
      Relation42.prepare c.relation m cfg req t.buildMillis = some (.ok ⟨ready.worker,b⟩)

theorem relation (c : Certificate pin) (mem : m.Valid) (scope : Scope.Canonical cfg (Guarded.texts x))
    (t : Time) (id : Nat) (validate : Validator) : Relation c m cfg x t id validate := by
  have stage := Relation42.prepare_exact c.relation t.buildMillis scope mem
  unfold Relation
  rw [run_exact]
  cases h : Guarded.prepare cfg x t.buildMillis with
  | error e => rw [h] at stage; exact ⟨rfl,stage⟩
  | ok ready =>
    rw [h] at stage
    obtain ⟨b,built,_,result⟩ := stage
    have eq := graph_operands c mem validate built
    refine ⟨rfl,?_,b,?_,result⟩
    · unfold Handoff11.backend
      cases ready.query <;> rfl
    · unfold Handoff11.backend
      cases hq : ready.query <;> rw [hq] at eq <;> exact eq

theorem match_handoff (c : Certificate pin) (m : Memory) (cfg : NativeConfig)
    (text input : String) (t : Time) (r : MatchReadings) (id : Nat) (validate : Validator) :
    run c m cfg t id validate (.empty text) (some input) = some
      (Handoff11.target (services c m cfg validate) id (some input)
        (Guarded.prepare cfg (.empty text) (r.time t).measured.buildMs)) := by
  rw [run_exact, (r.frontend_exact t).2]
  rfl

theorem refusal (c : Certificate pin) (r : Guarded.Refusal) :
    c.callers.refusals.code.execute r = some (c.matcher.live.guards.build.report r,
      Command42.buildMessage (Guarded.reportOf r).code) := by
  rw [c.callers.refusals.correct,BuildGuard.Program.report_eq]
  rcases r with ⟨label,(s|_),counts⟩
  · cases s <;> rfl
  · rfl

/-- The transfer determines the observed return, including the checked
refusal helper or the precise graphs, worker and search receipt used in
both successful post-call continuations. -/
def RelationReturn (c : Certificate pin) (m : Memory) (cfg : NativeConfig)
    (req : Request) (t : Time) (id : Nat) (validate : Validator)
    (out : Relation42.Outcome) : Prop :=
  let actual := run c m cfg t id validate req none
  (∃ issue, actual = some (Handoff11.failure issue) ∧
    (∀ caller : Relation42.Caller, Relation42.reject c.relation caller
      (TextEntry.expected caller.viaCLI req) issue = some out) ∧
    match issue with
    | .parse label e => out = Relation42.first (.parse label e)
    | .build r => ∃ report message, c.callers.refusals.code.execute r = some (report,message) ∧
        message = Command42.buildMessage report.code ∧ out = .refused report) ∨
  (∃ args b, ∃ seen : Observed.Run b, actual = some (.search args) ∧ args.graphs = graphs b ∧
    t.schedule b args.worker.cap.toNat args.worker.deadline.toNat = some seen ∧
    AnalysisSearch.observe c.relation.command.trace.pipeline b args.worker.cap.toNat
      args.worker.deadline.toNat seen.timed.trace.events = some seen ∧
    ∀ caller : Relation42.Caller, Relation42.handoff c.relation caller
      (TextEntry.expected caller.viaCLI req) cfg args.worker b seen = some out)

theorem relation_return (c : Certificate pin) (mem : m.Valid)
    (scope : Scope.Canonical cfg (Guarded.texts x)) (ascii : cfg.alphabet = .ascii)
    (t : Time) (clock : t.valid = true) {out : Relation42.Outcome}
    (returned : Relation42.run c.relation m .command cfg x t = some out)
    (id : Nat) (validate : Validator) : RelationReturn c m cfg x t id validate out := by
  have prepare := Relation42.prepare_exact c.relation t.buildMillis scope mem
  have selected := Relation42.select c.relation .command scope ascii
  have same : (TextEntry.expected Relation42.Caller.command.viaCLI x).request = x := rfl
  unfold RelationReturn
  rw [run_exact]
  cases h : Guarded.prepare cfg x t.buildMillis with
  | error issue =>
    rw [h] at prepare
    simp only [Relation42.run, selected, Bind.bind, Option.bind_some, same, prepare,
      Relation42.reject_exact] at returned
    cases Option.some.inj returned
    refine .inl ⟨issue, rfl, fun caller => Relation42.reject_exact _ _ _ _, ?_⟩
    cases issue with
    | parse => rfl
    | build r =>
      refine ⟨Guarded.reportOf r, Command42.buildMessage (Guarded.reportOf r).code, ?_,rfl,rfl⟩
      rw [refusal, BuildGuard.Program.report_eq]
  | ok ready =>
    rw [h] at prepare
    obtain ⟨b,built,safe,prepared⟩ := prepare
    obtain ⟨seen,reply,d,finish⟩ :=
      Relation42.decision c.relation t h built safe scope.cap.1 clock
    simp only [Relation42.run, selected, Bind.bind, Option.bind_some, same, prepared,
      d.scheduled, finish] at returned
    cases Option.some.inj returned
    let args := Handoff11.backend (services c m cfg validate) id none ready
    have worker : args.worker = ready.worker := by
      unfold args Handoff11.backend
      cases ready.query <;> rfl
    refine .inr ⟨args,b,seen,rfl,?_,?_,?_,?_⟩
    · have eq := graph_operands c mem validate built
      unfold args Handoff11.backend
      cases hq : ready.query <;> rw [hq] at eq <;> exact eq
    · rw [worker]; exact d.scheduled
    · rw [worker]; exact d.executed
    · rw [worker]; exact finish

theorem reject_bad_callers (pin : Canonical.Capture)
    (bad : CallerAdmission11.admit Fix04.PublicPin.pinBodies = false) :
    Command42.certify pin = none := by
  unfold Command42.certify GuardAdmission10.enter
  split
  · exact CallerAdmission11.reject _ _ bad
  · rfl

/-- The evidence is attached to the command certificate. The caller
topology, repeat cursor, decoded builder and report helpers are projections
of that certificate, so they cannot come from auxiliary captures. -/
structure Verified (c : Certificate pin) : Prop where
  admitted : CallerAdmission11.admit Fix04.PublicPin.pinBodies = true
  analyzer : ∀ (m : Memory) (cfg : NativeConfig) (t : Time) (id : Nat)
    (v : Validator) (req : Request) (s : Option String),
    run c m cfg t id v req s = some
      (Handoff11.target (services c m cfg v) id s (Guarded.prepare cfg req t.buildMillis))
  parser : ∀ (p : RegexSourceLanguage.Policy) (s : ClassRoute.Ready) (body : RustAstAdapter.Expr)
    (i : Nat), c.callers.braces.repeatAt c.cursor p s body i =
      some (OnlineCursorRepeat.repeatAt Repetition.canonical c.cursor p s body i)
  nativeRepeat : ∀ (p : RegexSourceLanguage.Policy) (s : ClassRoute.Ready) (body : RustAstAdapter.Expr)
    (start i : Nat), start ≤ i → body.span = RustParserStream.sourceSpan s.state.input start i →
    RustParserRecursive.nextChar s.state.input i = some '{' →
    c.callers.braces.nativeRepeatAt p s.state.input body i =
      some (OnlineCursorRepeat.repeatAt Repetition.canonical c.cursor p s body i)
  reached : ∀ (p : RegexSourceLanguage.Policy) (s : ClassRoute.Ready)
    (fuel start : Nat) (scope : OnlineCuts.Scope) (atom : RustParserRecursive.Parsed) (bytes : Nat),
    ((OnlineCuts.cursorLayer c.atomImage.base.base p s
      (ClassLivePublicationRun.classPlan c.atomImage p s) fuel).atom start scope).result =
        .ok (.ok (atom,bytes)) →
    RustParserRecursive.nextChar s.state.input atom.next = some '{' →
    c.callers.braces.nativeRepeatAt p s.state.input atom.expr atom.next =
      some (OnlineCursorRepeat.repeatAt c.cursor.lexical.parser.base.quant c.cursor p s atom.expr atom.next)
  diagnostic : ∀ fault : ParserSites.Fault,
    let error := MatchRelB2MirWire.nativeError fault
    (ErrorBlocks.run c.callers.braces.errors some error.kind error.message error.span).map
      ErrorBlocks.Run.error = some {error with hint := none}
  online : ∀ cfg text width room held,
    ParserHandoff11.execute c.callers.braces c.matcher.live.guards.scan c.matcher.live.parser.parser
      cfg text width room held =
      match ParserHandoff11.stopped c.matcher.live.parser.parser cfg text width room held with
      | some bytes => some (.error bytes)
      | none => (c.matcher.live.guards.scan.parseData cfg text).map Except.ok
  constructor : ∀ {m : Memory} {cfg : NativeConfig}, m.Valid → cfg.cap.toNat ≤ 2^20 →
    ∀ text, Constructor11.Handoff c.matcher.live.guards c.relation.frontend.blocks.builder m cfg text
  refused : ∀ r, c.callers.refusals.code.execute r =
    some (c.matcher.live.guards.build.report r, Command42.buildMessage (Guarded.reportOf r).code)
  forward : Match42.Coverage pin.files.builtin.publicFiles
  roots : ∀ cmd : Reach11.Command,
    Reach11.Reaches false cmd.publicEntry ∧ Reach11.Reaches true cmd.analyzer
  bind : ∀ {viaCLI first}, Reach11.Reaches viaCLI first →
    ∃ b, Reach11.bodyAt viaCLI first = some b ∧ PublicPin.Bound b
      (Artifact.rows (Reach11.capture viaCLI first pin.mir c.relation.command.trace.cli))
  closed : ∀ {viaCLI first b target}, Reach11.Reaches viaCLI first →
    Reach11.bodyAt viaCLI first = some b → target ∈ Reach11.bodyTargets viaCLI b →
    (∃ next callee, target = .body next ∧ Reach11.bodyAt viaCLI next = some callee ∧
      PublicPin.Bound callee (Artifact.rows
        (Reach11.capture viaCLI next pin.mir c.relation.command.trace.cli))) ∨
      target ∈ Reach11.library viaCLI
  operations : ∀ cli name, name ∈ Reach11.libraryNames cli ↔
    ∃ first body, Reach11.Reaches cli first ∧ Reach11.bodyAt cli first = some body ∧
      .operation name ∈ Reach11.bodyTargets cli body
  inventory : ∀ name, name ∈ Reach11.e3Signatures ↔ name ∈ Reach.libraryNames ∨
    name ∈ Reach11.libraryNames false ∨ name ∈ Reach11.libraryNames true

theorem verified (c : Certificate pin) : Verified c :=
  ⟨c.callers.admitted, run_exact c, c.callers.braces.repeat_exact c.cursor,
    c.callers.braces.native_repeat_exact c.cursor,
    c.callers.braces.native_reached_exact c.atomImage, c.callers.braces.error_exact,
    ParserHandoff11.exact_run c.callers.braces c.matcher.live.guards.scan c.matcher.live.parser.parser,
    fun mem small text => Constructor11.handoff c.matcher.live.guards
      c.relation.frontend.blocks.builder mem small text,
    refusal c, Match42.coverage c.matcher,
    fun cmd => ⟨Reach11.public_entry cmd,Reach11.cli_analyzer cmd⟩,
    fun r => c.routes.reached_body r, fun r b e => c.routes.call_covered r b e,
    Reach11.library_exact, Reach11.mem_e3Signatures⟩

end RegexRel.SourceRelation.Checked.CallerEvidence11
