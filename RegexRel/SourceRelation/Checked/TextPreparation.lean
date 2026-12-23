module

public import RegexRel.SourceRelation.Checked.TextEntry
public import RegexRel.SourceMatch.Trust.ClassCompilation
public import RegexRel.SourceMatch.Trust.OperandRefusal

/-! Enter from a raw request. Run the checked recursive grammar, including
the cursor, escapes and class finishing, at the decoded parser return
blocks. Compile the resulting ASTs through the decoded constructor and
transfer at the two decoded graph argument slots. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.TextPreparation

open SourceMatch SourceMatch.Trust
open RelationModel (Request)
open RegexScalarCodec (QueryInput)
open RegexAbsenceCertificate (Prepared)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError)
open RustParserRecursive (Parsed)
open RustNfaArena (Resources checkNfa checkNfa_iff)
open RustNfaBackend (Compiled)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {pin : Canonical.Capture} {pg : CommandTrace.Program pin}

structure Image (pg : CommandTrace.Program pin) where
  selection : TextEntry.Image pg
  grammar : ClassCompilation.Image pin.mir
  compiler : ConstructorRoute.Image
  compiled : ConstructorRoute.load pin.mir = some compiler
  errorReturns : OperandRefusal.decodeErrors pin.mir = true

def load (pg : CommandTrace.Program pin) : Option (Image pg) := do
  let selection ← TextEntry.load pg
  let grammar ← ClassCompilation.decode pin.mir
  match h : ConstructorRoute.load pin.mir with
  | none => none
  | some compiler =>
    if errors : OperandRefusal.decodeErrors pin.mir = true then
      return ⟨selection, grammar, compiler, h, errors⟩
    else none

def parseAt (p : Image pg) (cfg : NativeConfig) (side : Side) (text : String) :
    Option (Except FrontendError Parsed) := do
  let parsed ← ClassCompilation.parse p.grammar cfg text
  let (failed, unsupported, expected) := match parsed with
    | .ok _ => (false, false, match side with
      | .regex => 5 | .left => 14 | .right => 23)
    | .error error =>
      let unsupported := decide (error.kind = .unsupported)
      (true, unsupported, match side with
        | .regex => if unsupported then 7 else 8
        | .left => if unsupported then 16 else 17
        | .right => if unsupported then 25 else 26)
  guard (CallRoute.parsePC p.selection.calls side failed unsupported == some expected)
  return parsed

theorem parse_at_exact (p : Image pg) (cfg : NativeConfig) (side : Side) (text : String)
    (width : text.utf8ByteSize < 2^64) :
    parseAt p cfg side text = some (Parse.run cfg text) := by
  simp only [parseAt, ClassCompilation.parse_exact p.grammar cfg text width, Bind.bind, Option.bind_some]
  rw [(CallRoute.decode_iff.mp (TextEntry.calls_bound p.selection)).2]
  cases Parse.run cfg text with
  | ok => cases side <;> rfl
  | error error =>
    obtain ⟨kind, _, _, _⟩ := error
    cases kind <;> cases side <;> rfl

def read (p : Image pg) (cfg : NativeConfig) :
    Request → Option (Except FrontendFailure QueryInput)
  | .empty text => do
    match ← parseAt p cfg .regex text with
    | .error error => return .error (frontendFailure .regex error)
    | .ok tree => return .ok (.single (.source text tree.expr))
  | .pair kind left right => do
    match ← parseAt p cfg .left left with
    | .error error => return .error (frontendFailure .left error)
    | .ok first =>
      match ← parseAt p cfg .right right with
      | .error error => return .error (frontendFailure .right error)
      | .ok second => return .ok (.paired kind (.source left first.expr) (.source right second.expr))

def readSource (cfg : NativeConfig) : Request → Except FrontendFailure QueryInput
  | .empty text => (Parse.run cfg text).mapError (frontendFailure .regex) |>.map
      (fun tree => .single (.source text tree.expr))
  | .pair kind left right => (parsePair cfg left right).map
      (fun (first, second) => .paired kind (.source left first.expr) (.source right second.expr))

theorem read_exact (p : Image pg) (cfg : NativeConfig) (x : Request) (width : Observed.InRange x) :
    read p cfg x = some (readSource cfg x) := by
  cases x with
  | empty text =>
    rw [read, parse_at_exact p cfg .regex text width, readSource]
    cases Parse.run cfg text <;> rfl
  | pair kind left right =>
    rw [read, parse_at_exact p cfg .left left width.1]
    simp only [parse_at_exact p cfg .right right width.2, readSource, parsePair]
    cases Parse.run cfg left <;> cases Parse.run cfg right <;> rfl

theorem read_pipeline (p : Image pg) (cfg : NativeConfig) (x : Request)
    (width : Observed.InRange x) :
    read p cfg x = CallRoute.read p.selection.calls pg.pipeline.parser cfg x := by
  rw [CallRoute.read_exact (TextEntry.calls_bound p.selection)]
  cases x with
  | empty text =>
    rw [read, ClassEscape.read, parse_at_exact p cfg .regex text width,
      ClassEscape.parse_exact pg.pipeline.parser cfg text width]
    rfl
  | pair kind left right =>
    simp only [read, ClassEscape.read, parse_at_exact p cfg .left left width.1,
      parse_at_exact p cfg .right right width.2, ClassEscape.parse_exact _ _ left width.1,
      ClassEscape.parse_exact _ _ right width.2]
    rfl

/-- The same graph admission used by the worker bridge, with the decoded
Thompson constructor replacing the abstract compiler call. -/
def operand (p : Image pg) (rs : Resources) (expr : RustAstAdapter.Expr) : Option Compiled :=
  if RustPublicInput.checkDirectAst rs expr = true ∧ RustNfaCompile.BuildEnvelope rs [] expr then do
    let c := p.compiler
    let graph ← ConstructorRoute.fromExpr c.program c.transfer c.compiler Build.witness rs expr
    if checked : checkNfa rs graph = true then
      let proof := (checkNfa_iff rs graph).mp checked
      some ⟨graph, ⟨rs, rs.stateSlots, proof, proof.stateSlots⟩⟩
    else none
  else none

theorem operand_exact (p : Image pg) (rs : Resources) (expr : RustAstAdapter.Expr) :
    operand p rs expr = RegexAbsenceCertificate.compileOperand rs expr := by
  obtain ⟨instructions, transfer, compiler⟩ := ConstructorRoute.load_parts p.compiled
  unfold operand RegexAbsenceCertificate.compileOperand RustNfaBackend.compile
  simp only [ConstructorRoute.from_expr_exact instructions compiler,
    CompileRoute.from_expr_exact transfer compiler, Compiler.from_expr_exact compiler]

def build (p : Image pg) (rs : Resources) : QueryInput → Option Prepared
  | .single source => do
    guard (p.selection.calls.entryU[7]? == some 37)
    let graph ← operand p rs source.ast
    return ⟨.single graph.nfa, graph.side⟩
  | .paired kind left right => do
    let slot := fun index => if index = 75 then some left else if index = 77 then some right else none
    let first ← slot (← p.selection.calls.entryB[20]?)
    let second ← slot (← p.selection.calls.entryB[21]?)
    let l ← operand p rs first.ast
    let r ← operand p rs second.ast
    return ⟨.product kind l.nfa r.nfa, (l.side, r.side)⟩

theorem build_exact (p : Image pg) (rs : Resources) (q : QueryInput) :
    build p rs q = RegexAbsenceCertificate.prepare rs q := by
  unfold build
  rw [(CallRoute.decode_iff.mp (TextEntry.calls_bound p.selection)).2]
  cases q <;> simp only [operand_exact, RegexAbsenceCertificate.prepare] <;> rfl

structure Ready where
  selection : TextEntry.Selected
  input : QueryInput
  built : Prepared

def run (p : Image pg) (route : Route) (cfg : NativeConfig) (rs : Resources)
    (viaCLI : Bool) (x : Request) : Option (Except FrontendFailure Ready) := do
  let selected ← TextEntry.select p.selection route cfg viaCLI x
  match ← read p cfg selected.request with
  | .error error => return .error error
  | .ok q =>
    let b ← build p rs q
    guard (Resource.prepareCheck cfg.cap.toNat b)
    return .ok ⟨selected, q, b⟩

/-- Equality of the full preparation has a sided parse error or the exact
graph pair, with the same original request and separately checked
arithmetic admission. -/
theorem run_exact (p : Image pg) (ctx : Canonical.Context) (viaCLI : Bool) (x : Request)
    (width : Observed.InRange x) (pinned : ctx.pin = pin) :
    run p ctx.route ctx.cfg ctx.first viaCLI x =
      match readSource ctx.cfg x with
      | .error error => some (.error error)
      | .ok q => do
        let b ← RegexAbsenceCertificate.prepare ctx.first q
        guard (Resource.prepareCheck ctx.cfg.cap.toNat b)
        return .ok ⟨TextEntry.expected viaCLI x, q, b⟩ := by
  cases pinned
  rw [run, TextEntry.select_exact _ _ _ _ _ ctx.accepted]
  simp [TextEntry.expected, read_exact p ctx.cfg x width, build_exact]

theorem read_source_pipeline (p : Image pg) (cfg : NativeConfig) (x : Request)
    (width : Observed.InRange x) :
    some (readSource cfg x) = Frontend.read pg.pipeline.base.frontend cfg x := by
  rw [← read_exact p cfg x width, read_pipeline p cfg x width,
    CallRoute.read_exact (TextEntry.calls_bound p.selection),
    ClassEscape.read_exact _ _ _ _ pg.pipeline.same]

theorem checked_ready (p : Image pg) (ctx : Canonical.Context) (viaCLI : Bool) (x : Request)
    (width : Observed.InRange x) (pinned : ctx.pin = pin) (q : QueryInput) (b : Prepared) :
    run p ctx.route ctx.cfg ctx.first viaCLI x = some (.ok ⟨TextEntry.expected viaCLI x, q, b⟩) ↔
      Frontend.checked pg.pipeline.base.frontend ctx.cfg ctx.first x = some (q, b) := by
  rw [run_exact p ctx viaCLI x width pinned]
  simp only [Frontend.checked, ← read_source_pipeline p ctx.cfg x width, Frontend.build_exact,
    Bind.bind, Option.bind_some]
  generalize parsed : readSource ctx.cfg x = result
  cases result with
  | error => simp
  | ok query =>
    cases built : RegexAbsenceCertificate.prepare ctx.first query with
    | none => simp [built]
    | some graph =>
      cases safe : Resource.prepareCheck (UInt64.toNat ctx.cfg.cap) graph <;>
        simp [built, guard, safe]

theorem selected_ready (p : Image pg) (ctx : Canonical.Context) (viaCLI : Bool) (x : Request)
    (width : Observed.InRange x) (pinned : ctx.pin = pin) {ready : Ready}
    (h : run p ctx.route ctx.cfg ctx.first viaCLI x = some (.ok ready)) :
    ready.selection = TextEntry.expected viaCLI x ∧
      Frontend.checked pg.pipeline.base.frontend ctx.cfg ctx.first x = some (ready.input, ready.built) := by
  have selected : ready.selection = TextEntry.expected viaCLI x := by
    rw [run_exact p ctx viaCLI x width pinned] at h
    generalize eq : readSource ctx.cfg x = result at h
    cases result with
    | error => simp at h
    | ok q =>
      obtain ⟨b, _, rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
      have same := Except.ok.inj (Option.some.inj rest)
      rw [← same]
  refine ⟨selected, (checked_ready p ctx viaCLI x width pinned _ _).mp ?_⟩
  rw [← selected]
  exact h

theorem first_error (p : Image pg) (route : Route) (cfg : NativeConfig) (rs : Resources)
    (viaCLI : Bool) (kind : RustSearchMachine.ProductQuery) (left right : String)
    (admitted : route.admitted cfg) (width : left.utf8ByteSize < 2^64)
    (error : FrontendError) (failure : Parse.run cfg left = .error error) :
    run p route cfg rs viaCLI (.pair kind left right) = some (.error (frontendFailure .left error)) := by
  simp [run, TextEntry.select_exact _ _ _ _ _ admitted, TextEntry.expected, read,
    parse_at_exact p cfg .left left width, failure]

theorem second_error (p : Image pg) (ctx : Canonical.Context) (viaCLI : Bool)
    (kind : RustSearchMachine.ProductQuery) (left right : String)
    (width : Observed.InRange (.pair kind left right)) (pinned : ctx.pin = pin)
    (tree : Parsed) (error : FrontendError)
    (parsed : Parse.run ctx.cfg left = .ok tree) (failure : Parse.run ctx.cfg right = .error error) :
    run p ctx.route ctx.cfg ctx.first viaCLI (.pair kind left right) =
      some (.error (frontendFailure .right error)) := by
  rw [run_exact p ctx viaCLI _ width pinned, readSource,
    right_failure_follows ctx.cfg left right tree error parsed failure]
  rfl

theorem ready_model (p : Image pg) (ctx : Canonical.Context) (viaCLI : Bool) (x : Request)
    (width : Observed.InRange x) (pinned : ctx.pin = pin) {ready : Ready}
    (h : run p ctx.route ctx.cfg ctx.first viaCLI x = some (.ok ready)) :
    RelationModel.parse ctx.cfg.policy x = .ok ready.input ∧
      RegexAbsenceCertificate.prepare ctx.first ready.input = some ready.built ∧
      Resource.prepareCheck ctx.cfg.cap.toNat ready.built = true :=
  (Frontend.checked_iff pg.pipeline.base.frontend ctx.cfg ctx.first x _ _ width).mp
    (selected_ready p ctx viaCLI x width pinned h).2

theorem same_preparation (p : Image pg) (ctx : Canonical.Context) (viaCLI other : Bool)
    (x : Request) (width : Observed.InRange x) (pinned : ctx.pin = pin) {ready : Ready}
    (h : run p ctx.route ctx.cfg ctx.first viaCLI x = some (.ok ready)) :
    run p ctx.route ctx.cfg ctx.first other x =
      some (.ok ⟨TextEntry.expected other x, ready.input, ready.built⟩) :=
  (checked_ready p ctx other x width pinned _ _).mpr
    (selected_ready p ctx viaCLI x width pinned h).2

theorem computed (p : Image pg) (ctx : Canonical.Context) (viaCLI : Bool) (x : Request)
    (width : Observed.InRange x) (pinned : ctx.pin = pin) (q : QueryInput)
    (parsed : RelationModel.parse ctx.cfg.policy x = .ok q)
    (resources : Resource.preflight ctx.cfg.cap.toNat ctx.first q = true) :
    ∃ b, run p ctx.route ctx.cfg ctx.first viaCLI x =
      some (.ok ⟨TextEntry.expected viaCLI x, q, b⟩) := by
  obtain ⟨b, prepared, within⟩ := (Resource.preflight_iff _ _ _).mp resources
  exact ⟨b, (checked_ready p ctx viaCLI x width pinned q b).mpr
    ((Frontend.checked_iff pg.pipeline.base.frontend ctx.cfg ctx.first x q b width).mpr
      ⟨parsed, prepared, within⟩)⟩

theorem unary_operand (p : Image pg) (ctx : Canonical.Context) (viaCLI : Bool)
    (pattern : String) (width : Observed.InRange (.empty pattern)) (pinned : ctx.pin = pin)
    {ready : Ready} (h : run p ctx.route ctx.cfg ctx.first viaCLI (.empty pattern) = some (.ok ready)) :
    ∃ a : Compiled,
      ready.built = ⟨.single a.nfa, a.side⟩ ∧
      (RustSearchMachine.eNfa a.nfa a.side).accepts =
        RegexSourceLanguage.PatternLanguage ctx.cfg.policy pattern.toList := by
  obtain ⟨parsed, prepared, _⟩ := ready_model p ctx viaCLI _ width pinned h
  cases source : RustParserAnchors.checkedWhole ctx.cfg.policy pattern with
  | error => simp [RelationModel.parse, source] at parsed
  | ok tree =>
    simp only [RelationModel.parse, source, Except.ok.injEq] at parsed
    rw [← parsed] at prepared
    simp only [RegexAbsenceCertificate.prepare, Bind.bind] at prepared
    obtain ⟨a, compiled, built⟩ := Option.bind_eq_some_iff.mp prepared
    have wide : 1 ≤ ctx.cfg.policy.wordMax := by
      change 1 ≤ MatchRelG3CliEndpoint.wordMax
      decide
    have repeats : ctx.cfg.policy.maxRepeat ≤ ctx.cfg.policy.wordMax :=
      MatchRelG3CliEndpoint.unsigned_bound ctx.cfg.repeatLimit
    refine ⟨a, (Option.some.inj built).symm, ?_⟩
    rw [RegexAbsenceCertificate.compile_operand_exact _ _ _ compiled]
    exact (RustParserSound.parse_sound_and_admissible _ _ _ wide repeats source).2.2.2

theorem pair_operands (p : Image pg) (ctx : Canonical.Context) (viaCLI : Bool)
    (kind : RustSearchMachine.ProductQuery) (left right : String)
    (width : Observed.InRange (.pair kind left right)) (pinned : ctx.pin = pin) {ready : Ready}
    (h : run p ctx.route ctx.cfg ctx.first viaCLI (.pair kind left right) = some (.ok ready)) :
    ∃ a b : Compiled,
      ready.built = ⟨.product kind a.nfa b.nfa, (a.side, b.side)⟩ ∧
      (RustSearchMachine.eNfa a.nfa a.side).accepts =
        RegexSourceLanguage.PatternLanguage ctx.cfg.policy left.toList ∧
      (RustSearchMachine.eNfa b.nfa b.side).accepts =
        RegexSourceLanguage.PatternLanguage ctx.cfg.policy right.toList := by
  obtain ⟨parsed, prepared, _⟩ := ready_model p ctx viaCLI _ width pinned h
  cases l : RustParserAnchors.checkedWhole ctx.cfg.policy left with
  | error => simp [RelationModel.parse, l] at parsed
  | ok first =>
    cases r : RustParserAnchors.checkedWhole ctx.cfg.policy right with
    | error => simp [RelationModel.parse, l, r] at parsed
    | ok second =>
      simp only [RelationModel.parse, l, r, Except.ok.injEq] at parsed
      rw [← parsed] at prepared
      simp only [RegexAbsenceCertificate.prepare, Bind.bind] at prepared
      obtain ⟨a, compiledLeft, further⟩ := Option.bind_eq_some_iff.mp prepared
      obtain ⟨b, compiledRight, built⟩ := Option.bind_eq_some_iff.mp further
      have wide : 1 ≤ ctx.cfg.policy.wordMax := by
        change 1 ≤ MatchRelG3CliEndpoint.wordMax
        decide
      have repeats : ctx.cfg.policy.maxRepeat ≤ ctx.cfg.policy.wordMax :=
        MatchRelG3CliEndpoint.unsigned_bound ctx.cfg.repeatLimit
      refine ⟨a, b, (Option.some.inj built).symm, ?_, ?_⟩
      · rw [RegexAbsenceCertificate.compile_operand_exact _ _ _ compiledLeft]
        exact (RustParserSound.parse_sound_and_admissible _ _ _ wide repeats l).2.2.2
      · rw [RegexAbsenceCertificate.compile_operand_exact _ _ _ compiledRight]
        exact (RustParserSound.parse_sound_and_admissible _ _ _ wide repeats r).2.2.2

end RegexRel.SourceRelation.Checked.TextPreparation

namespace RegexRel.SourceRelation.Checked

open RelationModel (Request)
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)

/-- The checked relation frontend agrees with the source parser, including
its complete first diagnostic. On success it returns the checked caller,
the source-bound AST input and the same prepared graph used by the worker. -/
theorem preparation_refines (ctx : Canonical.Context) {pg : CommandTrace.Program ctx.pin}
    (p : TextPreparation.Image pg) (viaCLI : Bool) (x : Request) (width : Observed.InRange x) :
    TextPreparation.run p ctx.route ctx.cfg ctx.first viaCLI x =
      match TextPreparation.readSource ctx.cfg x with
      | .error error => some (.error error)
      | .ok q => do
        let b ← RegexAbsenceCertificate.prepare ctx.first q
        guard (Resource.prepareCheck ctx.cfg.cap.toNat b)
        return .ok ⟨TextEntry.expected viaCLI x, q, b⟩ :=
  TextPreparation.run_exact p ctx viaCLI x width rfl

end RegexRel.SourceRelation.Checked
