module

public import RegexRel.SourceMatch.Trust.MatchExecution
public import RegexRel.SourceMatch.Trust.RecursiveParser
public import RegexRel.SourceMatch.Trust.Closure
public import RegexRel.SourceRelation.Checked.Observed

/-! Original-text preparation with one decoded grammar and compiler.
This preflight computes the mathematical query and the graph profile from
the same trees. The analysis has no externally supplied parse or graph.
Input byte widths and finite reserves remain explicit. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.Frontend

open SourceRelation (FrontendFailure frontendFailure)
open RelationModel (Request)
open RegexScalarCodec (QueryInput)
open RegexAbsenceCertificate (Prepared)
open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Resources checkNfa checkNfa_iff)
open RustParserRecursive (Parsed)

structure Image (mir : String) where
  grammar : RecursiveParser.Image mir
  compiler : Compiler.Program
  compiled : Compiler.decode mir = some compiler

def decode (mir : String) : Option (Image mir) := do
  let grammar ← RecursiveParser.decode mir
  match hc : Compiler.decode mir with
  | none => none
  | some compiler => some ⟨grammar,compiler,hc⟩

variable {mir : String}

def read (image : Image mir) (cfg : NativeConfig) :
    Request → Option (Except FrontendFailure QueryInput)
  | .empty t => do
    match ← RecursiveParser.parse image.grammar cfg t with
    | .error e => return .error (frontendFailure .regex e)
    | .ok a => return .ok (.single (.source t a.expr))
  | .pair k l r => do
    match ← RecursiveParser.parse image.grammar cfg l with
    | .error e => return .error (frontendFailure .left e)
    | .ok a =>
      match ← RecursiveParser.parse image.grammar cfg r with
      | .error e => return .error (frontendFailure .right e)
      | .ok b => return .ok (.paired k (.source l a.expr) (.source r b.expr))

theorem left_stops (image : Image mir) (cfg : NativeConfig) (k : RustSearchMachine.ProductQuery)
    (l r : String) (width : l.utf8ByteSize < 2^64) {error}
    (failure : Parse.run cfg l = .error error) :
    read image cfg (.pair k l r) = some (.error (frontendFailure .left error)) := by
  simp [read,RecursiveParser.parse_exact image.grammar cfg l width,failure]

theorem right_stops (image : Image mir) (cfg : NativeConfig) (k : RustSearchMachine.ProductQuery)
    (l r : String) (width : l.utf8ByteSize < 2^64) (size : r.utf8ByteSize < 2^64) {tree error}
    (first : Parse.run cfg l = .ok tree) (failure : Parse.run cfg r = .error error) :
    read image cfg (.pair k l r) = some (.error (frontendFailure .right error)) := by
  simp [read,RecursiveParser.parse_exact image.grammar cfg l width,
    RecursiveParser.parse_exact image.grammar cfg r size,first,failure]

open SourceRelation.Checked.Observed (InRange)

theorem read_iff (image : Image mir) (cfg : NativeConfig) (x : Request) (q : QueryInput)
    (width : InRange x) :
    read image cfg x = some (.ok q) ↔ RelationModel.parse cfg.policy x = .ok q := by
  have fails (t : String) (e) (bad : Parse.run cfg t = .error e) :
      ∃ reason, RustParserAnchors.checkedWhole cfg.policy t = .error reason := by
    cases h : RustParserAnchors.checkedWhole cfg.policy t with
    | error reason => exact ⟨reason,rfl⟩
    | ok a => rw [(SourceRelation.model_parse_operand cfg t a).mpr h] at bad; contradiction
  cases x with
  | empty t =>
    cases h : Parse.run cfg t with
    | error e =>
      obtain ⟨f,hf⟩ := fails t e h
      simp [read,RecursiveParser.parse_exact image.grammar cfg t width,h,RelationModel.parse,hf]
    | ok a =>
      simp [read,RecursiveParser.parse_exact image.grammar cfg t width,h,RelationModel.parse,
        (SourceRelation.model_parse_operand cfg t a).mp h]
  | pair k l r =>
    cases h : Parse.run cfg l with
    | error e =>
      obtain ⟨f,hf⟩ := fails l e h
      simp [left_stops image cfg k l r width.1 h,RelationModel.parse,hf]
    | ok a =>
      have first := (SourceRelation.model_parse_operand cfg l a).mp h
      cases g : Parse.run cfg r with
      | error e =>
        obtain ⟨f,hf⟩ := fails r e g
        simp [right_stops image cfg k l r width.1 width.2 h g,RelationModel.parse,first,hf]
      | ok b =>
        simp [read,RecursiveParser.parse_exact image.grammar cfg l width.1,
          RecursiveParser.parse_exact image.grammar cfg r width.2,h,g,RelationModel.parse,
          first,(SourceRelation.model_parse_operand cfg r b).mp g]

def operand (image : Image mir) (rs : Resources) (expr : RustAstAdapter.Expr) :
    Option RustNfaBackend.Compiled :=
  if RustPublicInput.checkDirectAst rs expr = true ∧ RustNfaCompile.BuildEnvelope rs [] expr then do
    let graph ← Compiler.fromExpr image.compiler rs expr
    if ok : checkNfa rs graph = true then
      let proof := (checkNfa_iff rs graph).mp ok
      some ⟨graph, ⟨rs, rs.stateSlots, proof, proof.stateSlots⟩⟩
    else none
  else none

theorem operand_exact (image : Image mir) (rs : Resources) (expr : RustAstAdapter.Expr) :
    operand image rs expr = RegexAbsenceCertificate.compileOperand rs expr := by
  unfold operand RegexAbsenceCertificate.compileOperand RustNfaBackend.compile
  rw [Compiler.from_expr_exact image.compiled]

def build (image : Image mir) (rs : Resources) : QueryInput → Option Prepared
  | .single a => do
    let g ← operand image rs a.ast
    pure ⟨.single g.nfa,g.side⟩
  | .paired k a b => do
    let g ← operand image rs a.ast
    let h ← operand image rs b.ast
    pure ⟨.product k g.nfa h.nfa,(g.side,h.side)⟩

theorem build_exact (image : Image mir) (rs : Resources) (q : QueryInput) :
    build image rs q = RegexAbsenceCertificate.prepare rs q := by
  cases q <;> simp only [build,operand_exact,RegexAbsenceCertificate.prepare]

/-- A single successful value binds the concrete ordered graph pair to its
original parse. An unavailable proof of arithmetic safety causes the
preflight to refuse. This is separate from a backend UNKNOWN. -/
def checked (image : Image mir) (cfg : NativeConfig) (rs : Resources) (x : Request) :
    Option (QueryInput × Prepared) := do
  let .ok q ← read image cfg x | none
  let b ← build image rs q
  if SourceRelation.Resource.prepareCheck cfg.cap.toNat b then some (q,b) else none

theorem checked_iff (image : Image mir) (cfg : NativeConfig) (rs : Resources) (x : Request)
    (q : QueryInput) (b : Prepared) (width : InRange x) :
    checked image cfg rs x = some (q,b) ↔
      RelationModel.parse cfg.policy x = .ok q ∧
      RegexAbsenceCertificate.prepare rs q = some b ∧
      SourceRelation.Resource.prepareCheck cfg.cap.toNat b = true := by
  rw [← read_iff image cfg x q width,← build_exact image rs q]
  constructor
  · intro h
    unfold checked at h
    obtain ⟨out,ht,thenRun⟩ := Option.bind_eq_some_iff.mp h
    cases out with
    | error => contradiction
    | ok a =>
      obtain ⟨graph,hb,last⟩ := Option.bind_eq_some_iff.mp thenRun
      split at last
      · rename_i ok
        cases last
        exact ⟨ht,hb,ok⟩
      · contradiction
  · rintro ⟨h,g,ok⟩
    simp [checked,h,g,ok]

theorem planned_success (image : Image mir) (cfg : NativeConfig) (x : Request)
    (q : QueryInput) (width : InRange x)
    (parsed : read image cfg x = some (.ok q)) :
    let rs := RelationModel.Admission.allocation cfg.policy.wordMax q
    (∃ b, checked image cfg rs x = some (q,b)) ↔
      SourceRelation.Resource.preflight cfg.cap.toNat rs q = true := by
  dsimp only
  rw [SourceRelation.Resource.preflight_iff]
  exact exists_congr fun b => by rw [checked_iff image cfg _ _ _ _ width,
    (read_iff image cfg x q width).mp parsed]; simp

end RegexRel.SourceMatch.Trust.Frontend

/-! Match uses the same recursive grammar as relation preparation. The
decoded closure runs at the start and after every advance for both the
worker and report replay. All three decoders read the report image. -/
namespace RegexRel.SourceMatch.Trust.Frontend.Match

open MatchRelG3RawNfa (NativeConfig resultRecord)
open RustNfaArena (Resources)
open RustParserAnchors (eraseAnchors)

structure Certificate (files : PublicPin.Files) where
  exec : MatchExecution.Certificate files
  grammar : RecursiveParser.Image exec.base.report.text
  closure : Closure.Program
  bound : Closure.decode exec.base.report.text = some closure

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  let exec ← MatchExecution.certify files
  let grammar ← RecursiveParser.decode exec.base.report.text
  match h : Closure.decode exec.base.report.text with
  | none => none
  | some closure => return ⟨exec,grammar,closure,h⟩

variable {files : PublicPin.Files}

def methods (c : Certificate files) : MatchRelA4Matches.Methods :=
  ⟨Closure.start c.exec.base.methods c.closure, Closure.step c.exec.base.methods c.closure,
    NfaServices.accept c.exec.base.methods⟩

theorem methods_exact (c : Certificate files) : methods c = c.exec.base.link := by
  have start : Closure.start c.exec.base.methods c.closure = NfaServices.start c.exec.base.methods := by
    funext g slots
    rw [Closure.start_exact _ c.bound,NfaServices.start_exact]
  have step : Closure.step c.exec.base.methods c.closure = NfaServices.step c.exec.base.methods := by
    funext g slots ids ch
    rw [Closure.step_exact _ c.bound,NfaServices.step_exact]
  rw [methods,start,step]
  rfl

def prepare (c : Certificate files) (rs : Resources) (cfg : NativeConfig) (pattern : String) :
    Option MatchPipeline.Prepared := do
  let parsed ← RecursiveParser.run c.grammar MatchRelB2MirEndpoint.defaultAddress cfg.policy pattern
  match parsed with
  | .error diagnostic => pure (.error diagnostic)
  | .ok tree =>
    let graph ← Compiler.fromExpr c.exec.base.compiler rs (eraseAnchors tree.expr)
    pure (.ok (tree,graph))

theorem prepare_exact (c : Certificate files) (rs : Resources) (cfg : NativeConfig) (pattern : String) :
    prepare c rs cfg pattern = MatchPipeline.prepare c.exec.base rs cfg pattern := by
  rw [prepare,RecursiveParser.substitute]
  rfl

def analyze (c : Certificate files) (rs : Resources)
    (time : Public.Time) (cfg : NativeConfig) (pattern subject : String) :
    Option MatchPipeline.Analyzed := do
  let prepared ← prepare c rs cfg pattern
  match prepared with
  | .error e => return .error e
  | .ok (_,graph) =>
    MatchExecution.analyzePrepared c.exec (methods c) rs time cfg graph subject

def run (files : PublicPin.Files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern subject : String) : Option MatchPipeline.Analyzed := do
  let c ← certify files
  analyze c rs time cfg pattern subject

/-- Substitution is unconditional on the input. This includes parse errors,
insufficient slots and failed worker or validation calls. -/
theorem analyze_exact (c : Certificate files) (rs : Resources)
    (time : Public.Time) (cfg : NativeConfig) (pattern subject : String) :
    analyze c rs time cfg pattern subject =
      MatchExecution.analyze c.exec rs time cfg pattern subject := by
  rw [analyze,prepare_exact,methods_exact]
  rfl

theorem frontend_failure (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern subject : String) (size : pattern.utf8ByteSize < 2^64)
    {diagnostic : MatchRelA4Unsupported.FrontendError}
    (failed : Parse.run cfg pattern = .error diagnostic) :
    analyze c rs time cfg pattern subject = some (.error diagnostic) := by
  rw [analyze_exact]
  exact MatchExecution.frontend_failure c.exec rs time cfg pattern subject size failed

theorem checked_analysis_refines {rs : Resources} {time : Public.Time} {cfg : NativeConfig}
    {pattern subject : String} (c : Certificate files)
    (domain : Public.Domain rs time cfg pattern subject)
    (admitted : RegexSourceLanguage.TextAdmission cfg.policy pattern.toList) :
    ∃ tree graph model observed outcome out,
      Public.Detail files.nfa rs time cfg pattern subject tree graph model observed outcome ∧
      let x := Public.invocation rs time.worker cfg graph subject
      let record := resultRecord cfg time.measured graph time.worker subject model
      prepare c rs cfg pattern = some (.ok (tree, graph)) ∧
      MatchExecution.execute c.exec.program (Seen.calls Public.collisions) (methods c) x = .ok out ∧
      Timed.Correct (Seen.laws Public.collisions) x 0 model out ∧
      MatchExecution.validate c.exec (methods c) cfg time.measured x out.live.report =
        some (record, .ok ()) ∧
      analyze c rs time cfg pattern subject = some (.ok (record, .ok ())) ∧
      Public.analyze files rs time cfg pattern subject = some (.ok (.inl record), [.graph,.expression]) ∧
      Public.Answer (Public.Fit rs time cfg pattern subject)
        (Public.Member cfg pattern subject) record := by
  simp only [prepare_exact,methods_exact,analyze_exact]
  exact MatchExecution.checked_analysis_refines c.exec domain admitted

end RegexRel.SourceMatch.Trust.Frontend.Match
