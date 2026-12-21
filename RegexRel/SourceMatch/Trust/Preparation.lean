module

public import RegexRel.SourceMatch.Trust.Parser
public import RegexRel.SourceMatch.Trust.Compiler
public import RegexRel.SourceRelation.Routes

/-! Prepare the exact graph and search profile from checked parser and
compiler programs decoded from the same library image. A parser rejection
retains its source side and diagnostic. Compiler refusal and a rejected
image are modeled by absence of a normal prepared result. The call order
and error conversion refine SourceRelation.Routes. The parser contracts,
representable UTF-8 offsets, and the compiler allocation contracts apply
to both operands. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.Preparation

open RustNfaArena (Resources checkNfa checkNfa_iff)
open RustNfaBackend (Compiled)
open RustParserRecursive (Parsed)
open RustSearchMachine (ProductQuery eNfa)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError)
open RegexAbsenceCertificate (Prepared)
open SourceRelation (FrontendFailure frontendFailure)

def parse (mir : String) (cfg : NativeConfig) (pattern : String) :
    Option (Except FrontendError Parsed) :=
  Parser.runText mir MatchRelB2MirEndpoint.defaultAddress cfg.policy pattern

theorem parse_exact {mir : String} {parser : Parser.Program}
    (checked : Parser.decode mir = some parser) (cfg : NativeConfig) (pattern : String)
    (size : pattern.utf8ByteSize < 2 ^ 64) :
    parse mir cfg pattern = some (SourceMatch.Parse.run cfg pattern) := by
  rw [parse, Parser.run_public_exact checked _ _ _ size, SourceMatch.Parse.run_exact]
  cases ParserSites.parse cfg.policy pattern <;> rfl

/-- Hand the supplied AST, including anchor nodes, to the checked from_expr.
The graph check supplies the dependent well-formed profile required by search. -/
def compileTree (compiler : Compiler.Program) (reserve : Resources) (tree : Parsed) :
    Option Compiled := do
  let graph ← Compiler.fromExpr compiler reserve tree.expr
  if valid : checkNfa reserve graph = true then
    let proof := (checkNfa_iff reserve graph).mp valid
    pure ⟨graph, ⟨reserve, reserve.stateSlots, proof, proof.stateSlots⟩⟩
  else none

theorem compile_tree_exact {mir : String} {compiler : Compiler.Program}
    (checked : Compiler.decode mir = some compiler) (reserve : Resources) (tree : Parsed) :
    compileTree compiler reserve tree = SourceRelation.compileSource reserve tree := by
  rw [compileTree, Compiler.from_expr_exact checked, SourceRelation.compileSource,
    SourceMatch.Build.run_eq, MatchRelC2AnchorErasure.from_expr_anchor_erasure]
  rfl

def buildOne (compiler : Compiler.Program) (reserve : Resources) (tree : Parsed) : Option Prepared :=
  (compileTree compiler reserve tree).map (fun compiled => ⟨.single compiled.nfa, compiled.side⟩)

def buildPair (compiler : Compiler.Program) (kind : ProductQuery)
    (leftReserve rightReserve : Resources) (trees : Parsed × Parsed) : Option Prepared := do
  let first ← compileTree compiler leftReserve trees.1
  let second ← compileTree compiler rightReserve trees.2
  pure ⟨.product kind first.nfa second.nfa, (first.side, second.side)⟩

theorem build_one_exact {mir : String} {compiler : Compiler.Program}
    (checked : Compiler.decode mir = some compiler) (reserve : Resources) (tree : Parsed) :
    buildOne compiler reserve tree = SourceRelation.buildOne reserve tree := by
  simp only [buildOne, SourceRelation.buildOne, compile_tree_exact checked]

theorem build_pair_exact {mir : String} {compiler : Compiler.Program}
    (checked : Compiler.decode mir = some compiler) (kind : ProductQuery)
    (leftReserve rightReserve : Resources) (trees : Parsed × Parsed) :
    buildPair compiler kind leftReserve rightReserve trees =
      SourceRelation.buildPair kind leftReserve rightReserve trees := by
  simp only [buildPair, SourceRelation.buildPair, compile_tree_exact checked]

/-- Parse the right operand only on the left-success arm. Both parse returns
precede all graph allocation. -/
def parsePair (mir : String) (cfg : NativeConfig) (left right : String) :
    Option (Except FrontendFailure (Parsed × Parsed)) := do
  let first ← parse mir cfg left
  match first with
  | .error error => pure (.error (frontendFailure .left error))
  | .ok a =>
    let second ← parse mir cfg right
    match second with
    | .error error => pure (.error (frontendFailure .right error))
    | .ok b => pure (.ok (a, b))

theorem parse_pair_exact {mir : String} {parser : Parser.Program}
    (checked : Parser.decode mir = some parser) (cfg : NativeConfig) (left right : String)
    (leftSize : left.utf8ByteSize < 2 ^ 64) (rightSize : right.utf8ByteSize < 2 ^ 64) :
    parsePair mir cfg left right = some (SourceRelation.parsePair cfg left right) := by
  simp only [parsePair, parse_exact checked cfg left leftSize, parse_exact checked cfg right rightSize,
    SourceRelation.parsePair]
  cases SourceMatch.Parse.run cfg left <;> cases SourceMatch.Parse.run cfg right <;> rfl

def single (mir : String) (cfg : NativeConfig) (reserve : Resources) (pattern : String) :
    Option (Except FrontendFailure Prepared) := do
  let compiler ← Compiler.decode mir
  let parsed ← parse mir cfg pattern
  match parsed with
  | .error error => pure (.error (frontendFailure .regex error))
  | .ok tree => (buildOne compiler reserve tree).map Except.ok

def pair (mir : String) (cfg : NativeConfig) (kind : ProductQuery) (left right : String)
    (leftReserve rightReserve : Resources) : Option (Except FrontendFailure Prepared) := do
  let compiler ← Compiler.decode mir
  let parsed ← parsePair mir cfg left right
  match parsed with
  | .error failure => pure (.error failure)
  | .ok trees => (buildPair compiler kind leftReserve rightReserve trees).map Except.ok

/-- Equality preserves the concrete graph, profile, and entire frontend
diagnostic, in addition to the success or error alternative. -/
theorem single_exact {mir : String} {parser : Parser.Program} {compiler : Compiler.Program}
    (parsed : Parser.decode mir = some parser) (compiled : Compiler.decode mir = some compiler)
    (cfg : NativeConfig) (reserve : Resources) (pattern : String)
    (size : pattern.utf8ByteSize < 2 ^ 64) :
    single mir cfg reserve pattern =
      match SourceMatch.Parse.run cfg pattern with
      | .error error => some (.error (frontendFailure .regex error))
      | .ok tree => (SourceRelation.buildOne reserve tree).map Except.ok := by
  simp only [single, compiled, parse_exact parsed cfg pattern size, Bind.bind, Option.bind,
    build_one_exact compiled, Pure.pure]

theorem pair_exact {mir : String} {parser : Parser.Program} {compiler : Compiler.Program}
    (parsed : Parser.decode mir = some parser) (compiled : Compiler.decode mir = some compiler)
    (cfg : NativeConfig) (kind : ProductQuery) (left right : String)
    (leftReserve rightReserve : Resources)
    (leftSize : left.utf8ByteSize < 2 ^ 64) (rightSize : right.utf8ByteSize < 2 ^ 64) :
    pair mir cfg kind left right leftReserve rightReserve =
      match SourceRelation.parsePair cfg left right with
      | .error failure => some (.error failure)
      | .ok trees => (SourceRelation.buildPair kind leftReserve rightReserve trees).map Except.ok := by
  simp only [pair, compiled, parse_pair_exact parsed cfg left right leftSize rightSize,
    Bind.bind, Option.bind, build_pair_exact compiled, Pure.pure]

theorem left_failure {mir : String} {parser : Parser.Program} {compiler : Compiler.Program}
    (parsed : Parser.decode mir = some parser) (compiled : Compiler.decode mir = some compiler)
    (cfg : NativeConfig) (mode : ProductQuery) (left right : String) (leftReserve rightReserve : Resources)
    (leftSize : left.utf8ByteSize < 2 ^ 64) (error : FrontendError)
    (failed : SourceMatch.Parse.run cfg left = .error error) :
    pair mir cfg mode left right leftReserve rightReserve = some (.error (frontendFailure .left error)) := by
  simp [pair, parsePair, compiled, parse_exact parsed cfg left leftSize, failed]

theorem right_failure {mir : String} {parser : Parser.Program} {compiler : Compiler.Program}
    (parsed : Parser.decode mir = some parser) (compiled : Compiler.decode mir = some compiler)
    (cfg : NativeConfig) (mode : ProductQuery) (left right : String) (leftReserve rightReserve : Resources)
    (leftSize : left.utf8ByteSize < 2 ^ 64) (rightSize : right.utf8ByteSize < 2 ^ 64)
    (tree : Parsed) (error : FrontendError) (accepted : SourceMatch.Parse.run cfg left = .ok tree)
    (failed : SourceMatch.Parse.run cfg right = .error error) :
    pair mir cfg mode left right leftReserve rightReserve = some (.error (frontendFailure .right error)) := by
  rw [pair_exact parsed compiled cfg mode left right leftReserve rightReserve leftSize rightSize,
    SourceRelation.right_failure_follows cfg left right tree error accepted failed]

theorem single_graph {mir : String} {parser : Parser.Program} {compiler : Compiler.Program}
    (parserChecked : Parser.decode mir = some parser) (compilerChecked : Compiler.decode mir = some compiler)
    (cfg : NativeConfig) (pattern : String) (reserve : Resources) (tree : Parsed)
    (size : pattern.utf8ByteSize < 2 ^ 64) (machine : reserve.wordMax = MatchRelG3CliEndpoint.wordMax)
    (parsed : SourceMatch.Parse.run cfg pattern = .ok tree) (space : SourceMatch.Build.Space reserve tree) :
    ∃ graph : Compiled, single mir cfg reserve pattern = some (.ok ⟨.single graph.nfa, graph.side⟩) ∧
      (eNfa graph.nfa graph.side).accepts = RegexSourceLanguage.PatternLanguage cfg.policy pattern.toList ∧
      SourceMatch.Build.Evidence reserve pattern tree graph.nfa := by
  obtain ⟨graph, built, language, evidence⟩ :=
    SourceRelation.compile_source_graph cfg pattern tree reserve machine parsed space
  refine ⟨graph, ?_, language, evidence⟩
  rw [single_exact parserChecked compilerChecked cfg reserve pattern size, parsed]
  simp [SourceRelation.buildOne, built]

theorem pair_graphs {mir : String} {parser : Parser.Program} {compiler : Compiler.Program}
    (parserChecked : Parser.decode mir = some parser) (compilerChecked : Compiler.decode mir = some compiler)
    (cfg : NativeConfig) (kind : ProductQuery) (left right : String) (first second : Parsed)
    (leftReserve rightReserve : Resources) (payloadBytes : Nat)
    (leftSize : left.utf8ByteSize < 2 ^ 64) (rightSize : right.utf8ByteSize < 2 ^ 64)
    (firstMachine : leftReserve.wordMax = MatchRelG3CliEndpoint.wordMax)
    (secondMachine : rightReserve.wordMax = MatchRelG3CliEndpoint.wordMax)
    (parsed : SourceRelation.parsePair cfg left right = .ok (first, second))
    (space : SourceRelation.PairReserve leftReserve rightReserve first second payloadBytes) :
    ∃ a b : Compiled, pair mir cfg kind left right leftReserve rightReserve =
        some (.ok ⟨.product kind a.nfa b.nfa, (a.side, b.side)⟩) ∧
      (eNfa a.nfa a.side).accepts = RegexSourceLanguage.PatternLanguage cfg.policy left.toList ∧
      (eNfa b.nfa b.side).accepts = RegexSourceLanguage.PatternLanguage cfg.policy right.toList ∧
      SourceMatch.Build.Evidence leftReserve left first a.nfa ∧
      SourceMatch.Build.Evidence rightReserve right second b.nfa := by
  obtain ⟨a, b, built, leftLanguage, rightLanguage, leftEvidence, rightEvidence⟩ :=
    SourceRelation.binary_graphs cfg kind left right first second leftReserve rightReserve payloadBytes
      firstMachine secondMachine parsed space
  refine ⟨a, b, ?_, leftLanguage, rightLanguage, leftEvidence, rightEvidence⟩
  rw [pair_exact parserChecked compilerChecked cfg kind left right leftReserve rightReserve leftSize rightSize,
    parsed]
  simp [built]

end RegexRel.SourceMatch.Trust.Preparation
