module

public import RegexRel.SourceMatch.Trust.ClassCleanup
public import RegexRel.SourceMatch.Trust.PublicMatchOwnership

/-! One admitted image drives charset parsing, parser exits, arena
publication, the timed worker, report construction, independent replay and
analyzer cleanup. Intermediate ownership observations can be inspected
alongside the public result. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.PublicMatchExecution

open MatchRelA4Unsupported (FrontendError)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Lift (Out Wire)
open MatchRelG3CliControl (AnalysisError)
open MatchRelG3Analyze (Cleanup)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open RustNfaArena (Nfa Resources)

abbrev ImageText {files : PublicPin.Files} (c : CharsetMatch.Certificate files) :=
  c.base.decoded.base.prior.base.shared.outer.core.exec.base.report.text

structure Certificate (files : PublicPin.Files) where
  charset : CharsetMatch.Certificate files
  classProgram : ClassCleanup.Program
  recursive : RecursiveCleanup.Program
  parserExit : ParserCleanup.Program
  arena : ArenaOwnership.Program
  analyzerExit : MatchCleanup.Program
  witness : MatchCleanup.WitnessEdit
  diagnostic : PublicMatchOwnership.Program
  classChecked : ClassCleanup.decode (ImageText charset) = some classProgram
  recursiveChecked : RecursiveCleanup.decode (ImageText charset) = some recursive
  parserChecked : ParserCleanup.decode (ImageText charset) = some parserExit
  arenaChecked : ArenaOwnership.decode (ImageText charset) = some arena
  analyzerChecked : MatchCleanup.decode (ImageText charset) = some analyzerExit
  witnessChecked : MatchCleanup.decodeWitness (ImageText charset) = some witness
  diagnosticChecked : PublicMatchOwnership.decode (ImageText charset) = some diagnostic

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  let charset ← CharsetMatch.certify files
  match hc : ClassCleanup.decode (ImageText charset),
      hr : RecursiveCleanup.decode (ImageText charset),
      hp : ParserCleanup.decode (ImageText charset),
      ha : ArenaOwnership.decode (ImageText charset),
      hm : MatchCleanup.decode (ImageText charset),
      hw : MatchCleanup.decodeWitness (ImageText charset),
      hd : PublicMatchOwnership.decode (ImageText charset) with
  | some classes, some recursive, some parserExit, some arena, some analyzerExit,
      some witness, some diagnostic =>
    return ⟨charset,classes,recursive,parserExit,arena,analyzerExit,witness,diagnostic,hc,hr,hp,ha,hm,hw,hd⟩
  | _, _, _, _, _, _, _ => none

def parser (c : Certificate files) : ClassCleanup.Image (ImageText c.charset) :=
  ⟨CharsetMatch.parser c.charset, c.classProgram, c.classChecked⟩

def parse (p : RecursiveCleanup.Program) (exit : ParserCleanup.Program) (im : ClassCleanup.Image mir)
    (cfg : NativeConfig) (pattern : String) : Option RecursiveCleanup.ParsedRun := do
  if width : pattern.utf8ByteSize < 2^64 then
    let sh := im.base.norm.classes.sh
    let s := ClassRoute.boot sh.esc.cls pattern width
    let traced := ClassCleanup.grammar p im MatchRelB2MirEndpoint.defaultAddress cfg.policy s
    let root ← RecursiveCleanup.finish exit sh s (RecursiveCleanup.recursiveOutput traced.output)
    match root.output with
    | .ok _ => return ⟨root,traced.events⟩
    | .error e =>
      let hinted ← Parser.defaulted sh.esc.cls.cursor.lexical.parser.base.parser e
      return ⟨{root with output := .error hinted},traced.events⟩
  else none

theorem parse_exit_exact (p : RecursiveCleanup.Program) (bound : p = RecursiveCleanup.canonical)
    (exit : ParserCleanup.Program) (im : ClassCleanup.Image mir) (cfg : NativeConfig) (pattern : String) :
    (parse p exit im cfg pattern).map RecursiveCleanup.ParsedRun.result =
      ParserCleanup.parse exit im.base.norm.classes.sh cfg pattern := by
  unfold parse ParserCleanup.parse
  by_cases room : pattern.utf8ByteSize < 2^64
  · rw [dite_eq_left room, dite_eq_left room]
    dsimp only
    rw [ClassCleanup.grammar_output p bound, CharsetMatch.recurse_exact, ClassMatch.recurse_exact,
      ClassCompilation.recurse_exact, RecursiveCleanup.finish_exact]
    rcases ParserCleanup.inner exit im.base.norm.classes.sh MatchRelB2MirEndpoint.defaultAddress cfg.policy
      (ClassRoute.boot im.base.norm.classes.sh.esc.cls pattern room) with _ | ⟨out,drops⟩
    · rfl
    · cases out with
      | ok => rfl
      | error e =>
        simp only [Bind.bind, Option.bind_some, Pure.pure]
        cases Parser.defaulted im.base.norm.classes.sh.esc.cls.cursor.lexical.parser.base.parser e <;> rfl
  · rw [dite_eq_right room, dite_eq_right room]
    rfl

theorem parse_exact {p : RecursiveCleanup.Program} {exit : ParserCleanup.Program}
    (nested : RecursiveCleanup.decode mir = some p) (checked : ParserCleanup.decode mir = some exit)
    (im : ClassCleanup.Image mir) (cfg : NativeConfig) (pattern : String) :
    (parse p exit im cfg pattern).map (ParserCleanup.Result.output ∘ RecursiveCleanup.ParsedRun.result) =
      CharsetMatch.parse im.base cfg pattern := by
  rw [← Option.map_map, parse_exit_exact p (RecursiveCleanup.decode_exact nested).2.1,
    ParserCleanup.parse_exact checked, CharsetMatch.parse_substitute, ClassMatch.parse_substitute,
    ClassCompilation.substitute]

def prepare (c : Certificate files) (rs : Resources) (cfg : NativeConfig) (pattern : String) :
    Option (MatchPipeline.Prepared × List (Nat × Nat) × List RecursiveCleanup.Event) := do
  let parsed ← parse c.recursive c.parserExit (parser c) cfg pattern
  match parsed.result.output with
  | .error e => return (.error e, parsed.result.drops, parsed.events)
  | .ok tree =>
    let base := c.charset.base.decoded.base
    let graph ← ArenaOwnership.fromExpr c.arena base.nodes base.prior.base.shared.compiler
      base.prior.base.shared.outer.core.exec.base.compiler Build.witness rs (eraseAnchors tree.expr)
    return (.ok (tree,graph), parsed.result.drops, parsed.events)

theorem prepare_exact (c : Certificate files) (rs : Resources) (cfg : NativeConfig) (pattern : String) :
    (prepare c rs cfg pattern).map Prod.fst = CharsetMatch.prepare c.charset rs cfg pattern := by
  unfold prepare CharsetMatch.prepare
  have exactParse := parse_exact c.recursiveChecked c.parserChecked (parser c) cfg pattern
  change _ = CharsetMatch.parse (CharsetMatch.parser c.charset) cfg pattern at exactParse
  rw [← exactParse]
  have compiler := c.charset.base.decoded.base.prior.base.shared.outer.core.exec.base.compilerDecoded
  simp only [ArenaOwnership.from_expr_exact c.arenaChecked compiler]
  rcases parse c.recursive c.parserExit (parser c) cfg pattern with _ | ⟨⟨out,drops⟩,events⟩
  · rfl
  · cases out with
    | error => rfl
    | ok tree =>
      simp only [Bind.bind, Option.bind_some, Option.map_some, Function.comp_apply]
      cases ConstructorRoute.fromExpr _ _ _ _ rs (eraseAnchors tree.expr) <;> rfl

/-- The published graph preserves both endpoints and the arena of the
Thompson builder run on the expression returned by the parser. -/
theorem prepared_graph (c : Certificate files) (rs : Resources) (cfg : NativeConfig)
    (pattern : String) (width : pattern.utf8ByteSize < 2^64)
    {tree : Parsed} {graph : Nfa} {drops : List (Nat × Nat)}
    {events : List RecursiveCleanup.Event}
    (returned : prepare c rs cfg pattern = some (.ok (tree,graph),drops,events)) :
    Parse.run cfg pattern = .ok tree ∧ Build.run rs tree = some graph ∧ RustNfaArena.NfaWF rs graph := by
  unfold prepare at returned
  obtain ⟨parsed, sawParse, published⟩ := Option.bind_eq_some_iff.mp returned
  cases out : parsed.result.output with
  | error e =>
    rw [out] at published
    cases published
  | ok child =>
    rw [out] at published
    obtain ⟨built, sawBuild, same⟩ := Option.bind_eq_some_iff.mp published
    cases same
    have grammar := parse_exact c.recursiveChecked c.parserChecked (parser c) cfg pattern
    rw [sawParse, Option.map_some, Function.comp_apply, out, CharsetMatch.parse_exact _ _ _ width] at grammar
    let base := c.charset.base.decoded.base
    have body := base.prior.base.shared.outer.core.exec.base.compilerDecoded
    rw [ArenaOwnership.from_expr_exact c.arenaChecked body, ConstructorRoute.from_expr_exact base.bound body] at sawBuild
    have transfer := base.prior.base.shared.compiled
    refine ⟨(Option.some.inj grammar).symm, ?_, SharedRoute.compiled_valid transfer body sawBuild⟩
    rw [Build.run_eq, ← Compiler.from_expr_exact body, ← CompileRoute.from_expr_exact transfer body]
    exact sawBuild

structure Analysis where
  worker : Timed.Output Seen.Table
  report : MatchReport.Record
  validation : Except MatchRelA4ValidateDecode.Error Unit
  replacedInput : List (Option String)
  replacedRelation : List String

def Analysis.project (a : Analysis) : MatchPipeline.Analyzed :=
  .ok (a.report, a.validation)

def analyze (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (graph : Nfa) (input : String) : Option Analysis := do
  let route := c.charset.base.decoded.base.prior
  let methods := EdgeRoute.methods (CombinedMatch.stepper route.base)
  let cert := route.base.shared.outer.core.exec
  let x := Public.invocation rs time.worker cfg graph input
  let actual ← (DecodedMatch.worker cert.program (Seen.calls Public.collisions) methods x).toOption
  let (draft, replacedInput) ← PublicMatchOwnership.draft c.diagnostic cfg time.measured graph input
    actual.live.report
  let report := cert.base.report
  let iterator := {route.iter with edges := CombinedMatch.stepper route.base}
  let updated ← MatchCleanup.validateWitness c.witness report.report (ScalarRoute.replay iterator x.slots)
    (reportServicesFromTimings report.timings MatchRelG3Diagnostic.debugString time.measured.validationMs)
    (MatchRelA4ValidateRefine.ofRecord draft) graph input
  return ⟨actual, MatchRelA4ValidateRefine.toRecord updated.report, updated.status,
    replacedInput, updated.released⟩

theorem analyze_exact (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (graph : Nfa) (input : String) :
    (analyze c rs time cfg graph input).map Analysis.project =
      DecodedMatch.analyzePrepared c.charset.base.decoded rs time cfg graph input := by
  unfold analyze DecodedMatch.analyzePrepared
  simp only [Bind.bind, Option.map_bind, Function.comp_apply]
  congr
  funext actual
  rw [← PublicMatchOwnership.draft_exact c.diagnosticChecked]
  rcases PublicMatchOwnership.draft c.diagnostic cfg time.measured graph input actual.live.report
    with _ | ⟨draft, released⟩
  · rfl
  · simp only [Option.map_some, Option.bind_some]
    rw [← MatchCleanup.validate_witness_exact c.witnessChecked]
    cases MatchCleanup.validateWitness c.witness _ _ _ (MatchRelA4ValidateRefine.ofRecord draft) graph input <;> rfl

structure Result where
  output : Except AnalysisError Out × List Cleanup
  parserDrops : List (Nat × Nat)
  recursiveEvents : List RecursiveCleanup.Event
  analysis : Option Analysis

def run (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Option Result := do
  let (prepared,parserDrops,recursiveEvents) ← prepare c rs cfg pattern
  match prepared with
  | .error e =>
    let output ← MatchRoute.finish time cfg pattern input (.error e)
    return ⟨output, parserDrops, recursiveEvents, none⟩
  | .ok (tree,graph) =>
    let a ← analyze c rs time cfg graph input
    let output ← MatchCleanup.finish c.analyzerExit tree graph a.report a.validation
    return ⟨output, parserDrops, recursiveEvents, some a⟩

def execute (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Wire :=
  (run c rs time cfg pattern input).map Result.output

theorem execute_exact (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) :
    execute c rs time cfg pattern input = CharsetMatch.execute c.charset rs time cfg pattern input := by
  unfold execute run CharsetMatch.execute SharedRoute.consume
  rw [← prepare_exact c]
  rcases prepare c rs cfg pattern with _ | ⟨out, drops, events⟩
  · rfl
  · cases out with
    | error e =>
      simp only [Bind.bind, Option.map_some, Option.bind_some, pure]
      cases MatchRoute.finish time cfg pattern input (.error e) <;> rfl
    | ok pair =>
      rcases pair with ⟨tree,graph⟩
      simp only [Bind.bind, Option.map_some, Option.bind_some]
      rw [← analyze_exact c]
      cases analyze c rs time cfg graph input with
      | none => rfl
      | some a =>
        simp only [Option.map_some, Option.bind_some, Analysis.project]
        rw [MatchCleanup.finish_exact c.analyzerChecked time cfg pattern input]
        cases MatchRoute.finish time cfg pattern input (.ok (a.report, a.validation)) <;> rfl

theorem public_eq (c : Certificate files) (domain : Public.Domain rs time cfg pattern input) :
    execute c rs time cfg pattern input = Public.analyze files rs time cfg pattern input :=
  (execute_exact c rs time cfg pattern input).trans (CharsetMatch.public_eq c.charset domain)

theorem complete (c : Certificate files) (domain : Public.Domain rs time cfg pattern input) :
    Public.Result files.nfa rs time cfg pattern input (execute c rs time cfg pattern input) := by
  rw [execute_exact]
  exact CharsetMatch.complete c.charset domain

theorem early (c : Certificate files) (width : pattern.utf8ByteSize < 2^64)
    {error : FrontendError} (failed : Parse.run cfg pattern = .error error) :
    execute c rs time cfg pattern input = MatchRoute.finish time cfg pattern input (.error error) := by
  rw [execute_exact, CharsetMatch.early c.charset width failed]

/-- Even with arbitrary worker budgets, a returned grammar diagnostic has
no analysis trace. Its parser releases survive the public conversion. -/
theorem early_observation (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) (width : pattern.utf8ByteSize < 2^64)
    (error : FrontendError) (failed : Parse.run cfg pattern = .error error) :
    ∃ drops events, run c rs time cfg pattern input =
      (MatchRoute.finish time cfg pattern input (.error error)).map
        (fun out => ⟨out, drops, events, none⟩) := by
  have observed := parse_exact c.recursiveChecked c.parserChecked (parser c) cfg pattern
  rw [CharsetMatch.parse_exact _ _ _ width, failed] at observed
  obtain ⟨parsed, ran, typed⟩ := Option.map_eq_some_iff.mp observed
  refine ⟨parsed.result.drops, parsed.events, ?_⟩
  change parsed.result.output = .error error at typed
  simp only [run, prepare, ran, Bind.bind, Option.bind_some, typed, pure]
  cases MatchRoute.finish time cfg pattern input (.error error) <;> rfl

theorem analysis_worker (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (graph : Nfa) (input : String) (a : Analysis)
    (observed : analyze c rs time cfg graph input = some a) :
    let route := c.charset.base.decoded.base.prior
    DecodedMatch.worker route.base.shared.outer.core.exec.program (Seen.calls Public.collisions)
      (EdgeRoute.methods (CombinedMatch.stepper route.base))
      (Public.invocation rs time.worker cfg graph input) = .ok a.worker := by
  dsimp only
  have projection := observed
  simp only [analyze, Bind.bind] at projection
  obtain ⟨actual, ran, finish⟩ := Option.bind_eq_some_iff.mp projection
  obtain ⟨⟨draft, replacedInput⟩, _, finish⟩ := Option.bind_eq_some_iff.mp finish
  obtain ⟨updated, _, same⟩ := Option.bind_eq_some_iff.mp finish
  cases same
  let route := c.charset.base.decoded.base.prior
  generalize DecodedMatch.worker route.base.shared.outer.core.exec.program
    (Seen.calls Public.collisions) (EdgeRoute.methods (CombinedMatch.stepper route.base))
    (Public.invocation rs time.worker cfg graph input) = worker at ran ⊢
  cases worker <;> simp_all [Except.toOption]

/-- A completed analysis exposes the worker result for the graph actually
published by the charset parser and owned arena path. -/
theorem run_worker (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) (result : Result) (a : Analysis)
    (returned : run c rs time cfg pattern input = some result)
    (trace : result.analysis = some a) :
    ∃ tree graph,
      prepare c rs cfg pattern = some (.ok (tree, graph), result.parserDrops, result.recursiveEvents) ∧
      let route := c.charset.base.decoded.base.prior
      DecodedMatch.worker route.base.shared.outer.core.exec.program (Seen.calls Public.collisions)
        (EdgeRoute.methods (CombinedMatch.stepper route.base))
        (Public.invocation rs time.worker cfg graph input) = .ok a.worker := by
  unfold run at returned
  obtain ⟨⟨prepared, drops, events⟩, ran, closed⟩ := Option.bind_eq_some_iff.mp returned
  cases prepared with
  | error e =>
    obtain ⟨output, _, same⟩ := Option.bind_eq_some_iff.mp closed
    cases same
    cases trace
  | ok pair =>
    obtain ⟨tree, graph⟩ := pair
    obtain ⟨actual, analyzed, closed⟩ := Option.bind_eq_some_iff.mp closed
    obtain ⟨output, _, same⟩ := Option.bind_eq_some_iff.mp closed
    cases same
    cases trace
    exact ⟨tree, graph, ran, analysis_worker c rs time cfg graph input a analyzed⟩

end RegexRel.SourceMatch.Trust.PublicMatchExecution
