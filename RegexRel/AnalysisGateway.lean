module

public import RegexRel.AnalysisDispatch
public import RegexRel.RustParserComplete
public import RegexRel.RustDebugChar

@[expose] public section
namespace RegexRel.AnalysisGateway

open SliceGrammar RustNfaArena
open RustParserLeaves (Failure)
open RustParserAnchors (checkedWhole)
open RustSearchExpand (ObservationSupply)
open RegexSourceLanguage (Policy)
open AnalysisDispatch (Output render)
open RustNfaMatch (Report)

def adapterGrammar : Codec (Bool) :=
  frame "    fn match_input(\n        &self,\n        _expr: &crate::ast::Expr,\n        nfa: &Nfa,\n        input: &str,\n        config: &Config,\n    ) -> BackendResult {\n        nfa_match_input(nfa, "
    (branch 'i' '"' "nput, config)" "\", config)") "\n    }\n"

def adapterText := printCode adapterGrammar (true)

def identityGrammar : Codec (Bool) :=
  frame "#[derive(Clone, Copy, Debug, Default)]\npub struct AutomataBackend;\n\nimpl RelationBackend for AutomataBackend {\n    fn name(&self) -> &'static str {\n        \""
    (branch 'i' 'o' "n_process_automata\"" "ther\"") "\n    }\n\n    fn version(&self) -> &'static str {\n        env!(\"CARGO_PKG_VERSION\")\n    }\n\n    fn analyze_binary(\n        &self,\n        query: Query,\n        left: &Nfa,\n        right: &Nfa,\n        config: &Config,\n    ) -> BackendResult {\n        search_product(query, left, right, config)\n    }\n\n    fn analyze_binary_reversed_nfa(\n        &self,\n        query: Query,\n        left: &Nfa,\n        right: &Nfa,\n        config: &Config,\n    ) -> Option<BackendResult> {\n        Some(search_product_reversed(query, left, right, config))\n    }\n\n    fn reversed_witness_order(&self) -> &'static str {\n        self.witness_order()\n    }\n\n    fn analyze_empty(&self, nfa: &Nfa, config: &Config) -> BackendResult {\n        search_single(nfa, config)\n    }\n}\n"

def identityText := printCode identityGrammar (true)

def routeGrammar : Codec (Bool × Bool × Bool) :=
  pair (frame "pub fn analyze_match(pattern: &str, input: &str, config: &Config) -> Result<Report, AnalyzeError> {\n    analyze_match_with_backend(pattern, input, config, &AutomataBackend)\n}\n\npub fn analyze_match_with_backend(\n    pattern: &str,\n    input: &str,\n    config: &Config,\n    backend: &dyn RelationBackend,\n) -> Result<Report, AnalyzeError> {\n    let parse_started = Instant::now();\n    let expr = match parse(pattern, config) {\n        Ok(expr) => expr,\n        Err(error) if error.kind "
    (branch '=' '!' "= FrontendErrorKind::Unsupported" "= FrontendErrorKind::Unsupported") "")
  (pair (frame " => {\n            return Ok(unsupported_report(\n                Query::Match,\n                \""
    (branch 'r' 'p' "egex\"," "attern\",") "")
  (frame "\n                error,\n                config,\n                parse_started.elapsed(),\n                backend,\n            ));\n        }\n        Err(error) => return Err(error.into()),\n    };\n    let parse_elapsed = parse_started.elapsed();\n\n    let build_started = Instant::now();\n    let nfa = Nfa::from_expr(&expr);\n    let build_elapsed = build_started.elapsed();\n\n    let outcome = backend.match_input(&expr, &nfa, input, config);\n    let mut report = report_from_match_outcome(\n        &nfa,\n        input,\n        outcome,\n        config,\n        parse_elapsed,\n        build_elapsed,\n        backend,\n    );\n    validate_match_witness(&mut report, &nfa, "
    (branch 'i' 'p' "nput)" "attern)") "?;\n    Ok(report)\n}\n"))

def routeText := printCode routeGrammar (true,true,true)


structure Program where
  poll : AnalysisPoll.Controls
  validator : AnalysisValidate.Program
  fields : AnalysisReport.Program
  report : AnalysisDispatch.Program
  route : Bool × Bool × Bool
  adapter : Bool
  identity : Bool
  deriving DecidableEq

def original : Program :=
  ⟨AnalysisPoll.original,AnalysisValidate.original,AnalysisReport.original,
    AnalysisDispatch.original,(true,true,true),true,true⟩

def name (p : Program) : String := if p.identity then "in_process_automata" else "other"
def subject (s : String) : List Scalar := s.toList.map RustDebugChar.ofChar

def verify (p : Program) (o : Output) (replay : Unit → Option (Bool × Nat)) : Option Output := do
  let result ← AnalysisValidate.check p.validator AnalysisReport.rename
    (AnalysisReport.tag p.fields) (AnalysisDispatch.claim o.verdict) o.witness replay
  match result with
  | .error _ => none
  | .ok witness => some {o with witness}

def project (left cap d : Nat) (s : String) (r : Report) :=
  render original.report original.fields left cap d s r

theorem validated (left cap d : Nat) (s : String) (r : Report)
    (replay : Unit → Option (Bool × Nat))
    (agrees : ∀ b, r.stop = .decided b → ∃ k, replay () = some (b,k)) :
    verify original (project left cap d s r) replay = some (project left cap d s r) := by
  rcases r with ⟨stop,pos,polls,gen⟩
  cases stop with
  | timeout | stateLimit => rfl
  | decided b =>
    obtain ⟨k,h⟩ := agrees b rfl
    cases b <;> simp only [verify, project, original, render, AnalysisDispatch.fields,
      AnalysisDispatch.original, AnalysisDispatch.claim, AnalysisValidate.check,
      AnalysisValidate.original, h, Option.bind_eq_bind, Option.bind_some] <;> rfl

inductive Result where
  | syntaxError (error : Failure)
  | unsupported (error : Failure) (backend : String) (report : Output)
  | returned (backend : String) (report : Output)

def reject (p : Program) (err : Failure) (cap d : Nat) : Result :=
  let isUnsupported := match err.reason.category with
    | .unsupported => true
    | .syntax => false
  if isUnsupported == p.route.1 then
    let o := AnalysisDispatch.unsupported p.report cap d
    .unsupported err (name p) {o with input := o.input.map fun _ =>
      if p.route.2.1 then "regex" else "pattern"}
  else .syntaxError err

abbrev Replay := Nfa → String → Option (Bool × Nat)

def entry (p : Program) (replay : Replay) (policy : Policy) (resources : Resources)
    (pattern s : String) (cap d : Nat) (clock : ObservationSupply) : Option Result :=
  match checkedWhole policy pattern with
  | .error err => some (reject p err cap d)
  | .ok out => do
    let g ← RustNfaCompile.fromExpr resources out.expr
    let r ← AnalysisExecute.backend p.poll g resources.stateSlots cap d clock
      (subject (if p.adapter then s else ""))
    let o := render p.report p.fields g.states.length cap d s r
    let accepted ← verify p o (fun _ => replay g (if p.route.2.2 then s else pattern))
    return .returned (name p) accepted

theorem rejection {policy pattern err} (failed : checkedWhole policy pattern = .error err)
    (replay : Replay) (resources : Resources) (s : String) (cap d : Nat) (clock : ObservationSupply) :
    entry original replay policy resources pattern s cap d clock =
      some (match err.reason.category with
        | .unsupported => Result.unsupported err "in_process_automata"
            ⟨.unsupported,none,"RR_UNSUPPORTED",some "regex",0,0,0,cap,d⟩
        | .syntax => Result.syntaxError err) := by
  rw [entry, failed]
  simp only [reject]
  cases err.reason.category <;> rfl

theorem success {policy pattern out g s cap d clock r} {resources : Resources} {replay : Replay}
    (parsed : checkedWhole policy pattern = .ok out)
    (built : RustNfaCompile.fromExpr resources out.expr = some g)
    (ran : AnalysisExecute.backend AnalysisPoll.original g resources.stateSlots cap d clock
        (subject s) = some r)
    (agrees : ∀ b, r.stop = .decided b → ∃ k, replay g s = some (b,k)) :
    entry original replay policy resources pattern s cap d clock =
      some (.returned "in_process_automata" (project g.states.length cap d s r)) := by
  have ok := validated g.states.length cap d s r (fun _ => replay g s) agrees
  simp only [entry, parsed, built, Option.bind_eq_bind, Option.bind_some]
  change (AnalysisExecute.backend AnalysisPoll.original g resources.stateSlots cap d clock
    (subject s) >>= fun res => verify original (project g.states.length cap d s res)
      (fun _ => replay g s) >>= fun o => some (Result.returned "in_process_automata" o)) = _
  simp only [ran, Option.bind_eq_bind, Option.bind_some, ok]

theorem decoded :
    decode routeGrammar routeText = some original.route ∧
    decode adapterGrammar adapterText = some original.adapter ∧
    decode identityGrammar identityText = some original.identity :=
  ⟨roundtrip _ _,roundtrip _ _,roundtrip _ _⟩

end RegexRel.AnalysisGateway
