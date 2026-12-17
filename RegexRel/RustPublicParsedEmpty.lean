module

public import RegexRel.RustPublicRawEmptyDispatch

@[expose] public section

namespace RegexRel.RustPublicParsedEmpty

open RustAstAdapter (Expr)
open RustOrientation (Budget Direction Orientation)
open RustPublicRoutes (Backend Call chooseCall witnessVerdict)
open RustPublicCoherentBinary (Receipt materialize receipt_verdict_sound)
open RustParserAnchors (checkedWhole checked_whole_contract eraseAnchors)
open RustParserRecursive (Parsed)

structure Config where
  graph : RustPublicRawEmptyDispatch.Config
  residualClock : Direction → Budget → Nat → Nat
  residualElapsed : Direction → Budget → Nat
  residualCost : Direction → Budget → Nat

inductive Error where
  | parser (error : RustParserLeaves.Failure)
  | compilerAdmission
  | unmodeledRoute

def runGraph (config : Config) (engine : RustPublicRoutes.Engine) (source : Expr) :
    Except Error (Receipt source.denote) :=
  match RustPublicDirectAstDispatch.prepare config.graph.resources source with
  | none => .error .compilerAdmission
  | some ⟨_, admission⟩ =>
    match RustPublicRawEmptyDispatch.run config.graph (.native engine) admission.sides with
    | none => .error .unmodeledRoute
    | some receipt => .ok (admission.sameLanguage ▸ receipt)

def runResidual (config : Config) (backend : RustPublicResidualOrientation.Backend) (source : Expr) :
    Receipt source.denote :=
  materialize (RustPublicResidualOrientation.engine backend .single source source
    config.residualClock config.residualElapsed config.residualCost)
    rfl config.graph.orientation config.graph.budget config.graph.elapsed

def selected (backend : Backend) (orientation : Orientation) : Call :=
  chooseCall .forward ⟨.directEmptyExpr, .coherentAstNfa, .empty, backend, orientation⟩

def runAst (config : Config) (backend : Backend) (source : Expr) : Except Error (Receipt source.denote) :=
  match selected backend config.graph.orientation with
  | .native .automata => runGraph config .automata source
  | .native .minimized => runGraph config .minimized source
  | .native .derivative => .ok (runResidual config .derivative source)
  | .native .antimirov => .ok (runResidual config .antimirov source)
  | _ => .error .unmodeledRoute

structure Answer (policy : RegexSourceLanguage.Policy) (pattern : String) where
  parsed : Parsed
  checked : checkedWhole policy pattern = .ok parsed
  receipt : Receipt parsed.expr.denote

def run (config : Config) (backend : Backend) (policy : RegexSourceLanguage.Policy) (pattern : String) :
    Except Error (Answer policy pattern) :=
  match parsed : checkedWhole policy pattern with
  | .error error => .error (.parser error)
  | .ok result => do
    let receipt ← runAst config backend (eraseAnchors result.expr)
    let same := (checked_whole_contract policy pattern result parsed).2.2
    return ⟨result, parsed, same ▸ receipt⟩

theorem failed_empty_parse_is_reported (config : Config) (backend : Backend)
    (policy : RegexSourceLanguage.Policy) (pattern : String) (failure : RustParserLeaves.Failure)
    (invalid : checkedWhole policy pattern = .error failure) :
    run config backend policy pattern = .error (.parser failure) := by
  unfold run
  split
  next error read =>
    cases Except.error.inj (read.symm.trans invalid)
    rfl
  next result read => cases read.symm.trans invalid

theorem ast_residual_uses_exact_single_language (config : Config) (source : Expr) :
    runAst config (.native .derivative) source = .ok (runResidual config .derivative source) ∧
    runAst config (.abstraction .derivative) source = .ok (runResidual config .derivative source) ∧
    runAst config (.native .antimirov) source = .ok (runResidual config .antimirov source) ∧
    runAst config (.abstraction .antimirov) source = .ok (runResidual config .antimirov source) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem ast_portfolio_delegates_to_automata (config : Config) (source : Expr) :
    runAst config (.native .portfolio) source = runAst config (.native .automata) source ∧
    runAst config (.abstraction .portfolio) source = runAst config (.native .automata) source :=
  ⟨rfl, rfl⟩

theorem parsed_empty_receipt_verdict {policy : RegexSourceLanguage.Policy} {pattern : String}
    (answer : Answer policy pattern) :
    Policies.Sound (∀ word, word ∉ answer.parsed.expr.denote) (witnessVerdict false answer.receipt.outcome) :=
  receipt_verdict_sound answer.receipt false

theorem exhausted_empty_and_found_match_conflict {policy : RegexSourceLanguage.Policy} {pattern subject : String}
    (empty : Answer policy pattern) (member : RustPublicParsedMatch.Answer policy pattern subject)
    (exhausted : empty.receipt.outcome = .exhausted) {word : List Scalar}
    (found : member.receipt.outcome = .found word) : False := by
  have same := Except.ok.inj (empty.checked.symm.trans member.checked)
  have accepted := (RustPublicParsedMatch.found_match_returns_exact_subject member word found).2
  have rejected := empty.receipt.verified
  rw [exhausted] at rejected
  exact rejected word (same.symm ▸ accepted)

end RegexRel.RustPublicParsedEmpty
