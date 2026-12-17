module

public import RegexRel.RustPublicRawBinaryDispatch
public import RegexRel.RustPublicMembership

@[expose] public section

namespace RegexRel.RustPublicParsedMatch

open RustAstAdapter (Expr)
open RustNfaArena (Resources)
open RustOrientation (Budget Orientation Outcome Request)
open RustPublicCoherentBinary (Receipt)
open RustPublicMembership (Implementation implementation orientedResidualMatch oriented_residual_match_sound)
open RustDerivativeSearch (Limits)
open RustParserAnchors (checkedWhole checked_whole_contract eraseAnchors)
open RustParserRecursive (Parsed)

structure Config where
  resources : Resources
  backend : RustPublicRoutes.Backend
  orientation : Orientation
  limits : Limits
  budget : Budget
  clock : Bool → Budget → RustSearchExpand.ObservationSupply
  spent : Bool → Budget → Nat
  cost : Bool → Budget → Nat → Nat → Nat
  elapsed : Nat

def runAst (config : Config) (source : Expr) (word : List Scalar) :
    Option (Receipt (Request.membership source.denote word).witnesses) :=
  match implementation config.backend with
  | .nfa => do
    let ⟨nfa,admission⟩ ← RustPublicDirectAstDispatch.prepare config.resources source
    let sides := admission.sides
    let engine := RustOrientationExhaustion.matchEngine nfa sides.forward sides.reversed word
      config.clock config.spent config.cost
    let outcome := (RustOrientation.dispatch engine config.orientation config.budget config.elapsed).1.outcome
    have sound := (RustPublicAutomata.unary_public_contract nfa sides word
      config.clock config.spent config.cost config.orientation config.budget config.elapsed).2
    have meaning : (Request.membership (RustPublicAutomata.language sides) word).witnesses =
        (Request.membership source.denote word).witnesses := by rw [admission.sameLanguage]
    return ⟨outcome,.originalShortlex,meaning ▸ sound⟩
  | .derivative =>
    some ⟨orientedResidualMatch .derivative config.orientation config.limits source word,.originalShortlex,
      oriented_residual_match_sound .derivative config.orientation config.limits source word⟩
  | .antimirov =>
    some ⟨orientedResidualMatch .antimirov config.orientation config.limits source word,.originalShortlex,
      oriented_residual_match_sound .antimirov config.orientation config.limits source word⟩

theorem abstraction_runs_the_default_match_loop (config : Config) (inner : RustPublicRoutes.Engine)
    (source : Expr) (word : List Scalar) :
    runAst {config with backend := .abstraction inner} source word =
      runAst {config with backend := .native .automata} source word := rfl

def sourceWord (text : String) : List Scalar :=
  text.toList.map RustDebugChar.ofChar

structure Answer (policy : RegexSourceLanguage.Policy) (pattern subject : String) where
  parsed : Parsed
  checked : checkedWhole policy pattern = .ok parsed
  receipt : Receipt (Request.membership parsed.expr.denote (sourceWord subject)).witnesses

inductive Error where
  | parser (error : RustParserLeaves.Failure)
  | compilerAdmission

def run (config : Config) (policy : RegexSourceLanguage.Policy) (pattern subject : String) :
    Except Error (Answer policy pattern subject) :=
  match parsed : checkedWhole policy pattern with
  | .error error => .error (.parser error)
  | .ok result =>
    match runAst config (eraseAnchors result.expr) (sourceWord subject) with
    | none => .error .compilerAdmission
    | some receipt =>
      have meaning : (Request.membership (eraseAnchors result.expr).denote (sourceWord subject)).witnesses =
          (Request.membership result.expr.denote (sourceWord subject)).witnesses := by
        rw [(checked_whole_contract policy pattern result parsed).2.2]
      .ok ⟨result,parsed,meaning ▸ receipt⟩

theorem failed_match_parse_is_reported (config : Config) (policy : RegexSourceLanguage.Policy)
    (pattern subject : String) (failure : RustParserLeaves.Failure)
    (invalid : checkedWhole policy pattern = .error failure) :
    run config policy pattern subject = .error (.parser failure) := by
  unfold run
  split
  next error read =>
    have same := Except.error.inj (read.symm.trans invalid)
    subst error
    rfl
  next result read => cases read.symm.trans invalid

theorem found_match_returns_exact_subject {policy : RegexSourceLanguage.Policy} {pattern subject : String}
    (result : Answer policy pattern subject) (word : List Scalar) (found : result.receipt.outcome = .found word) :
    word = sourceWord subject ∧ word ∈ result.parsed.expr.denote := by
  have valid := result.receipt.verified
  rw [found] at valid
  have exactSubject : word = sourceWord subject ∧ sourceWord subject ∈ result.parsed.expr.denote := valid.1.1
  exact ⟨exactSubject.1,exactSubject.1.symm ▸ exactSubject.2⟩

theorem exhausted_match_rejects_exact_subject {policy : RegexSourceLanguage.Policy} {pattern subject : String}
    (result : Answer policy pattern subject) (exhausted : result.receipt.outcome = .exhausted) :
    sourceWord subject ∉ result.parsed.expr.denote := by
  have valid := result.receipt.verified
  rw [exhausted] at valid
  exact fun member => valid (sourceWord subject) ⟨rfl,member⟩

end RegexRel.RustPublicParsedMatch
