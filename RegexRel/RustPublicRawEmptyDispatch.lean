module

public import RegexRel.RustPublicParsedMatch

@[expose] public section

namespace RegexRel.RustPublicRawEmptyDispatch

open RustNfaArena (Nfa Resources NfaWF)
open RustReverseSearch (reversedNfa)
open RustPublicAutomata (Sides checkSides language)
open RustPublicCoherentBinary (Receipt materialize receipt_verdict_sound)
open RustPublicBinaryOrientation (Observation)
open RustPublicMinimizedOrientation (explicitEmpty explicit_empty_sound)
open RustMinimizedBackend (BackendLimits)
open RustOrientation (Budget Direction Engine Orientation)
open RustPublicRoutes (Backend Call chooseCall witnessVerdict)

structure Config where
  resources : Resources
  orientation : Orientation
  budget : Budget
  elapsed : Nat
  clock : Bool → Budget → RustSearchExpand.ObservationSupply
  spent : Bool → Budget → Nat
  cost : Bool → Budget → Nat → Nat → Nat
  limits : Direction → Budget → BackendLimits
  detFuel : Direction → Budget → Nat
  searchFuel : Direction → Budget → Nat
  observe : Direction → Budget → Observation

def minimizedEngine {nfa : Nfa} (config : Config) (sides : Sides nfa) :
    Engine (.empty (language sides)) .originalShortlex .orientationSpecific where
  forward budget := (config.observe .forward budget).attempt
    (explicitEmpty sides false (config.limits .forward budget)
      (config.detFuel .forward budget) (config.searchFuel .forward budget))
  reversed budget := (config.observe .reversed budget).attempt
    (RustPublicMinimized.publicEmpty sides.reversed.wellFormed (config.limits .reversed budget)
      (config.detFuel .reversed budget) (config.searchFuel .reversed budget))
  forwardSound budget := explicit_empty_sound sides false (config.limits .forward budget)
    (config.detFuel .forward budget) (config.searchFuel .forward budget)
  reversedSound budget := by
    have sound := RustPublicMinimized.public_empty_sound sides.reversed.wellFormed (config.limits .reversed budget)
      (config.detFuel .reversed budget) (config.searchFuel .reversed budget)
    change RustOrientation.Sound (RustSearchMachine.eNfa (reversedNfa nfa) sides.reversed).accepts
      .originalShortlex _ at sound
    rw [RustPublicMinimizedOrientation.reversed_side_language sides] at sound
    exact RustOrientation.weaken_order sound (by intro impossible; cases impossible)

def selected (backend : Backend) (orientation : Orientation) : Call :=
  chooseCall .forward ⟨.nfaOnlyEmpty, .rawNfa, .empty, backend, orientation⟩

def run {nfa : Nfa} (config : Config) (backend : Backend) (sides : Sides nfa) :
    Option (Receipt (language sides)) :=
  match selected backend config.orientation with
  | .native .automata => some (materialize
      (RustOrientationExhaustion.emptyEngine nfa sides.forward sides.reversed config.clock config.spent config.cost)
      rfl config.orientation config.budget config.elapsed)
  | .native .minimized => some (materialize (minimizedEngine config sides)
      rfl config.orientation config.budget config.elapsed)
  | .unsupported => some ⟨.unsupported, .orientationSpecific, trivial⟩
  | _ => none

structure Answer (nfa : Nfa) where
  sides : Sides nfa
  receipt : Receipt (language sides)

inductive Error where
  | rejectedGraph
  | unmodeledRoute

def checkAndRun (config : Config) (backend : Backend) (nfa : Nfa) : Except Error (Answer nfa) :=
  match checkSides config.resources nfa with
  | none => .error .rejectedGraph
  | some sides =>
    match run config backend sides with
    | none => .error .unmodeledRoute
    | some receipt => .ok ⟨sides, receipt⟩

theorem rejected_graph_reports_failed_orientation (config : Config) (backend : Backend) (nfa : Nfa)
    (bad : ¬ (NfaWF config.resources nfa ∧ NfaWF config.resources (reversedNfa nfa))) :
    checkAndRun config backend nfa = .error .rejectedGraph := by
  cases admitted : checkSides config.resources nfa with
  | none => simp [checkAndRun, admitted]
  | some sides => exact False.elim (bad ((RustPublicAutomata.admission_exact _ _).mp ⟨sides, admitted⟩))

theorem portfolio_delegates_raw_empty {nfa : Nfa} (config : Config) (sides : Sides nfa) :
    run config (.native .portfolio) sides = run config (.native .automata) sides ∧
    run config (.abstraction .portfolio) sides = run config (.native .automata) sides :=
  ⟨rfl, rfl⟩

theorem minimized_abstraction_delegates_raw_empty {nfa : Nfa} (config : Config) (sides : Sides nfa) :
    run config (.abstraction .minimized) sides = run config (.native .minimized) sides := rfl

theorem astless_residual_reports_unsupported {nfa : Nfa} (config : Config) (sides : Sides nfa)
    (engine : RustPublicRoutes.Engine) (residual : engine = .derivative ∨ engine = .antimirov) :
    (run config (.native engine) sides).map (fun receipt => receipt.outcome) = some .unsupported ∧
    (run config (.abstraction engine) sides).map (fun receipt => receipt.outcome) = some .unsupported := by
  rcases residual with rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem empty_answer_verdict {nfa : Nfa} (answer : Answer nfa) :
    Policies.Sound (∀ word, word ∉ language answer.sides) (witnessVerdict false answer.receipt.outcome) :=
  receipt_verdict_sound answer.receipt false

theorem raw_and_ast_empty_definitive_agree {nfa : Nfa} {expr : RustAstAdapter.Expr}
    (input : RustPublicCoherentBinary.CoherentInput expr nfa)
    (raw : Receipt (language input.sides)) (ast : Receipt expr.denote) :
    let lhs := witnessVerdict false raw.outcome
    let rhs := witnessVerdict false ast.outcome
    lhs ≠ .unknown → rhs ≠ .unknown → lhs = rhs := by
  have transport : (∀ word, word ∉ language input.sides) = (∀ word, word ∉ expr.denote) := by
    rw [input.sameLanguage]
  have sound : Policies.Sound (∀ word, word ∉ expr.denote) (witnessVerdict false raw.outcome) :=
    transport ▸ receipt_verdict_sound raw false
  exact Policies.definitive_agreement sound (receipt_verdict_sound ast false)

end RegexRel.RustPublicRawEmptyDispatch
