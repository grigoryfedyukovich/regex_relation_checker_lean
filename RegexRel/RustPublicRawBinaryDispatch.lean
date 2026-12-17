module

public import RegexRel.RustPublicCertifiedDispatch

@[expose] public section

namespace RegexRel.RustPublicRawBinaryDispatch

open RustNfaArena (Nfa Resources NfaWF)
open RustReverseSearch (reversedNfa)
open RustPublicAutomata (Sides checkSides language)
open RustPublicCoherentBinary (Backend Receipt CoherentInput materialize targets_agree)
open RustMinimizedBackend (OriginalTarget)
open RustSearchMachine (ProductQuery)
open RustOrientation (Budget Orientation)

def run (backend : Backend) (kind : ProductQuery) {left right : Nfa}
    (a : Sides left) (b : Sides right) (orientation : Orientation) (budget : Budget) (elapsed : Nat) :
    Receipt (OriginalTarget kind (language a) (language b)) :=
  match backend with
  | .automata forwardClock reverseClock spent cost =>
    materialize (RustOrientationExhaustion.binaryEngine kind left right a.forward b.forward
      a.reversed b.reversed forwardClock reverseClock spent cost)
      ((RustPublicAutomata.actual_binary_language kind left right a b).trans (targets_agree kind _ _))
      orientation budget elapsed
  | .antichain fuel clock pairedClock observe =>
    materialize (RustPublicBinaryOrientation.antichainEngine kind a b fuel clock pairedClock observe)
      rfl orientation budget elapsed
  | .minimized limits fuelLeft fuelRight searchFuel observe =>
    materialize (RustPublicBinaryOrientation.minimizedEngine kind a b limits fuelLeft fuelRight searchFuel observe)
      rfl orientation budget elapsed
  | .hkcOrGeneralPortfolio backend observations =>
    materialize (RustPublicPortfolioOrientation.engine backend kind a b observations) rfl orientation budget elapsed
  | .residual _ _ _ _ => ⟨.unsupported,.orientationSpecific,trivial⟩

theorem ast_less_residual_is_unsupported (backend : RustPublicResidualOrientation.Backend)
    (clock : RustOrientation.Direction → Budget → Nat → Nat) (elapsed cost : RustOrientation.Direction → Budget → Nat)
    (kind : ProductQuery) {left right : Nfa} (a : Sides left) (b : Sides right)
    (orientation : Orientation) (budget : Budget) (total : Nat) :
    (run (.residual backend clock elapsed cost) kind a b orientation budget total).outcome = .unsupported := rfl

structure Accepted (kind : ProductQuery) (left right : Nfa) where
  leftSides : Sides left
  rightSides : Sides right
  receipt : Receipt (OriginalTarget kind (language leftSides) (language rightSides))

def checkAndRun (resources : Resources) (backend : Backend) (kind : ProductQuery) (left right : Nfa)
    (orientation : Orientation) (budget : Budget) (elapsed : Nat) : Option (Accepted kind left right) := do
  let a ← checkSides resources left
  let b ← checkSides resources right
  return ⟨a,b,run backend kind a b orientation budget elapsed⟩

theorem raw_input_admission_exact (resources : Resources) (backend : Backend) (kind : ProductQuery) (left right : Nfa)
    (orientation : Orientation) (budget : Budget) (elapsed : Nat) :
    (∃ accepted, checkAndRun resources backend kind left right orientation budget elapsed = some accepted) ↔
      (NfaWF resources left ∧ NfaWF resources (reversedNfa left)) ∧
      (NfaWF resources right ∧ NfaWF resources (reversedNfa right)) := by
  rw [← RustPublicAutomata.admission_exact resources left,← RustPublicAutomata.admission_exact resources right]
  cases a : checkSides resources left <;> cases b : checkSides resources right <;> simp [checkAndRun,a,b]

theorem raw_and_coherent_definitive_agree {leftExpr rightExpr : RustAstAdapter.Expr} {left right : Nfa}
    (a : CoherentInput leftExpr left) (b : CoherentInput rightExpr right) (kind : ProductQuery)
    (raw : Receipt (OriginalTarget kind (language a.sides) (language b.sides)))
    (coherent : Receipt (OriginalTarget kind leftExpr.denote rightExpr.denote)) :
    let positive := decide (kind = .overlap)
    let first := RustPublicRoutes.witnessVerdict positive raw.outcome
    let second := RustPublicRoutes.witnessVerdict positive coherent.outcome
    first ≠ .unknown → second ≠ .unknown → first = second := by
  let positive := decide (kind = .overlap)
  have exactLanguage : OriginalTarget kind (language a.sides) (language b.sides) =
      OriginalTarget kind leftExpr.denote rightExpr.denote :=
    congrArg₂ (OriginalTarget kind) a.sameLanguage b.sameLanguage
  have sound : Policies.Sound (RustPublicRoutes.WitnessProperty
      (OriginalTarget kind leftExpr.denote rightExpr.denote) positive)
      (RustPublicRoutes.witnessVerdict positive raw.outcome) :=
    (congrArg (fun witnesses => RustPublicRoutes.WitnessProperty witnesses positive) exactLanguage) ▸
      RustPublicCoherentBinary.receipt_verdict_sound raw _
  exact Policies.definitive_agreement sound (RustPublicCoherentBinary.receipt_verdict_sound coherent _)

end RegexRel.RustPublicRawBinaryDispatch
