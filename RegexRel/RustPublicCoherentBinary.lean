module

public import RegexRel.RustPublicPortfolioOrientation

@[expose] public section

namespace RegexRel.RustPublicCoherentBinary

open RustAstAdapter (Expr)
open RustNfaArena (Nfa)
open RustSearchMachine (ProductQuery)
open RustPublicAutomata (Sides language)
open RustMinimizedBackend (BackendLimits OriginalTarget)
open RustOrientation (Budget Direction Engine OrderClaim Orientation Outcome Request Sound)
open RustPublicRoutes (WitnessProperty witnessVerdict)

structure CoherentInput (expr : Expr) (nfa : Nfa) where
  sides : Sides nfa
  sameLanguage : language sides = expr.denote

inductive Backend where
  | automata
      (forwardClock : Budget → RustSearchExpand.ObservationSupply)
      (reverseClock : Budget → List RustReverseFifoDriver.Observation)
      (spent : Bool → Budget → Nat) (cost : Bool → Budget → Nat → Nat → Nat)
  | antichain
      (fuel : Direction → Budget → Nat)
      (clock : Direction → Budget → RustAntichainInclusion.LayerClock)
      (pairedClock : Direction → Budget → RustAntichainEquivalence.Clock)
      (observe : Direction → Budget → RustPublicBinaryOrientation.Observation)
  | minimized
      (limits : Direction → Budget → BackendLimits)
      (fuelLeft fuelRight searchFuel : Direction → Budget → Nat)
      (observe : Direction → Budget → RustPublicBinaryOrientation.Observation)
  | residual
      (backend : RustPublicResidualOrientation.Backend)
      (clock : Direction → Budget → Nat → Nat) (elapsed cost : Direction → Budget → Nat)
  | hkcOrGeneralPortfolio
      (backend : RustPublicPortfolioOrientation.Backend)
      (observations : Direction → Budget → RustPublicPortfolioOrientation.Observations)

structure Receipt (witnesses : Language Scalar) where
  outcome : Outcome
  order : OrderClaim
  verified : Sound witnesses order outcome

def materialize {language : Language Scalar} {request : Request} {forwardOrder reverseOrder}
    (engine : Engine request forwardOrder reverseOrder) (same : request.witnesses = language)
    (orientation : Orientation) (budget : Budget) (elapsed : Nat) : Receipt language where
  outcome := (RustOrientation.dispatch engine orientation budget elapsed).1.outcome
  order := RustOrientation.claimFor request.path orientation forwardOrder reverseOrder
  verified := same ▸ RustOrientation.dispatch_and_metadata_contract engine orientation budget elapsed

theorem targets_agree (kind : ProductQuery) (left right : Language Scalar) :
    RustNfaBackend.relationLanguage kind left right = OriginalTarget kind left right := by
  ext word
  cases kind with
  | overlap | inclusion => rfl
  | equivalence =>
    change (word ∈ left ∧ word ∉ right) ∨ (word ∈ right ∧ word ∉ left) ↔
      (word ∈ left ∧ word ∉ right) ∨ (word ∉ left ∧ word ∈ right)
    rw [and_comm (a := word ∈ right)]

def run (backend : Backend) (kind : ProductQuery) {left right : Expr} {leftNfa rightNfa : Nfa}
    (a : CoherentInput left leftNfa) (b : CoherentInput right rightNfa)
    (orientation : Orientation) (budget : Budget) (elapsed : Nat) :
    Receipt (OriginalTarget kind left.denote right.denote) :=
  let graphMeaning : OriginalTarget kind (language a.sides) (language b.sides) =
      OriginalTarget kind left.denote right.denote := by rw [a.sameLanguage,b.sameLanguage]
  match backend with
  | .automata forwardClock reverseClock spent cost =>
    materialize (RustOrientationExhaustion.binaryEngine kind leftNfa rightNfa a.sides.forward b.sides.forward
      a.sides.reversed b.sides.reversed forwardClock reverseClock spent cost)
      ((RustPublicAutomata.actual_binary_language kind leftNfa rightNfa a.sides b.sides).trans
        ((targets_agree kind _ _).trans graphMeaning)) orientation budget elapsed
  | .antichain fuel clock pairedClock observe =>
    materialize (RustPublicBinaryOrientation.antichainEngine kind a.sides b.sides fuel clock pairedClock observe)
      graphMeaning orientation budget elapsed
  | .minimized limits fuelLeft fuelRight searchFuel observe =>
    materialize (RustPublicBinaryOrientation.minimizedEngine kind a.sides b.sides limits fuelLeft fuelRight searchFuel observe)
      graphMeaning orientation budget elapsed
  | .residual backend clock spent cost =>
    materialize (RustPublicResidualOrientation.engine backend (.product kind) left right clock spent cost)
      (targets_agree kind _ _) orientation budget elapsed
  | .hkcOrGeneralPortfolio backend observations =>
    materialize (RustPublicPortfolioOrientation.engine backend kind a.sides b.sides observations)
      graphMeaning orientation budget elapsed

theorem receipt_verdict_sound {witnesses : Language Scalar} (receipt : Receipt witnesses) (positive : Bool) :
    Policies.Sound (WitnessProperty witnesses positive) (witnessVerdict positive receipt.outcome) := by
  have verified := receipt.verified
  cases outcome : receipt.outcome with
  | found word =>
    rw [outcome] at verified
    have member : word ∈ witnesses := verified.1.1
    cases positive
    · exact fun missing => missing word member
    · exact ⟨word,member⟩
  | exhausted =>
    rw [outcome] at verified
    cases positive
    · exact verified
    · exact fun ⟨word,member⟩ => verified word member
  | timeout | stateLimit | unsupported => trivial

theorem coherent_binary_backends_agree (leftBackend rightBackend : Backend) (kind : ProductQuery)
    {left right : Expr} {leftNfa rightNfa : Nfa} (a : CoherentInput left leftNfa) (b : CoherentInput right rightNfa)
    (orientation₁ orientation₂ : Orientation) (budget₁ budget₂ : Budget) (elapsed₁ elapsed₂ : Nat) :
    let positive := decide (kind = .overlap)
    let first := witnessVerdict positive (run leftBackend kind a b orientation₁ budget₁ elapsed₁).outcome
    let second := witnessVerdict positive (run rightBackend kind a b orientation₂ budget₂ elapsed₂).outcome
    first ≠ .unknown → second ≠ .unknown → first = second :=
  Policies.definitive_agreement
    (receipt_verdict_sound (run leftBackend kind a b orientation₁ budget₁ elapsed₁) _)
    (receipt_verdict_sound (run rightBackend kind a b orientation₂ budget₂ elapsed₂) _)

theorem shortlex_certified_witnesses_agree {witnesses : Language Scalar} (first second : Receipt witnesses)
    {u v : List Scalar} (foundU : first.outcome = .found u) (foundV : second.outcome = .found v)
    (orderU : first.order = .originalShortlex) (orderV : second.order = .originalShortlex) : u = v := by
  have validU := first.verified
  have validV := second.verified
  rw [foundU] at validU
  rw [foundV] at validV
  exact WordOrder.IsMinimum.unique (validU.2 orderU) (validV.2 orderV)

end RegexRel.RustPublicCoherentBinary
