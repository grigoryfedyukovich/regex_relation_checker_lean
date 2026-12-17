module

public import RegexRel.RustPublicResidualOrientation
public import RegexRel.RustPortfolioHkc

@[expose] public section

namespace RegexRel.RustPublicPortfolioOrientation

open RustNfaArena (Nfa)
open RustSearchMachine (ProductQuery Side eNfa)
open RustPublicAutomata (Sides language)
open RustMinimizedBackend (OriginalTarget)
open RustOrientation (Attempt Budget Direction Engine Orientation Sound)
open RustPortfolioHkc (productAutomata productSecondary)
open RustPortfolioSchedule (Report Clocks Work)
open RustSearchFound (witnessLanguage)

inductive Backend where
  | hkc
  | generalPortfolio

structure Observations where
  prior : Work
  schedule : Clocks
  automataClock : Budget → RustSearchExpand.ObservationSupply
  hkcClock : Budget → Nat → Nat
  automataElapsed : Budget → Nat
  extraction : Budget → Nat
  hkcFuel : Budget → Nat
  hkcElapsed : Budget → Nat
  elapsed : Nat

def report (backend : Backend) (kind : ProductQuery) (left right : Nfa)
    (a : Side left) (b : Side right) (budget : Budget) (observed : Observations) : Report :=
  let automata := productAutomata kind left right a b observed.automataClock observed.automataElapsed observed.extraction
  let secondary := productSecondary kind left right automata observed.hkcClock observed.hkcFuel observed.hkcElapsed
  match backend with
  | .hkc => secondary budget
  | .generalPortfolio => RustPortfolioSchedule.runGeneral kind budget observed.prior observed.schedule automata secondary

private theorem query_language (kind : ProductQuery) (left right : Nfa) (a : Side left) (b : Side right) :
    witnessLanguage (.product kind left right) (a,b) = OriginalTarget kind (eNfa left a).accepts (eNfa right b).accepts := by
  ext word
  cases kind <;> exact RustSearchFound.product_witness_language left right a b _ word

theorem report_sound (backend : Backend) (kind : ProductQuery) (left right : Nfa)
    (a : Side left) (b : Side right) (budget : Budget) (observed : Observations) :
    Sound (OriginalTarget kind (eNfa left a).accepts (eNfa right b).accepts) .originalShortlex
      (report backend kind left right a b budget observed).outcome := by
  rw [← query_language]
  cases backend with
  | generalPortfolio =>
    exact RustPortfolioHkc.actual_general_portfolio_contract kind left right a b budget observed.prior
      observed.schedule observed.automataClock observed.hkcClock observed.automataElapsed
      observed.extraction observed.hkcFuel observed.hkcElapsed
  | hkc =>
    cases kind with
    | overlap =>
      exact RustOrientationExhaustion.forwardAttemptFor_sound
        (query := .product .overlap left right) (a,b) budget (observed.automataClock budget)
        (observed.automataElapsed budget) (fun _ _ => 0)
    | inclusion =>
      exact RustPortfolioHkc.hkc_report_sound left right a b true budget
        (observed.hkcClock budget) (observed.hkcFuel budget) (observed.hkcElapsed budget)
    | equivalence =>
      exact RustPortfolioHkc.hkc_report_sound left right a b false budget
        (observed.hkcClock budget) (observed.hkcFuel budget) (observed.hkcElapsed budget)

def toAttempt (observed : Observations) (result : Report) : Attempt :=
  ⟨result.outcome,result.work.states,result.work.transitions,observed.elapsed,result.analysisMs⟩

def engine (backend : Backend) {left right : Nfa} (kind : ProductQuery) (a : Sides left) (b : Sides right)
    (observations : Direction → Budget → Observations) :
    Engine (.binary (OriginalTarget kind (language a) (language b))) .originalShortlex .orientationSpecific where
  forward budget :=
    let observed := observations .forward budget
    toAttempt observed (report backend kind left right a.forward b.forward budget observed)
  reversed budget :=
    let observed := observations .reversed budget
    let attempt := toAttempt observed (report backend kind _ _ a.reversed b.reversed budget observed)
    {attempt with outcome := RustOrientation.mapReversed attempt.outcome}
  forwardSound budget := report_sound backend kind left right a.forward b.forward budget _
  reversedSound budget := by
    have valid := report_sound backend kind _ _ a.reversed b.reversed budget (observations .reversed budget)
    rw [RustPublicMinimizedOrientation.reversed_side_language a,
      RustPublicMinimizedOrientation.reversed_side_language b,
      RustPublicMinimizedOrientation.original_target_reverse] at valid
    exact RustOrientation.reverse_preserves_shortest _ _
      (RustOrientation.weaken_order valid (by intro impossible; cases impossible))

theorem dispatch_contract (backend : Backend) {left right : Nfa} (kind : ProductQuery)
    (a : Sides left) (b : Sides right) (observations : Direction → Budget → Observations)
    (orientation : Orientation) (budget : Budget) (elapsed : Nat) :
    Sound (OriginalTarget kind (language a) (language b))
      (RustOrientation.claimFor .binary orientation .originalShortlex .orientationSpecific)
      (RustOrientation.dispatch (engine backend kind a b observations) orientation budget elapsed).1.outcome :=
  RustOrientation.dispatch_and_metadata_contract _ _ _ _

end RegexRel.RustPublicPortfolioOrientation
