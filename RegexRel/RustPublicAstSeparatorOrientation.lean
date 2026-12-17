module

public import RegexRel.RustPublicCoherentBinary
public import RegexRel.RustPortfolioAdmission

@[expose] public section

namespace RegexRel.RustPublicAstSeparatorOrientation

open RustAstAdapter (Expr)
open RustNfaArena (Nfa)
open RustSearchMachine (ProductQuery Side eNfa)
open RustPublicAutomata (language)
open RustMinimizedBackend (OriginalTarget)
open RustOrientation (Attempt Budget Direction Engine Orientation Sound)
open RustOrientation.SourceReversal (reverseExpr denotes_reverse)
open RustPublicCoherentBinary (CoherentInput Receipt materialize)
open RustPortfolioSegments (Segment)
open RustPortfolioSchedule (Report)
open RustSearchFound (witnessLanguage)

structure Observations where
  base : RustPublicPortfolioOrientation.Observations
  separator : RustPortfolioSeparatorWork.Observations
  separatorElapsed : Nat

def report (kind : ProductQuery) (left right : Nfa) (a : Side left) (b : Side right)
    (leftExpr rightExpr : Expr) (compile : ∀ parts, Option (Segment parts))
    (budget : Budget) (observed : Observations) : Report :=
  RustPortfolioAdmission.runPortfolio kind left right a b leftExpr rightExpr compile budget observed.separator
    observed.separatorElapsed observed.base.schedule observed.base.automataClock observed.base.hkcClock
    observed.base.automataElapsed observed.base.extraction observed.base.hkcFuel observed.base.hkcElapsed

theorem report_sound (kind : ProductQuery) (left right : Nfa) (a : Side left) (b : Side right)
    (leftExpr rightExpr : Expr) (compile : ∀ parts, Option (Segment parts))
    (leftLinked : (eNfa left a).accepts = leftExpr.denote) (rightLinked : (eNfa right b).accepts = rightExpr.denote)
    (budget : Budget) (observed : Observations) :
    Sound (OriginalTarget kind leftExpr.denote rightExpr.denote) .originalShortlex
      (report kind left right a b leftExpr rightExpr compile budget observed).outcome := by
  have languageExact :
      witnessLanguage (.product kind left right) (a,b) = OriginalTarget kind leftExpr.denote rightExpr.denote := by
    ext word
    rw [RustSearchFound.product_witness_language,leftLinked,rightLinked]
    cases kind <;> rfl
  rw [← languageExact]
  exact RustPortfolioAdmission.source_portfolio_contract kind left right a b leftExpr rightExpr compile leftLinked rightLinked
    budget observed.separator observed.separatorElapsed observed.base.schedule observed.base.automataClock
    observed.base.hkcClock observed.base.automataElapsed observed.base.extraction observed.base.hkcFuel observed.base.hkcElapsed

theorem reversed_coherence {expr : Expr} {nfa : Nfa} (input : CoherentInput expr nfa) :
    (eNfa (RustReverseSearch.reversedNfa nfa) input.sides.reversed).accepts = (reverseExpr expr).denote := by
  rw [RustPublicMinimizedOrientation.reversed_side_language, input.sameLanguage, denotes_reverse]

def engine (kind : ProductQuery) {left right : Expr} {leftNfa rightNfa : Nfa}
    (a : CoherentInput left leftNfa) (b : CoherentInput right rightNfa)
    (compile : ∀ parts, Option (Segment parts)) (observations : Direction → Budget → Observations) :
    Engine (.binary (OriginalTarget kind left.denote right.denote)) .originalShortlex .orientationSpecific where
  forward budget :=
    let observed := observations .forward budget
    RustPublicPortfolioOrientation.toAttempt observed.base
      (report kind leftNfa rightNfa a.sides.forward b.sides.forward left right compile budget observed)
  reversed budget :=
    let observed := observations .reversed budget
    let attempt := RustPublicPortfolioOrientation.toAttempt observed.base
      (report kind _ _ a.sides.reversed b.sides.reversed (reverseExpr left) (reverseExpr right) compile budget observed)
    {attempt with outcome := RustOrientation.mapReversed attempt.outcome}
  forwardSound budget :=
    report_sound kind leftNfa rightNfa a.sides.forward b.sides.forward left right compile
      a.sameLanguage b.sameLanguage budget (observations .forward budget)
  reversedSound budget := by
    have verified := report_sound kind _ _ a.sides.reversed b.sides.reversed (reverseExpr left) (reverseExpr right)
      compile (reversed_coherence a) (reversed_coherence b) budget (observations .reversed budget)
    rw [denotes_reverse,denotes_reverse,RustPublicMinimizedOrientation.original_target_reverse] at verified
    exact RustOrientation.reverse_preserves_shortest _ _
      (RustOrientation.weaken_order verified (by intro impossible; cases impossible))

def run (kind : ProductQuery) {left right : Expr} {leftNfa rightNfa : Nfa}
    (a : CoherentInput left leftNfa) (b : CoherentInput right rightNfa)
    (compile : ∀ parts, Option (Segment parts)) (observations : Direction → Budget → Observations)
    (orientation : Orientation) (budget : Budget) (elapsed : Nat) :
    Receipt (OriginalTarget kind left.denote right.denote) :=
  materialize (engine kind a b compile observations) rfl orientation budget elapsed

theorem definitive_ast_portfolio_agrees (kind : ProductQuery) (other : RustPublicCoherentBinary.Backend)
    {left right : Expr} {leftNfa rightNfa : Nfa} (a : CoherentInput left leftNfa) (b : CoherentInput right rightNfa)
    (compile : ∀ parts, Option (Segment parts)) (observations : Direction → Budget → Observations)
    (first second : Orientation) (firstBudget secondBudget : Budget) (firstElapsed secondElapsed : Nat) :
    let positive := decide (kind = .overlap)
    let result := run kind a b compile observations first firstBudget firstElapsed
    let fallback := RustPublicCoherentBinary.run other kind a b second secondBudget secondElapsed
    let leftVerdict := RustPublicRoutes.witnessVerdict positive result.outcome
    let rightVerdict := RustPublicRoutes.witnessVerdict positive fallback.outcome
    leftVerdict ≠ .unknown → rightVerdict ≠ .unknown → leftVerdict = rightVerdict :=
  Policies.definitive_agreement
    (RustPublicCoherentBinary.receipt_verdict_sound (run kind a b compile observations first firstBudget firstElapsed) _)
    (RustPublicCoherentBinary.receipt_verdict_sound
      (RustPublicCoherentBinary.run other kind a b second secondBudget secondElapsed) _)

end RegexRel.RustPublicAstSeparatorOrientation
