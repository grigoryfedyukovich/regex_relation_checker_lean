module

public import RegexRel.RustPortfolioSchedule
public import RegexRel.RustHkcSearch

@[expose] public section

namespace RegexRel.RustPortfolioHkc

open RustOrientation (Budget Outcome Sound forward_scalar_minimum)
open RustPortfolioSchedule (Report Work)
open RustSearchMachine (Side ProductQuery)
open RustNfaArena (Nfa)
open RustSearchFound (witnessLanguage)
open RustAntichainInclusion (preparedMachine sourceLabels)
open HKCDiscoveryComplete (Agree combined initialPair combined_left_accepts combined_right_accepts)

def queryKind (inclusion : Bool) : ProductQuery :=
  if inclusion then .inclusion else .equivalence

theorem hkc_witness_language (left right : Nfa) (a : Side left) (b : Side right)
    (inclusion : Bool) (word : List Scalar) :
    RustHkcSearch.Diff (combined (preparedMachine left) (preparedMachine right))
      (initialPair (preparedMachine left) (preparedMachine right) inclusion) word ↔
        word ∈ witnessLanguage (.product (queryKind inclusion) left right) (a,b) := by
  have acceptsLeft := RustMinimizedBackend.prepared_nfa_language a.wellFormed word
  have acceptsRight := RustMinimizedBackend.prepared_nfa_language b.wellFormed word
  cases inclusion with
  | false =>
    rw [RustSearchFound.product_witness_language]
    simp only [RustHkcSearch.Diff,initialPair,Bool.false_eq_true,ite_false,combined_left_accepts,
      combined_right_accepts,← FinNFA.subset_accepts_spec,acceptsLeft,acceptsRight,queryKind]
    tauto
  | true =>
    rw [RustSearchFound.product_witness_language]
    simp only [RustHkcSearch.Diff,initialPair,ite_true,FinNFA.acceptsSet_union,combined_left_accepts,
      combined_right_accepts,← FinNFA.subset_accepts_spec,acceptsLeft,acceptsRight,queryKind]
    tauto

def resultOutcome {σ : Type} : RustHkcSearch.Status σ → Outcome
  | .found _ node => .found node.word
  | .exhausted => .exhausted
  | .timeout => .timeout
  | .stateLimit => .stateLimit
  | .fuelLimit => .unsupported

def hkcReport (left right : Nfa) (inclusion : Bool) (budget : Budget)
    (clock : Nat → Nat) (fuel elapsed : Nat) : Report :=
  let A := preparedMachine left
  let B := preparedMachine right
  let letters := RustDerivativeSearch.symbolic (sourceLabels left ++ sourceLabels right)
  let report := RustHkcSearch.drive (combined A B) letters {cap := budget.states, deadline := budget.ms, sample := clock} fuel
    (RustHkcSearch.initialState (initialPair A B inclusion))
  ⟨resultOutcome report.status,⟨report.state.arena.length,report.state.generated,0⟩,elapsed⟩

theorem hkc_report_sound (left right : Nfa) (a : Side left) (b : Side right)
    (inclusion : Bool) (budget : Budget) (clock : Nat → Nat) (fuel elapsed : Nat) :
    Sound (witnessLanguage (.product (queryKind inclusion) left right) (a,b)) .originalShortlex
      (hkcReport left right inclusion budget clock fuel elapsed).outcome := by
  let A := preparedMachine left
  let B := preparedMachine right
  let N := combined A B
  let letters := RustDerivativeSearch.symbolic (sourceLabels left ++ sourceLabels right)
  let bounds : HKCDiscoveryComplete.SourceLimits := {cap := budget.states, deadline := budget.ms, sample := clock}
  let initial := initialPair A B inclusion
  let report := RustHkcSearch.drive N letters bounds fuel (RustHkcSearch.initialState initial)
  have verified : RustHkcSearch.StatusSpec N initial bounds report :=
    (RustHkcSearch.production_witness_and_resource_contract a.wellFormed b.wellFormed inclusion bounds fuel).1
  change Sound _ _ (resultOutcome report.status)
  cases outcome : report.status with
  | found id node =>
    obtain ⟨_,_,valid,least⟩ := by
      simpa only [RustHkcSearch.StatusSpec,outcome] using verified
    have member := (hkc_witness_language left right a b inclusion node.word).mp valid
    have ordered : ∀ other ∈ witnessLanguage (.product (queryKind inclusion) left right) (a,b),
        RustSearchOrder.Shortlex node.word other :=
      fun other witness => least other ((hkc_witness_language left right a b inclusion other).mpr witness)
    exact ⟨⟨member,fun other witness => RustSearchOrder.shortlex_length (ordered other witness)⟩,
      fun _ => forward_scalar_minimum member ordered⟩
  | exhausted =>
    have agrees : Agree N initial := by simpa only [RustHkcSearch.StatusSpec,outcome] using verified
    intro word witness
    exact (hkc_witness_language left right a b inclusion word).mpr witness (agrees word)
  | timeout | stateLimit | fuelLimit => trivial

open RustOrientationExhaustion (forwardAttemptFor forwardAttemptFor_sound)

def productAutomata (kind : ProductQuery) (left right : Nfa) (a : Side left) (b : Side right)
    (clock : Budget → RustSearchExpand.ObservationSupply) (elapsed extraction : Budget → Nat)
    (budget : Budget) : Report :=
  let attempt := forwardAttemptFor (query := .product kind left right) (a,b)
    budget (clock budget) (elapsed budget) (fun _ _ => 0)
  ⟨attempt.outcome,⟨attempt.states,attempt.transitions,extraction budget⟩,elapsed budget⟩

def productSecondary (kind : ProductQuery) (left right : Nfa)
    (automata : Budget → Report) (clock : Budget → Nat → Nat) (fuel elapsed : Budget → Nat)
    (budget : Budget) : Report :=
  match kind with
  | .overlap => automata budget
  | .inclusion => hkcReport left right true budget (clock budget) (fuel budget) (elapsed budget)
  | .equivalence => hkcReport left right false budget (clock budget) (fuel budget) (elapsed budget)

theorem actual_general_portfolio_contract (kind : ProductQuery) (left right : Nfa)
    (a : Side left) (b : Side right) (cap : Budget) (prior : Work) (clock : RustPortfolioSchedule.Clocks)
    (autoClock : Budget → RustSearchExpand.ObservationSupply)
    (hkcClock : Budget → Nat → Nat) (autoElapsed extraction hkcFuel hkcElapsed : Budget → Nat) :
    let automata := productAutomata kind left right a b autoClock autoElapsed extraction
    let secondary := productSecondary kind left right automata hkcClock hkcFuel hkcElapsed
    Sound (witnessLanguage (.product kind left right) (a,b)) .originalShortlex
      (RustPortfolioSchedule.runGeneral kind cap prior clock automata secondary).outcome := by
  dsimp only
  apply RustPortfolioSchedule.run_general_sound
  · intro budget
    exact forwardAttemptFor_sound (query := .product kind left right) (a,b) budget
      (autoClock budget) (autoElapsed budget) (fun _ _ => 0)
  · intro budget
    cases kind with
    | overlap =>
      exact forwardAttemptFor_sound (query := .product .overlap left right) (a,b) budget
        (autoClock budget) (autoElapsed budget) (fun _ _ => 0)
    | inclusion =>
      exact hkc_report_sound left right a b true budget (hkcClock budget) (hkcFuel budget) (hkcElapsed budget)
    | equivalence =>
      exact hkc_report_sound left right a b false budget (hkcClock budget) (hkcFuel budget) (hkcElapsed budget)

end RegexRel.RustPortfolioHkc
