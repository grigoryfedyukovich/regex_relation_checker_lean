module

public import RegexRel.RustPortfolioSeparatorWork
public import RegexRel.RustPortfolioHkc

@[expose] public section

namespace RegexRel.RustPortfolioAdmission

open RustOrientation (Budget Outcome Sound forward_scalar_minimum)
open RustPortfolioSchedule (Work Report Clocks SeparatorAttempt)
open RustPortfolioSeparatorWork (Runner Observations shortestMember includeSegment runInclusion runEquivalence)
open RustPortfolioSegments (Segment)
open RustSearchMachine (ProductQuery Side eNfa)
open RustNfaArena (Nfa)
open RustSearchFound (witnessLanguage)
open RustAstAdapter (Expr)
open RustSeparatorPortfolio (difference commonUniqueSeparator)
open MinimumWord (ResultSpec)

def asOutcome : Option (List Scalar) → Outcome
  | some word => .found word
  | none => .exhausted

theorem result_spec_sound (language : Language Scalar) (result : Option (List Scalar))
    (verified : ResultSpec language result) : Sound language .originalShortlex (asOutcome result) := by
  cases result with
  | none =>
    intro word member
    have empty : language = 0 := verified
    rw [empty] at member
    exact Set.notMem_empty word member
  | some word =>
    exact ⟨⟨verified.1,fun other member => WordOrder.length_le (verified.2 other member)⟩,
      fun _ => verified⟩

def separatorReport (outcome : Option (List Scalar)) (work : Work) (elapsed : Nat) : Report :=
  ⟨asOutcome outcome,work,elapsed-work.extractionMs⟩

def runSeparator (kind : ProductQuery) (cap : Budget) (observation : Observations)
    (elapsed : Nat) (compile : ∀ parts, Option (Segment parts)) (left right : Expr) : SeparatorAttempt :=
  let initial : Runner := ⟨Work.zero,0⟩
  let member := shortestMember cap observation compile
  let checkInclusion := includeSegment cap observation compile
  let finish := fun output after => SeparatorAttempt.mk (output.map (fun word =>
    separatorReport word after.work elapsed)) after.work
  match kind with
  | .overlap => SeparatorAttempt.notApplicable
  | .inclusion =>
    match commonUniqueSeparator left right with
    | none => SeparatorAttempt.notApplicable
    | some split =>
      let (result,after) := runInclusion member checkInclusion split initial
      finish result after
  | .equivalence =>
    match commonUniqueSeparator left right with
    | none => SeparatorAttempt.notApplicable
    | some split =>
      let (result,after) := runEquivalence member checkInclusion split initial
      finish (result.map (Option.map Prod.fst)) after

theorem compiled_query_language (kind : ProductQuery) (left right : Nfa) (a : Side left) (b : Side right)
    (leftSource rightSource : Expr)
    (leftLinked : (eNfa left a).accepts = leftSource.denote)
    (rightLinked : (eNfa right b).accepts = rightSource.denote) :
    witnessLanguage (.product kind left right) (a,b) =
      match kind with
      | .overlap => leftSource.denote ∩ rightSource.denote
      | .inclusion => difference leftSource.denote rightSource.denote
      | .equivalence => difference leftSource.denote rightSource.denote +
          difference rightSource.denote leftSource.denote := by
  cases kind <;> ext word <;> rw [RustSearchFound.product_witness_language,leftLinked,rightLinked]
  · rfl
  · rfl
  · change (word ∈ leftSource.denote ∧ word ∉ rightSource.denote ∨
        word ∉ leftSource.denote ∧ word ∈ rightSource.denote) ↔
      word ∈ (difference leftSource.denote rightSource.denote + difference rightSource.denote leftSource.denote)
    rw [Language.mem_add]
    change (word ∈ leftSource.denote ∧ word ∉ rightSource.denote ∨
        word ∉ leftSource.denote ∧ word ∈ rightSource.denote) ↔
      (word ∈ leftSource.denote ∧ word ∉ rightSource.denote ∨
        word ∈ rightSource.denote ∧ word ∉ leftSource.denote)
    exact or_congr Iff.rfl and_comm

theorem source_separator_sound (kind : ProductQuery) (left right : Nfa) (a : Side left) (b : Side right)
    (leftSource rightSource : Expr)
    (leftLinked : (eNfa left a).accepts = leftSource.denote)
    (rightLinked : (eNfa right b).accepts = rightSource.denote)
    (cap : Budget) (observation : Observations) (elapsed : Nat)
    (compile : ∀ parts, Option (Segment parts)) (result : Report)
    (reported : (runSeparator kind cap observation elapsed compile leftSource rightSource).result = some result) :
    Sound (witnessLanguage (.product kind left right) (a,b)) .originalShortlex result.outcome := by
  rw [compiled_query_language kind left right a b leftSource rightSource leftLinked rightLinked]
  cases kind with
  | overlap => cases reported
  | inclusion =>
    cases selected : commonUniqueSeparator leftSource rightSource with
    | none => simp [runSeparator,selected,SeparatorAttempt.notApplicable] at reported
    | some split =>
      cases executed : runInclusion (shortestMember cap observation compile)
          (includeSegment cap observation compile) split ⟨Work.zero,0⟩ with
      | mk output after =>
        cases output with
        | none => simp [runSeparator,selected,executed] at reported
        | some word =>
          have verified := RustPortfolioSeparatorWork.inclusion_ledger_result_sound cap observation compile
            leftSource rightSource split selected ⟨Work.zero,0⟩ word (congrArg Prod.fst executed)
          have identical : separatorReport word after.work elapsed = result := by
            simpa [runSeparator,selected,executed] using reported
          subst result
          exact result_spec_sound _ word verified
  | equivalence =>
    cases selected : commonUniqueSeparator leftSource rightSource with
    | none => simp [runSeparator,selected,SeparatorAttempt.notApplicable] at reported
    | some split =>
      cases executed : runEquivalence (shortestMember cap observation compile)
          (includeSegment cap observation compile) split ⟨Work.zero,0⟩ with
      | mk output after =>
        cases output with
        | none => simp [runSeparator,selected,executed] at reported
        | some comb =>
          have verified := RustPortfolioSeparatorWork.equivalence_ledger_result_sound cap observation compile
            leftSource rightSource split selected ⟨Work.zero,0⟩ comb (congrArg Prod.fst executed)
          have identical : separatorReport (comb.map Prod.fst) after.work elapsed = result := by
            simpa [runSeparator,selected,executed] using reported
          subst result
          exact result_spec_sound _ _ verified.1

def runPortfolio (kind : ProductQuery) (left right : Nfa) (a : Side left) (b : Side right)
    (leftSource rightSource : Expr) (compile : ∀ parts, Option (Segment parts))
    (cap : Budget) (separation : Observations) (separatorElapsed : Nat) (clock : Clocks)
    (automata : Budget → RustSearchExpand.ObservationSupply)
    (hkc : Budget → Nat → Nat) (autoElapsed extraction fuel hkcElapsed : Budget → Nat) : Report :=
  let attempted := runSeparator kind cap separation separatorElapsed compile leftSource rightSource
  let primary := RustPortfolioHkc.productAutomata kind left right a b automata autoElapsed extraction
  let secondary := RustPortfolioHkc.productSecondary kind left right primary hkc fuel hkcElapsed
  RustPortfolioSchedule.schedule kind cap clock attempted primary secondary

theorem source_portfolio_contract (kind : ProductQuery) (left right : Nfa) (a : Side left) (b : Side right)
    (leftSource rightSource : Expr) (compile : ∀ parts, Option (Segment parts))
    (leftLinked : (eNfa left a).accepts = leftSource.denote)
    (rightLinked : (eNfa right b).accepts = rightSource.denote)
    (cap : Budget) (separation : Observations) (separatorElapsed : Nat) (clock : Clocks)
    (automata : Budget → RustSearchExpand.ObservationSupply)
    (hkc : Budget → Nat → Nat) (autoElapsed extraction fuel hkcElapsed : Budget → Nat) :
    Sound (witnessLanguage (.product kind left right) (a,b)) .originalShortlex
      (runPortfolio kind left right a b leftSource rightSource compile cap separation separatorElapsed clock
        automata hkc autoElapsed extraction fuel hkcElapsed).outcome := by
  unfold runPortfolio
  apply RustPortfolioSchedule.schedule_and_budget_contract
  · exact source_separator_sound kind left right a b leftSource rightSource leftLinked rightLinked
      cap separation separatorElapsed compile
  · intro budget
    exact RustOrientationExhaustion.forwardAttemptFor_sound (query := .product kind left right) (a,b)
      budget (automata budget) (autoElapsed budget) (fun _ _ => 0)
  · intro budget
    cases kind with
    | overlap =>
      exact RustOrientationExhaustion.forwardAttemptFor_sound (query := .product .overlap left right) (a,b)
        budget (automata budget) (autoElapsed budget) (fun _ _ => 0)
    | inclusion =>
      exact RustPortfolioHkc.hkc_report_sound left right a b true budget (hkc budget) (fuel budget) (hkcElapsed budget)
    | equivalence =>
      exact RustPortfolioHkc.hkc_report_sound left right a b false budget (hkc budget) (fuel budget) (hkcElapsed budget)

open HKCDiscoveryComplete (arenaBudget SourceLimits combined initialPair)
open RustAntichainInclusion (preparedMachine sourceLabels)

def sufficientHkcSlots (left right : Nfa) : Nat :=
  arenaBudget (Fin (left.states.length+right.states.length))
    (RustDerivativeSearch.symbolic (sourceLabels left ++ sourceLabels right)).length

theorem hkc_completes_with_actual_remaining_budget (left right : Nfa) (a : Side left) (b : Side right)
    (inclusion : Bool) (remaining : Budget) (clock : Nat → Nat) (fuel elapsed : Nat)
    (beforeDeadline : ∀ index, clock index < remaining.ms)
    (room : sufficientHkcSlots left right ≤ remaining.states)
    (enoughFuel : sufficientHkcSlots left right ≤ fuel) :
    (RustPortfolioHkc.hkcReport left right inclusion remaining clock fuel elapsed).outcome.definitive = true := by
  let A := preparedMachine left
  let B := preparedMachine right
  let N := combined A B
  let letters := RustDerivativeSearch.symbolic (sourceLabels left ++ sourceLabels right)
  let input := initialPair A B inclusion
  let limits : SourceLimits := {deadline := remaining.ms, sample := clock, cap := remaining.states}
  have complete := HKCDiscoveryComplete.prepared_source_budget_contract a.wellFormed b.wellFormed inclusion
    limits beforeDeadline fuel remaining.states enoughFuel room room
  change HKCDiscoveryComplete.ResultSpec N input remaining.states
    (HKCDiscoveryComplete.sourceRun N letters limits fuel 0 [input] []) at complete
  have traced := RustHkcSearch.erases_to_source N letters limits fuel (RustHkcSearch.initialState input)
  have actual : HKCDiscoveryComplete.ResultSpec N input remaining.states
      (RustHkcSearch.erase (RustHkcSearch.drive N letters limits fuel (RustHkcSearch.initialState input))) := by
    rw [traced]
    exact complete
  let report := RustHkcSearch.drive N letters limits fuel (RustHkcSearch.initialState input)
  change HKCDiscoveryComplete.ResultSpec N input remaining.states (RustHkcSearch.erase report) at actual
  change (RustPortfolioHkc.resultOutcome report.status).definitive = true
  cases status : report.status with
  | found _ _ | exhausted => rfl
  | timeout | stateLimit | fuelLimit =>
    simp [RustHkcSearch.erase,HKCDiscoveryComplete.ResultSpec,status] at actual

theorem fallback_completion_uses_debited_cap (kind : ProductQuery) (left right : Nfa)
    (a : Side left) (b : Side right)
    (cap : Budget) (clock : Clocks) (separator : SeparatorAttempt) (primary : Budget → Report)
    (hkcClock : Budget → Nat → Nat) (fuel elapsed : Budget → Nat)
    (first remaining : Budget)
    (eligible : kind ≠ .overlap) (openSeparator : separator.result = none)
    (firstAdmitted : RustPortfolioSchedule.remainingGlobal cap clock.firstGuard separator.work = some first)
    (primaryOpen : (primary (RustPortfolioSchedule.primaryBudget first)).outcome.definitive = false)
    (secondAdmitted : RustPortfolioSchedule.remainingGlobal cap clock.secondGuard
      (separator.work.add (primary (RustPortfolioSchedule.primaryBudget first)).work) = some remaining)
    (clockFits : ∀ index, hkcClock remaining index < remaining.ms)
    (fits : sufficientHkcSlots left right ≤ remaining.states)
    (enoughFuel : sufficientHkcSlots left right ≤ fuel remaining) :
    let secondary := RustPortfolioHkc.productSecondary kind left right primary hkcClock fuel elapsed
    (RustPortfolioSchedule.schedule kind cap clock separator primary secondary).outcome.definitive = true := by
  intro secondary
  have used := (RustPortfolioSchedule.separator_fallback_charges_all_work kind cap clock separator
    primary secondary eligible openSeparator first remaining firstAdmitted primaryOpen secondAdmitted).1
  rw [used]
  cases kind with
  | overlap => exact (eligible rfl).elim
  | inclusion =>
    exact hkc_completes_with_actual_remaining_budget left right a b true remaining (hkcClock remaining)
      (fuel remaining) (elapsed remaining) clockFits fits enoughFuel
  | equivalence =>
    exact hkc_completes_with_actual_remaining_budget left right a b false remaining (hkcClock remaining)
      (fuel remaining) (elapsed remaining) clockFits fits enoughFuel

end RegexRel.RustPortfolioAdmission
