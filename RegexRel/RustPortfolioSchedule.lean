module

public import RegexRel.RustOrientationExhaustion

@[expose] public section

namespace RegexRel.RustPortfolioSchedule

open RustOrientation (Budget Outcome Sound OrderClaim)
open RustSearchMachine (ProductQuery)

def usizeMax : Nat := 2^64 - 1
def u128Max : Nat := 2^128 - 1

structure Work where
  states : Nat
  transitions : Nat
  extractionMs : Nat
  deriving DecidableEq

def Work.zero : Work := ⟨0,0,0⟩

def Work.add (earlier later : Work) : Work :=
  ⟨min usizeMax (earlier.states + later.states),
   min usizeMax (earlier.transitions + later.transitions),
   min u128Max (earlier.extractionMs + later.extractionMs)⟩

theorem add_saturated_sum (limit first second : Nat) :
    min limit (min limit first + second) = min limit (first + second) := by omega

theorem Work.add_assoc (first second third : Work) :
    (first.add second).add third = first.add (second.add third) := by
  simp only [Work.add,add_saturated_sum]
  have right (limit a b c : Nat) :
      min limit (a + min limit (b+c)) = min limit (a+b+c) := by omega
  rw [right,right,right]

structure Report where
  outcome : Outcome
  work : Work
  analysisMs : Nat

def mergeWork (prior : Work) (elapsed : Nat) (attempt : Report) : Report :=
  let work := prior.add attempt.work
  ⟨attempt.outcome, work, elapsed - work.extractionMs⟩

def remainingGlobal (cap : Budget) (elapsed : Nat) (spent : Work) : Option Budget :=
  if elapsed < cap.ms ∧ spent.states < cap.states then
    some ⟨cap.states - spent.states,max 1 (min usizeMax (cap.ms - elapsed))⟩
  else none

theorem remaining_exact (cap : Budget) (boundedMs : cap.ms ≤ usizeMax) (elapsed : Nat)
    (spent : Work) (budget : Budget) :
    remainingGlobal cap elapsed spent = some budget ↔
      spent.states < cap.states ∧ elapsed < cap.ms ∧
      budget.states + spent.states = cap.states ∧ budget.ms + elapsed = cap.ms := by
  by_cases openBudget : elapsed < cap.ms ∧ spent.states < cap.states
  · have lower : 1 ≤ cap.ms - elapsed := by omega
    have upper : cap.ms - elapsed ≤ usizeMax := by omega
    have reduced : remainingGlobal cap elapsed spent =
        some ⟨cap.states - spent.states,cap.ms - elapsed⟩ := by
      simp [remainingGlobal,openBudget,min_eq_right upper,max_eq_right lower]
    rw [reduced]
    constructor
    · intro same
      have eq := Option.some.inj same
      have states := congrArg Budget.states eq
      have ms := congrArg Budget.ms eq
      exact ⟨openBudget.2,openBudget.1,by simp at states; omega,by simp at ms; omega⟩
    · rintro ⟨_,_,states,ms⟩
      have remainingStates : cap.states - spent.states = budget.states := by omega
      have remainingMs : cap.ms - elapsed = budget.ms := by omega
      cases budget
      simp only [Option.some.injEq, Budget.mk.injEq]
      exact ⟨remainingStates,remainingMs⟩
  · constructor
    · simp [remainingGlobal,openBudget]
    · rintro ⟨states,time,_,_⟩
      exact (openBudget ⟨time,states⟩).elim

def twoThirds (value : Nat) : Nat := max 1 ((min usizeMax (2 * value) + 2) / 3)

def primaryBudget (remaining : Budget) : Budget :=
  ⟨twoThirds remaining.states,twoThirds remaining.ms⟩

theorem twoThirds_positive_bounded (value : Nat) (positive : 0 < value) :
    0 < twoThirds value ∧ twoThirds value ≤ value := by
  unfold twoThirds
  have clipped : min usizeMax (2*value) ≤ 2*value := Nat.min_le_right _ _
  omega

theorem primary_budget_positive_bounded (remaining : Budget)
    (states : 0 < remaining.states) (ms : 0 < remaining.ms) :
    0 < (primaryBudget remaining).states ∧ (primaryBudget remaining).states ≤ remaining.states ∧
      0 < (primaryBudget remaining).ms ∧ (primaryBudget remaining).ms ≤ remaining.ms :=
  ⟨(twoThirds_positive_bounded _ states).1,(twoThirds_positive_bounded _ states).2,
    (twoThirds_positive_bounded _ ms).1,(twoThirds_positive_bounded _ ms).2⟩

def budgetExhausted (cap : Budget) (prior : Work) (observed elapsed : Nat) : Report :=
  ⟨if cap.ms ≤ observed then .timeout else .stateLimit,prior,elapsed-prior.extractionMs⟩

structure Clocks where
  firstGuard : Nat
  firstStop : Nat
  firstReport : Nat
  primaryReturned : Nat
  secondGuard : Nat
  secondStop : Nat
  secondReport : Nat
  finalReturned : Nat

/-- Each time sample is independent. The Rust dispatcher can reach its
deadline between the failed state-budget guard and its stop report. -/
def runGeneral (kind : ProductQuery) (cap : Budget) (prior : Work) (clock : Clocks)
    (automata hkc : Budget → Report) : Report :=
  match remainingGlobal cap clock.firstGuard prior with
  | none => budgetExhausted cap prior clock.firstStop clock.firstReport
  | some remaining =>
    match kind with
    | .overlap => mergeWork prior clock.finalReturned (automata remaining)
    | .inclusion | .equivalence =>
      let primary := automata (primaryBudget remaining)
      if primary.outcome.definitive then mergeWork prior clock.primaryReturned primary
      else
        let used := prior.add primary.work
        match remainingGlobal cap clock.secondGuard used with
        | none => budgetExhausted cap used clock.secondStop clock.secondReport
        | some limit => mergeWork used clock.finalReturned (hkc limit)

structure SeparatorAttempt where
  result : Option Report
  work : Work

def SeparatorAttempt.notApplicable : SeparatorAttempt := ⟨none,Work.zero⟩

def schedule (kind : ProductQuery) (cap : Budget) (clock : Clocks) (separator : SeparatorAttempt)
    (automata hkc : Budget → Report) : Report :=
  let first := if kind = .overlap then SeparatorAttempt.notApplicable else separator
  match first.result with
  | some result => result
  | none => runGeneral kind cap first.work clock automata hkc

theorem exhausted_budget_is_nondefinitive (cap : Budget) (prior : Work) (observed elapsed : Nat) :
    (budgetExhausted cap prior observed elapsed).outcome.definitive = false := by
  unfold budgetExhausted
  split <;> rfl

theorem budgetExhausted_sound (language : Language Scalar) (claim : OrderClaim)
    (cap : Budget) (prior : Work) (observed elapsed : Nat) :
    Sound language claim (budgetExhausted cap prior observed elapsed).outcome := by
  unfold budgetExhausted
  split <;> trivial

theorem run_general_sound (language : Language Scalar) (claim : OrderClaim)
    (kind : ProductQuery) (cap : Budget) (prior : Work) (clock : Clocks)
    (automata hkc : Budget → Report)
    (primary : ∀ budget, Sound language claim (automata budget).outcome)
    (secondary : ∀ budget, Sound language claim (hkc budget).outcome) :
    Sound language claim (runGeneral kind cap prior clock automata hkc).outcome := by
  unfold runGeneral
  split
  · exact budgetExhausted_sound ..
  · rename_i remaining admitted
    cases kind with
    | overlap => exact primary remaining
    | inclusion | equivalence =>
      simp only
      split
      · exact primary (primaryBudget remaining)
      · split
        · exact budgetExhausted_sound ..
        · rename_i possible observed
          exact secondary possible

theorem schedule_and_budget_contract (language : Language Scalar) (claim : OrderClaim)
    (kind : ProductQuery) (cap : Budget) (clock : Clocks) (separator : SeparatorAttempt)
    (automata hkc : Budget → Report)
    (separatorSound : ∀ result, separator.result = some result → Sound language claim result.outcome)
    (primary : ∀ budget, Sound language claim (automata budget).outcome)
    (secondary : ∀ budget, Sound language claim (hkc budget).outcome) :
    Sound language claim (schedule kind cap clock separator automata hkc).outcome := by
  by_cases overlap : kind = .overlap
  · simp only [schedule,overlap,ite_true,SeparatorAttempt.notApplicable]
    exact run_general_sound language claim _ cap Work.zero clock automata hkc primary secondary
  · simp only [schedule,overlap,ite_false]
    cases result : separator.result with
    | none => exact run_general_sound language claim kind cap separator.work clock automata hkc primary secondary
    | some found => exact separatorSound found result

theorem separator_fallback_charges_all_work (kind : ProductQuery) (cap : Budget)
    (clock : Clocks) (separator : SeparatorAttempt) (automata hkc : Budget → Report)
    (eligible : kind ≠ .overlap) (undecided : separator.result = none)
    (first second : Budget)
    (initial : remainingGlobal cap clock.firstGuard separator.work = some first)
    (primaryOpen : (automata (primaryBudget first)).outcome.definitive = false)
    (next : remainingGlobal cap clock.secondGuard
      (separator.work.add (automata (primaryBudget first)).work) = some second) :
    let result := schedule kind cap clock separator automata hkc
    let charged := (separator.work.add (automata (primaryBudget first)).work).add (hkc second).work
    result.outcome = (hkc second).outcome ∧ result.work = charged ∧
      result.analysisMs = clock.finalReturned - charged.extractionMs := by
  cases kind with
  | overlap => exact (eligible rfl).elim
  | inclusion | equivalence => simp [schedule,undecided,runGeneral,initial,primaryOpen,next,mergeWork]

theorem primary_definitive_stops_before_hkc (kind : ProductQuery) (cap : Budget)
    (prior : Work) (clock : Clocks) (automata hkc : Budget → Report) (first : Budget)
    (eligible : kind ≠ .overlap) (initial : remainingGlobal cap clock.firstGuard prior = some first)
    (definitive : (automata (primaryBudget first)).outcome.definitive = true) :
    runGeneral kind cap prior clock automata hkc =
      mergeWork prior clock.primaryReturned (automata (primaryBudget first)) := by
  cases kind with
  | overlap => exact (eligible rfl).elim
  | inclusion | equivalence => simp [runGeneral,initial,definitive]

theorem overlap_uses_all_remaining_without_separator (cap : Budget) (clock : Clocks)
    (separator : SeparatorAttempt) (automata hkc : Budget → Report) (first : Budget)
    (initial : remainingGlobal cap clock.firstGuard Work.zero = some first) :
    schedule .overlap cap clock separator automata hkc =
      mergeWork Work.zero clock.finalReturned (automata first) := by
  simp [schedule,SeparatorAttempt.notApplicable,runGeneral,initial]

namespace Controls

def clocks : Clocks := ⟨0,0,0,4,4,4,8,9⟩

def primary (budget : Budget) : Report :=
  ⟨.stateLimit,⟨budget.states,7,2⟩,2⟩

def secondary (budget : Budget) : Report :=
  ⟨.exhausted,⟨budget.states,budget.ms,3⟩,2⟩

theorem fallback_spends_residual_resources :
    let result := schedule .inclusion ⟨100,20⟩ clocks ⟨none,⟨10,3,1⟩⟩ primary secondary
    result.outcome.definitive = true ∧ result.work = ⟨100,26,6⟩ ∧ result.analysisMs = 3 := by
  decide +kernel

theorem saturation_accounts_for_all_attempts :
    (Work.add ⟨usizeMax,usizeMax-1,u128Max⟩ ⟨1,3,1⟩) = ⟨usizeMax,usizeMax,u128Max⟩ := by
  decide +kernel

end Controls

end RegexRel.RustPortfolioSchedule
