module

public import RegexRel.RustPortfolioSegments

@[expose] public section

namespace RegexRel.RustPortfolioMemberWork

open RustNfaArena (Nfa readState)
open RustShortestNfaWord (Item Search Stop Turn pop advance run searchWord potential outgoing offers relaxList)
open RustOrientation (Budget)
open RustPortfolioSchedule (Work)
open RustPortfolioSegments (minimumOutcome)

def outgoingAttempts (nfa : Nfa) (state : Nat) : Nat :=
  match readState nfa.states state with
  | none => 0
  | some row => row.epsilon.length + row.transitions.length

inductive CountedTurn where
  | stop (status : Stop) (visited : Nat)
  | more (search : Search) (emitted : Nat)

def CountedTurn.erase : CountedTurn → Turn
  | .stop status _ => .stop status
  | .more search _ => .more search

/-- The settled count includes the accepting pop. Generated work includes
the raw interval edges whose scalar minimum does not exist. -/
def countedTurn (nfa : Nfa) (cap : Nat) (live : Bool) (search : Search) : CountedTurn :=
  match pop search.heap with
  | none => .stop .exhausted search.settled.card
  | some (item,remaining) =>
    if !live then .stop .timedOut search.settled.card
    else if !decide (search.current item) then .more {search with heap := remaining} 0
    else if cap ≤ search.settled.card then .stop .stateLimit search.settled.card
    else if item.state = nfa.accept then .stop (.found item.word) (search.settled.card+1)
    else .more (relaxList (search.mark item remaining) (offers (outgoing nfa) item))
      (outgoingAttempts nfa item.state)

theorem erase_counted_turn (nfa : Nfa) (cap : Nat) (live : Bool) (search : Search) :
    (countedTurn nfa cap live search).erase = advance nfa cap live search := by
  cases popped : pop search.heap with
  | none => simp [countedTurn,advance,popped,CountedTurn.erase]
  | some pair =>
    obtain ⟨item,rest⟩ := pair
    cases live with
    | false => simp [countedTurn,advance,popped,CountedTurn.erase]
    | true =>
      by_cases current : search.current item
      · by_cases limited : cap ≤ search.settled.card
        · simp [countedTurn,advance,popped,current,limited,CountedTurn.erase]
        · by_cases accepts : item.state = nfa.accept <;>
            simp [countedTurn,advance,popped,current,limited,accepts,CountedTurn.erase]
      · simp [countedTurn,advance,popped,current,CountedTurn.erase]

structure NativeReport where
  status : Stop
  visited : Nat
  generated : Nat

def drive (nfa : Nfa) (cap : Nat) (live : Nat → Bool) : Nat → Nat → Search → Nat → NativeReport
  | 0,_,search,generated => ⟨.incomplete,search.settled.card,generated⟩
  | fuel + 1,index,search,generated =>
    match countedTurn nfa cap (live index) search with
    | .stop status visited => ⟨status,visited,generated⟩
    | .more next emitted =>
      drive nfa cap live fuel (index+1) next (min RustPortfolioSchedule.usizeMax (generated+emitted))

theorem erase_counted_drive (nfa : Nfa) (cap : Nat) (live : Nat → Bool)
    (fuel index : Nat) (search : Search) (generated : Nat) :
    (drive nfa cap live fuel index search generated).status = run nfa cap live fuel index search := by
  induction fuel generalizing index search generated with
  | zero => rfl
  | succ fuel ih =>
    have same := erase_counted_turn nfa cap (live index) search
    unfold drive run
    rw [← same]
    cases countedTurn nfa cap (live index) search with
    | stop => rfl
    | more => exact ih _ _ _

def memberReport (nfa : Nfa) (budget : Budget) (live : Nat → Bool) : NativeReport :=
  let initial := Search.initial nfa.start
  drive nfa budget.states live (potential nfa initial + 1) 0 initial 0

theorem erase_member_report (nfa : Nfa) (budget : Budget) (live : Nat → Bool) :
    (memberReport nfa budget live).status = searchWord nfa budget.states live := by
  exact erase_counted_drive _ _ _ _ _ _ _

def NativeReport.work (report : NativeReport) : Work := ⟨report.visited,report.generated,0⟩

theorem member_report_minimum (nfa : Nfa) (profile : RustSearchMachine.Side nfa) (budget : Budget)
    (live : Nat → Bool) (result : Option (List Scalar))
    (reported : RustPortfolioSegments.answer (minimumOutcome (memberReport nfa budget live).status) = some result) :
    MinimumWord.ResultSpec (RustSearchMachine.eNfa nfa profile).accepts result := by
  rw [erase_member_report] at reported
  exact RustPortfolioSegments.member_query_contract nfa profile budget live result reported

end RegexRel.RustPortfolioMemberWork
