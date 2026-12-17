module

public import RegexRel.RustSearchRegionContainment

@[expose] public section

namespace RegexRel.RustSearchRegionComplete

open RustSearchMachine RustSearchRegion
open RustSearchExpand (ObservationSupply)
open RustSearchResources (fanout Definitive)

structure ArithmeticFits (cap branches wordMax : Nat) : Prop where
  visited : cap + 1 ≤ wordMax
  transitions : cap * branches ≤ wordMax
  observations : cap * (branches + 1) ≤ wordMax

/-- The checked cover bounds every visited key, including the pending
key on a capacity exit. The global fanout remains sufficient for this route. -/
theorem run_complete_of_cover {query : Query} (profile : Profile query) (cover : List (Key query))
    (cap deadline wordMax : Nat) (clock : ObservationSupply)
    (checked : checkCover profile cover = true) (fits : cover.length ≤ cap)
    (arithmetic : ArithmeticFits cap (fanout query) wordMax)
    (timely : ∀ i < cap * (fanout query + 1), clock i < deadline) :
    ∃ report, RustSearchDriver.run profile cap deadline clock = some report ∧ Definitive report := by
  have deadPresent := ((checkCover_iff profile cover).mp checked).deadMember
  have nonempty : 0 < cover.length := List.length_pos_of_mem deadPresent
  have positive := nonempty.trans_le fits
  obtain ⟨report, ran, _⟩ := RustSearchDriver.run_admitted profile cap deadline (fanout query)
    wordMax clock positive arithmetic.transitions (RustSearchResources.outgoing_bound query)
  obtain ⟨_, _, polls, guard, _⟩ := RustSearchResources.run_resource_bounds profile cap deadline wordMax
    clock positive arithmetic.transitions report ran
  obtain ⟨_, bounded, pending⟩ := RustSearchRegionContainment.run_visited_subset profile cover checked
    cap deadline wordMax clock positive arithmetic.transitions ran
  refine ⟨report, ran, ?_⟩
  cases report with
  | mk reason after =>
    cases reason with
    | exhausted => trivial
    | found => trivial
    | timeoutHead =>
      obtain ⟨observed, late⟩ := guard
      change 0 < after.observations at observed
      change after.observations ≤ _ at polls
      change deadline ≤ clock (after.observations - 1) at late
      exact (Nat.not_lt_of_ge late (timely (after.observations - 1) (by omega))).elim
    | timeoutExpansion =>
      obtain ⟨observed, late⟩ := guard
      change 0 < after.observations at observed
      change after.observations ≤ _ at polls
      change deadline ≤ clock (after.observations - 1) at late
      exact (Nat.not_lt_of_ge late (timely (after.observations - 1) (by omega))).elim
    | stateLimit =>
      change after.store.visited.length = cap + 1 at pending
      change after.store.visited.length ≤ cover.length at bounded
      omega

end RegexRel.RustSearchRegionComplete
