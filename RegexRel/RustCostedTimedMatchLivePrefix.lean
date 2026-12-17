module

public import RegexRel.RustCostedTimedMatchStorage

@[expose] public section

namespace RegexRel.RustCostedTimedMatchLivePrefix

open RustNfaArena (Nfa NfaWF)
open RustNfaSubset (Canonical)
open RustNfaMatch (Key Position advance initial)
open RustSearchExpand (ObservationSupply)
open RustCostedTimedMatchStorage

/-- A prefix records the exact consumed scalars and the position reached
    before the next accepting check or clock poll. -/
inductive LivePrefix (graph : Nfa) (slots cap deadline : Nat) (clock : ObservationSupply)
    (initialPos : Position) : List Scalar → Position → Prop where
  | empty : LivePrefix graph slots cap deadline clock initialPos [] initialPos
  | step {before : Position} {consumed : List Scalar} {scalar : Scalar} {next : Key}
      (earlier : LivePrefix graph slots cap deadline clock initialPos consumed before)
      (timely : clock before.cursor < deadline)
      (computed : RustNfaStep.step graph slots before.subset scalar = some next)
      (admitted : next ∈ before.seen ∨ before.seen.card < cap) :
      LivePrefix graph slots cap deadline clock initialPos (consumed ++ [scalar]) (advance before next)

private theorem computed_key_canonical {resources graph slots subset scalar next}
    (wf : NfaWF resources graph) (fit : graph.states.length ≤ slots)
    (canonical : Canonical graph.states.length subset)
    (computed : RustNfaStep.step graph slots subset scalar = some next) :
    Canonical graph.states.length next := by
  obtain ⟨result,exact,valid,_⟩ := RustNfaStep.step_semantic wf slots fit subset scalar canonical
  exact (Option.some.inj (exact.symm.trans computed)) ▸ valid

theorem live_prefix_positions_bounded {resources graph slots cap deadline clock start consumed position}
    (wf : NfaWF resources graph) (fit : graph.states.length ≤ slots)
    (canonical : Canonical graph.states.length start)
    (reached : LivePrefix graph slots cap deadline clock (initial start) consumed position) :
    PositionBound graph.states.length cap position := by
  induction reached with
  | empty =>
    refine ⟨canonical,?_,?_⟩
    · intro key present
      have equal : key = start := Finset.mem_singleton.mp present
      exact equal.symm ▸ canonical
    · change ({start} : Finset Key).card ≤ max 1 cap
      rw [Finset.card_singleton]
      exact Nat.le_max_left _ _
  | @step before consumed scalar next earlier timely computed admitted ih =>
    have safe := computed_key_canonical wf fit ih.active computed
    refine ⟨safe,?_,?_⟩
    · intro key present
      rcases Finset.mem_insert.mp present with rfl | old
      · exact safe
      · exact ih.remembered key old
    · rw [RustNfaMatch.advance_card]
      by_cases known : next ∈ before.seen
      · simpa only [ite_eq_left known] using ih.count
      · rw [ite_eq_right known]
        exact (Nat.succ_le_of_lt (admitted.resolve_left known)).trans (Nat.le_max_right _ _)

private theorem position_live_cells_bound {states cap position}
    (bound : PositionBound states cap position) :
    positionCells position ≤ states + max 1 cap*(1+states) := by
  have sum : position.seen.sum (fun key => 1+key.length) ≤ position.seen.sum (fun _ => 1+states) :=
    Finset.sum_le_sum fun key present =>
      Nat.add_le_add_left (canonical_key_length_le _ _ (bound.remembered key present)) 1
  rw [Finset.sum_const,nsmul_eq_mul] at sum
  exact Nat.add_le_add (canonical_key_length_le _ _ bound.active)
    (sum.trans (Nat.mul_le_mul_right _ bound.count))

/-- At every reached position the logical storage bound also covers the
    next computed key, before the cap check decides whether to keep it. -/
theorem live_prefix_with_pending_key_bounded {resources graph slots cap deadline clock start consumed position scalar next}
    (wf : NfaWF resources graph) (fit : graph.states.length ≤ slots)
    (started : RustNfaStep.startSubset graph slots = some start)
    (reached : LivePrefix graph slots cap deadline clock (initial start) consumed position)
    (computed : RustNfaStep.step graph slots position.subset scalar = some next) :
    positionCells position + next.length ≤ matchReportCellBudget graph.states.length cap := by
  obtain ⟨seed,exact,canonical,_⟩ := RustNfaStep.start_semantic wf slots fit
  have startCanonical : Canonical graph.states.length start :=
    (Option.some.inj (exact.symm.trans started)) ▸ canonical
  have safe := live_prefix_positions_bounded wf fit startCanonical reached
  have cells := position_live_cells_bound safe
  have pending := canonical_key_length_le _ _ (computed_key_canonical wf fit safe.active computed)
  unfold matchReportCellBudget
  omega

end RegexRel.RustCostedTimedMatchLivePrefix
