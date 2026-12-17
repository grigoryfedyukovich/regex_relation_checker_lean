module

public import RegexRel.RustCostedClosureScratchStorage

@[expose] public section

namespace RegexRel.RustCostedTransitionSeedStorage

open RustNfaArena (Nfa NfaWF Transition readState)
open RustNfaClosure (Worklist mark initial scan drain)
open RustNfaStep (collectRow collectRows targets labelMatches)
open RustCostedClosureScratchStorage (ScratchBound scratchCells mark_preserves_scratch_bound
  closure_scratch_cells_bounded)

theorem collect_row_preserves_scratch_bound {states capacity : Nat}
    (actualScalar : Scalar) (edges : List Transition) {work next : Worklist}
    (safe : ScratchBound states capacity work) (collected : collectRow capacity actualScalar edges work = some next) :
    ScratchBound states capacity next := by
  induction edges generalizing work with
  | nil => exact Option.some.inj collected ▸ safe
  | cons edge rest ih =>
    cases labeled : labelMatches actualScalar edge with
    | false =>
      exact ih safe (by simpa only [collectRow,labeled,Bool.false_eq_true,↓reduceIte] using collected)
    | true =>
      have moved : (mark capacity edge.target work).bind (collectRow capacity actualScalar rest) = some next := by
        simpa only [collectRow,labeled,↓reduceIte] using collected
      obtain ⟨middle,marked,remaining⟩ := Option.bind_eq_some_iff.mp moved
      exact ih (mark_preserves_scratch_bound safe marked) remaining

theorem collect_rows_preserves_scratch_bound (nfa : Nfa) {states capacity : Nat}
    (scalar : Scalar) (rows : List Nat) {work next : Worklist}
    (safe : ScratchBound states capacity work) (collected : collectRows nfa capacity scalar rows work = some next) :
    ScratchBound states capacity next := by
  induction rows generalizing work with
  | nil => exact Option.some.inj collected ▸ safe
  | cons origin rest ih =>
    obtain ⟨row,_,later⟩ := Option.bind_eq_some_iff.mp collected
    obtain ⟨middle,found,resumed⟩ := Option.bind_eq_some_iff.mp later
    exact ih (collect_row_preserves_scratch_bound scalar row.transitions safe found) resumed

/-- The transition target list remains bounded while the epsilon closure
    fills its separate marks and pending stack. The count is in logical
    cells of the model's data structures. -/
theorem seed_and_closure_scratch_bounded {resources nfa} (wf : NfaWF resources nfa)
    (capacity : Nat) (fit : nfa.states.length ≤ capacity) (scalar : Scalar) (active seeds : List Nat)
    (canonical : RustNfaSubset.Canonical nfa.states.length active)
    (obtained : targets nfa capacity scalar active = some seeds) {seeded closed : Worklist}
    (admitted : scan capacity seeds (initial nfa.states.length) = some seeded)
    (expanded : drain nfa capacity nfa.states.length seeded = some closed) :
    seeds.length + scratchCells seeded ≤ 2*nfa.states.length+capacity ∧
      seeds.length + scratchCells closed ≤ 2*nfa.states.length+capacity := by
  obtain ⟨actual,exact,distinct,inRange,_⟩ :=
    RustNfaStep.targets_contract wf capacity fit scalar active canonical.2
  have same : actual = seeds := Option.some.inj (exact.symm.trans obtained)
  subst actual
  have contained : seeds.toFinset ⊆ Finset.range nfa.states.length := by
    intro id listed
    exact Finset.mem_range.mpr (inRange id (List.mem_toFinset.mp listed))
  have bounded : seeds.length ≤ nfa.states.length := by
    simpa only [List.toFinset_card_of_nodup distinct,Finset.card_range] using Finset.card_le_card contained
  obtain ⟨initialBound,finalBound⟩ := closure_scratch_cells_bounded nfa capacity seeds admitted expanded
  omega

end RegexRel.RustCostedTransitionSeedStorage
