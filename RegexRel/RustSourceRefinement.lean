module

public import RegexRel.RustSourceKey

@[expose] public section

/-!
# Source-map refinement from physical witness symbols

The candidate dictionary retains its original stable identifiers and scan order.
A hint removes every live entry whose allocated symbol occurs in the hint.
If no live entry occurs, refinement removes the first live entry in the order
vector. Under the existing consistency invariant this is exactly its head,
as in the source's `expand_largest` branch.

The policy does not assume that a hint is a genuine concrete counterexample.
An absent, marker-free, or inactive-only hint still decreases the live dictionary
when it is nonempty. No score-order or concrete container execution claim is
needed for that progress theorem. The source loop separately establishes the
soundness of positive probes and concrete fallback.
-/

namespace RegexRel.RustSourceRefinement

open RustSourceKey

universe u
variable {n : Nat} {α : Type u} [DecidableEq α]

/-- The source's witness-symbol set, restricted to currently live entries. -/
def mentioned (code : Fin n → α) (state : State n) (hint : Option (List α)) :
    Finset (Fin n) :=
  state.active.filter (fun i => code i ∈ hint.getD [])

@[simp] theorem mem_mentioned (code : Fin n → α) (state : State n)
    (hint : Option (List α)) (i : Fin n) :
    i ∈ mentioned code state hint ↔ i ∈ state.active ∧ code i ∈ hint.getD [] := by
  simp only [mentioned, Finset.mem_filter]

theorem mentioned_subset (code : Fin n → α) (state : State n)
    (hint : Option (List α)) : mentioned code state hint ⊆ state.active :=
  Finset.filter_subset _ _

@[simp] theorem mentioned_none (code : Fin n → α) (state : State n) :
    mentioned code state none = ∅ := by
  simp [mentioned]

/-- Skip malformed inactive order entries; consistent states never need to. -/
def firstLive (state : State n) : Option (Fin n) :=
  state.order.find? (fun i => decide (i ∈ state.active))

theorem firstLive_some (state : State n) {i : Fin n}
    (h : firstLive state = some i) : i ∈ state.order ∧ i ∈ state.active := by
  have hp := List.find?_some (p := fun j => decide (j ∈ state.active)) h
  exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true hp⟩

theorem firstLive_eq_none_iff (state : State n) :
    firstLive state = none ↔ ∀ i ∈ state.order, i ∉ state.active := by
  simp [firstLive, List.find?_eq_none]

/-- With a valid map/order representation, fallback uses the actual vector head. -/
theorem firstLive_eq_head (state : State n)
    (hc : Consistent state.active state.order) : firstLive state = state.order.head? := by
  cases ho : state.order with
  | nil => simp [firstLive, ho]
  | cons i rest =>
      have hi : i ∈ state.active := (hc.2 i).mp (by simp [ho])
      simp [firstLive, ho, hi]

theorem firstLive_none_iff (state : State n)
    (hc : Consistent state.active state.order) :
    firstLive state = none ↔ state.active = ∅ := by
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact (firstLive_eq_none_iff state).mp h i ((hc.2 i).mpr hi) hi
  · intro h
    simp [firstLive, h]

/-- Expand the hint's live entries, or the first live entry if there are none. -/
def refine (code : Fin n → α) (state : State n) (hint : Option (List α)) : State n :=
  let used := mentioned code state hint
  if used.Nonempty then state.removeMany used
  else
    match firstLive state with
    | none => state
    | some i => state.remove i

theorem refine_subset (code : Fin n → α) (state : State n)
    (hint : Option (List α)) : (refine code state hint).active ⊆ state.active := by
  unfold refine
  dsimp only
  split
  next h => exact Finset.sdiff_subset
  next h =>
    cases firstLive state with
    | none => exact fun _ hmem => hmem
    | some i => exact Finset.erase_subset _ _

theorem refine_consistent (code : Fin n → α) (state : State n)
    (hc : Consistent state.active state.order) (hint : Option (List α)) :
    Consistent (refine code state hint).active (refine code state hint).order := by
  unfold refine
  dsimp only
  split
  next h => exact consistent_removeMany state hc _
  next h =>
    cases firstLive state with
    | none => exact hc
    | some i => exact consistent_remove state hc i

theorem refine_uniqueKeys (target : Fin n → RustAstAdapter.Expr)
    (code : Fin n → α) (state : State n)
    (hu : UniqueKeys target state.active) (hint : Option (List α)) :
    UniqueKeys target (refine code state hint).active :=
  uniqueKeys_mono target (refine_subset code state hint) hu

/-- Dictionary cardinality decreases even for inconclusive or marker-free hints. -/
theorem refine_card_lt (code : Fin n → α) (state : State n)
    (hc : Consistent state.active state.order) (hint : Option (List α))
    (hne : state.active.Nonempty) :
    (refine code state hint).active.card < state.active.card := by
  unfold refine
  dsimp only
  split
  next hm =>
    exact Finset.card_lt_card
      (Finset.sdiff_ssubset (mentioned_subset code state hint) hm)
  next hm =>
    cases hf : firstLive state with
    | none => exact False.elim (hne.ne_empty ((firstLive_none_iff state hc).mp hf))
    | some i => exact remove_progress state i (firstLive_some state hf).2

theorem refine_of_mentioned (code : Fin n → α) (state : State n)
    (hint : Option (List α)) (hm : (mentioned code state hint).Nonempty) :
    refine code state hint = state.removeMany (mentioned code state hint) := by
  simp only [refine, hm, ite_true]

theorem refine_of_unmentioned (code : Fin n → α) (state : State n)
    (hint : Option (List α)) (hm : mentioned code state hint = ∅)
    {i : Fin n} (hf : firstLive state = some i) :
    refine code state hint = state.remove i := by
  simp [refine, hm, hf]

/-- Every live identifier named by the hint disappears without renumbering. -/
theorem mentioned_eliminated (code : Fin n → α) (state : State n)
    (hint : Option (List α)) {i : Fin n} (hi : i ∈ mentioned code state hint) :
    i ∉ (refine code state hint).active := by
  rw [refine_of_mentioned code state hint ⟨i, hi⟩]
  exact fun h => ((removeMany_active_iff state (mentioned code state hint) i).mp h).2 hi

/-- A symbol mentioned in the hint cannot retain any allocated live identifier. -/
theorem hint_symbol_eliminated (code : Fin n → α) (state : State n)
    (hint : Option (List α)) {i : Fin n} (hi : code i ∈ hint.getD []) :
    i ∉ (refine code state hint).active := by
  by_cases ha : i ∈ state.active
  · exact mentioned_eliminated code state hint ((mem_mentioned code state hint i).mpr ⟨ha, hi⟩)
  · exact fun h => ha (refine_subset code state hint h)

/-- A surviving unique key retains the same identifier and lookup behavior. -/
theorem refine_surviving_lookup (target : Fin n → RustAstAdapter.Expr)
    (code : Fin n → α) (state : State n)
    (hc : Consistent state.active state.order) (hu : UniqueKeys target state.active)
    (hint : Option (List α)) (r : RustAstAdapter.Expr) {i : Fin n}
    (h : lookup target state.active state.order r = some i)
    (survives : i ∈ (refine code state hint).active) :
    lookup target (refine code state hint).active (refine code state hint).order r = some i := by
  apply (lookup_eq_some_iff target _ _ (refine_consistent code state hc hint)
    (refine_uniqueKeys target code state hu hint) r i).mpr
  exact ⟨survives, (lookup_some target state.active state.order r h).2.2⟩

/-! These regressions distinguish vector order from numerical identifier order. -/

namespace Examples

def reordered : State 3 := ⟨Finset.univ, [2, 0, 1]⟩

theorem reordered_consistent : Consistent reordered.active reordered.order := by
  unfold Consistent
  decide

theorem fallback_uses_vector_head : firstLive reordered = some 2 := by decide

theorem missing_hint_removes_vector_head :
    refine Fin.val reordered none = ⟨{0, 1}, [0, 1]⟩ := by decide

theorem repeated_hint_removes_all_named_entries :
    refine Fin.val reordered (some [1, 1, 2]) = ⟨{0}, [0]⟩ := by decide

theorem marker_free_hint_uses_vector_head :
    refine Fin.val reordered (some [99]) = ⟨{0, 1}, [0, 1]⟩ := by decide

theorem inactive_hint_uses_next_survivor :
    refine Fin.val (refine Fin.val reordered none) (some [2]) = ⟨{1}, [1]⟩ := by decide

end Examples

end RegexRel.RustSourceRefinement
