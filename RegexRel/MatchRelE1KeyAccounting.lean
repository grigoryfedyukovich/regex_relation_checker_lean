module

public import RegexRel.MatchRelE1Prefix

@[expose] public section
namespace RegexRel.MatchRelE1

open RustNfaMatch

/-- Distinct-key accounting reserves exactly one entry for the initial key
regardless of how often the path returns to it. -/
theorem initial_key_once {g slots start w keys} (path : Route g slots start w keys) :
    (keys.toFinset ∩ {start}).card = 1 := by
  have member : start ∈ keys.toFinset := List.mem_toFinset.mpr (route_starts path)
  have eq : keys.toFinset ∩ {start} = {start} := by
    ext k
    simp only [Finset.mem_inter, Finset.mem_singleton]
    exact ⟨And.right, fun h => ⟨h.symm ▸ member, h⟩⟩
  simp [eq]

/-- The computed count of a prefix can grow only by installing its next
key, which changes the count exactly when the key is absent. -/
theorem prefix_count_step (keys : List Key) (n : Nat) (h : n < keys.length) :
    (keys.take (n + 1)).toFinset.card =
      (keys.take n).toFinset.card + if keys[n] ∈ (keys.take n).toFinset then 0 else 1 := by
  have step : (keys.take (n + 1)).toFinset = insert keys[n] (keys.take n).toFinset := by
    rw [List.take_succ_eq_append_getElem h, List.toFinset_append, List.toFinset_cons,
      List.toFinset_nil, Finset.insert_empty, Finset.union_singleton]
  rw [step]
  by_cases old : keys[n] ∈ (keys.take n).toFinset
  · simp [old, Finset.insert_eq_of_mem old]
  · simp [old, Finset.card_insert_of_notMem old]

/-- Identify the unique first scalar whose successor would take the count
above a positive cap. The two prefix lengths count the initial key. -/
theorem first_excess {g slots start w keys cap} (path : Route g slots start w keys)
    (positive : 0 < cap) (exceeds : cap < keys.toFinset.card) :
    ∃ n, n < w.length ∧
      (∀ j ≤ n, (keys.take (j + 1)).toFinset.card ≤ cap) ∧
      (keys.take (n + 1)).toFinset.card = cap ∧
      (keys.take (n + 2)).toFinset.card = cap + 1 := by
  let excessive := fun j => cap < (keys.take (j + 1)).toFinset.card
  have count := route_count path
  have appears : ∃ j, excessive j := ⟨w.length, by
    simpa [excessive, ← count] using exceeds⟩
  have first := Nat.find_spec appears
  have bound := Nat.find_min' appears (m := w.length) (by
    simpa [excessive, ← count] using exceeds)
  have nonzero : 0 < Nat.find appears := by
    by_contra! h
    have zero : Nat.find appears = 0 := by omega
    rw [zero] at first
    have atMost := (List.toFinset_card_le (keys.take 1)).trans (List.length_take_le _ _)
    change cap < (keys.take 1).toFinset.card at first
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt nonzero)
  have before : ∀ j ≤ n, (keys.take (j + 1)).toFinset.card ≤ cap := by
    intro j hj
    exact Nat.le_of_not_lt (Nat.find_min appears (by omega))
  refine ⟨n, by omega, before, ?_, ?_⟩
  all_goals
   rw [hn] at first
   change cap < (keys.take (n + 2)).toFinset.card at first
   have step := prefix_count_step keys (n + 1) (by omega)
   change (keys.take (n + 2)).toFinset.card = (keys.take (n + 1)).toFinset.card + _ at step
   have prior := before n (Nat.le_refl _)
   split at step <;> omega

end RegexRel.MatchRelE1
