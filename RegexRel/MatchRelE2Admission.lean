module

public import RegexRel.MatchRelE2Necessity

@[expose] public section
namespace RegexRel.MatchRelE2

open RustResidualMatch
open RustDerivativeSearch (Limits)

variable {K : Type} [DecidableEq K]

theorem fits_decides {m : Model K} {lim : Limits} {s : State K} {k : K} {w : List Scalar}
    (good : Good m s) (known : keyAt s s.current = some k) (fits : Fits m lim s k w) :
    ∃ b, (walk m lim w s).stop = .decided b := by
  induction w generalizing s k with
  | nil => exact ⟨m.accept k, by simp [walk,finish,known]⟩
  | cons c cs ih =>
    have represented := List.mem_toFinset.mpr (List.mem_iff_getElem?.mpr ⟨s.current,known⟩)
    have timely : lim.clock s.generated < lim.deadline := by
      simpa using fits.2 0 (by simp [attempted])
    have spec := advances m lim.maxStates {s with generated := s.generated + 1} k c good known
    cases moved : advance m lim.maxStates {s with generated := s.generated + 1} c with
    | none =>
      obtain ⟨fresh,full⟩ := spec.1.mp moved
      change m.step k c ∉ s.states at fresh
      change lim.maxStates ≤ s.states.length at full
      have present : m.step k c ∈ (idealKeys m k (c :: cs)).toFinset := by
        rw [attempted_cons]
        split
        · simp
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp
            (initial_key_counted m (m.step k c) cs).1))
      have bounds : insert (m.step k c) s.states.toFinset ⊆
          s.states.toFinset ∪ (idealKeys m k (c :: cs)).toFinset := by
        intro a h
        rcases Finset.mem_insert.mp h with rfl | old
        · exact Finset.mem_union_right _ present
        · exact Finset.mem_union_left _ old
      have size := (Finset.card_le_card bounds).trans fits.1
      rw [max_eq_left full, Finset.card_insert_of_notMem (fun h => fresh (List.mem_toFinset.mp h)),
        List.toFinset_card_of_nodup good.1] at size
      omega
    | some t =>
      obtain ⟨wf, found, seen, time⟩ := spec.2 t moved
      change t.states.toFinset = insert (m.step k c) s.states.toFinset at seen
      change t.generated = s.generated + 1 at time
      by_cases dead : m.dead (m.step k c) = true
      · exact ⟨m.accept (m.step k c), by simp [walk, Nat.not_le_of_gt timely, moved, found, dead, finish]⟩
      · have room := advance_capacity good known moved
        have transfer : t.states.toFinset ∪ (idealKeys m (m.step k c) cs).toFinset =
            s.states.toFinset ∪ (idealKeys m k (c :: cs)).toFinset := by
          rw [seen]
          simpa [idealKeys, attempted, dead] using
            successor_key_union m _ k represented c (attempted m (m.step k c) cs)
        have more : Fits m lim t (m.step k c) cs := by
          refine ⟨?_,?_⟩
          · rw [transfer,room]
            exact fits.1
          · intro i hi
            rw [time, Nat.add_assoc]
            have bound : 1 + i < (attempted m k (c :: cs)).length := by
              simpa [attempted,dead,Nat.add_comm 1] using hi
            exact fits.2 (1 + i) bound
        simpa [walk, Nat.not_le_of_gt timely, moved, found, dead] using ih wf found more

/-- The raw worker counts the seed even at cap zero. All remaining capacity
and timing constraints are on the ideal path, including the first dead
successor, with no polls on the suffix that follows it. -/
theorem residual_admission_iff (m : Model K) (lim : Limits) (k : K) (w : List Scalar) :
    (∃ b, (run m lim k w).stop = .decided b) ↔
      (idealKeys m k w).toFinset.card ≤ max 1 lim.maxStates ∧
        (∀ i < (attempted m k w).length, lim.clock i < lim.deadline) := by
  have known : keyAt (seed k) (seed k).current = some k := rfl
  have root := (initial_key_counted m k w).1
  have fits : Fits m lim (seed k) k w ↔
      (idealKeys m k w).toFinset.card ≤ max 1 lim.maxStates ∧
        (∀ i < (attempted m k w).length, lim.clock i < lim.deadline) := by
    simp [Fits, seed, root]
  exact ⟨fun ⟨_,h⟩ => fits.mp (decided_profile (start_good m k) known h).1,
    fun h => fits_decides (start_good m k) known (fits.mpr h)⟩

end RegexRel.MatchRelE2
