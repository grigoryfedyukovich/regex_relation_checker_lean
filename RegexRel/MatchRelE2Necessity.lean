module

public import RegexRel.MatchRelE2DeadStop

@[expose] public section
namespace RegexRel.MatchRelE2

open RustResidualMatch
open RustDerivativeSearch (Limits)

variable {K : Type} [DecidableEq K]

def Fits (m : Model K) (lim : Limits) (s : State K) (k : K) (w : List Scalar) : Prop :=
  (s.states.toFinset ∪ (idealKeys m k w).toFinset).card ≤ max s.states.length lim.maxStates ∧
    ∀ i < (attempted m k w).length, lim.clock (s.generated + i) < lim.deadline

/-- Interning leaves the effective capacity unchanged. With a fresh key,
both the prior and new table sizes are bounded by the configured cap. -/
theorem advance_capacity {m : Model K} {lim : Limits} {s t : State K} {k : K} {c : Scalar}
    (good : Good m s) (known : keyAt s s.current = some k)
    (moved : advance m lim.maxStates {s with generated := s.generated + 1} c = some t) :
    max t.states.length lim.maxStates = max s.states.length lim.maxStates := by
  have spec := advances m lim.maxStates {s with generated := s.generated + 1} k c good known
  obtain ⟨wf, _, seen, _⟩ := spec.2 t moved
  change t.states.toFinset = insert (m.step k c) s.states.toFinset at seen
  have count := congrArg Finset.card seen
  rw [List.toFinset_card_of_nodup wf.1] at count
  by_cases old : m.step k c ∈ s.states.toFinset
  · rw [Finset.insert_eq_of_mem old, List.toFinset_card_of_nodup good.1] at count
    rw [count]
  · rw [Finset.card_insert_of_notMem old, List.toFinset_card_of_nodup good.1] at count
    have room : s.states.length < lim.maxStates := by
      by_contra! full
      have refuse := spec.1.mpr ⟨fun h => old (List.mem_toFinset.mpr h),full⟩
      rw [moved] at refuse
      cases refuse
    rw [max_eq_right (by omega : t.states.length ≤ lim.maxStates), max_eq_right room.le]

/-- Each decisive report carries the exact admitted key set and the number
of pre-transition polls from the truncated ideal path. -/
theorem decided_profile {m : Model K} {lim : Limits} {s : State K} {k : K}
    {w : List Scalar} {b : Bool}
    (good : Good m s) (known : keyAt s s.current = some k)
    (decided : (walk m lim w s).stop = .decided b) :
    Fits m lim s k w ∧
      (walk m lim w s).after.states.toFinset = s.states.toFinset ∪ (idealKeys m k w).toFinset ∧
      (walk m lim w s).after.generated = s.generated + (attempted m k w).length := by
  induction w generalizing s k with
  | nil =>
    have represented := List.mem_toFinset.mpr (List.mem_iff_getElem?.mpr ⟨s.current,known⟩)
    simp [Fits, walk, finish, known, idealKeys, attempted, prefixes, represented,
      List.toFinset_card_of_nodup good.1]
  | cons c cs ih =>
    have represented := List.mem_toFinset.mpr (List.mem_iff_getElem?.mpr ⟨s.current,known⟩)
    by_cases late : lim.deadline ≤ lim.clock s.generated
    · simp [walk, late] at decided
    cases moved : advance m lim.maxStates {s with generated := s.generated + 1} c with
    | none => simp [walk, late, moved] at decided
    | some t =>
      obtain ⟨wf, found, seen, time⟩ :=
        (advances m lim.maxStates {s with generated := s.generated + 1} k c good known).2 t moved
      change t.states.toFinset = insert (m.step k c) s.states.toFinset at seen
      change t.generated = s.generated + 1 at time
      have room := advance_capacity good known moved
      by_cases dead : m.dead (m.step k c) = true
      · have keys : t.states.toFinset = s.states.toFinset ∪ (idealKeys m k (c :: cs)).toFinset := by
          rw [seen, attempted_cons, ite_eq_left dead]
          ext x
          simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty,
            Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          grind
        have len : (attempted m k (c :: cs)).length = 1 := by simp [attempted,dead]
        refine ⟨⟨?_,?_⟩,?_,?_⟩
        · rw [← keys, List.toFinset_card_of_nodup wf.1, ← room]
          exact Nat.le_max_left ..
        · intro i hi
          have zero : i = 0 := by omega
          simpa [zero] using Nat.lt_of_not_le late
        · simpa [walk, late, moved, found, dead, finish] using keys
        · simp [walk, late, moved, found, dead, finish, time, len]
      · have result : walk m lim (c :: cs) s = walk m lim cs t := by
          simp [walk, late, moved, found, dead]
        obtain ⟨⟨fits, early⟩, installed, spent⟩ := ih wf found (result ▸ decided)
        have transfer : t.states.toFinset ∪ (idealKeys m (m.step k c) cs).toFinset =
            s.states.toFinset ∪ (idealKeys m k (c :: cs)).toFinset := by
          rw [seen]
          simpa [idealKeys, attempted, dead] using
            successor_key_union m _ k represented c (attempted m (m.step k c) cs)
        refine ⟨⟨by simpa [transfer,room] using fits,?_⟩,?_,?_⟩
        · intro i hi
          cases i with
          | zero => simpa using Nat.lt_of_not_le late
          | succ i =>
            have bound : i < (attempted m (m.step k c) cs).length := by
              simpa [attempted,dead] using hi
            simpa [time, Nat.add_assoc, Nat.add_comm 1] using early i bound
        · rw [result, installed, transfer]
        · rw [result, spent, time]
          simp [attempted, dead, Nat.add_assoc, Nat.add_comm 1]

end RegexRel.MatchRelE2
