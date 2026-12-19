module

public import RegexRel.MatchRelE2Ideal

@[expose] public section
namespace RegexRel.MatchRelE2

open RustResidualMatch
open RustDerivativeSearch (Limits)

variable {K : Type} [DecidableEq K]

/-- A successful prefix whose last state can enter the next poll. This has
one constructor per completed nondead move and records the clock read
and the original worker transition. -/
inductive ReadyPrefix (m : Model K) (lim : Limits) : State K → K → List Scalar → State K → Prop
  | initial (s : State K) (k : K) : ReadyPrefix m lim s k [] s
  | move {s t u : State K} {k : K} {c : Scalar} {cs : List Scalar}
      (timely : lim.clock s.generated < lim.deadline)
      (advanced : advance m lim.maxStates {s with generated := s.generated + 1} c = some t)
      (live : m.dead (m.step k c) = false)
      (rest : ReadyPrefix m lim t (m.step k c) cs u) :
      ReadyPrefix m lim s k (c :: cs) u

/-- Structural keys of the successor path include the first successor,
so registering it and then visiting its path gives the same union as
visiting the complete path from the old current key. -/
theorem successor_key_union (m : Model K) (seen : Finset K) (k : K) (known : k ∈ seen)
    (c : Scalar) (cs : List Scalar) :
    insert (m.step k c) seen ∪ (prefixes m (m.step k c) cs).toFinset =
      seen ∪ (prefixes m k (c :: cs)).toFinset := by
  have next := prefixes_seed m (m.step k c) cs
  ext x
  simp only [prefixes, List.toFinset_cons, Finset.mem_union, Finset.mem_insert, List.mem_toFinset]
  grind

theorem ready_prefix_ids {m : Model K} {lim : Limits} {s t : State K} {k : K} {w : List Scalar}
    (path : ReadyPrefix m lim s k w t) (good : Good m s) (known : keyAt s s.current = some k) :
    Good m t ∧ keyAt t t.current = some (w.foldl m.step k) ∧
      t.states.toFinset = s.states.toFinset ∪ (prefixes m k w).toFinset ∧
      t.generated = s.generated + w.length ∧ (∀ i < w.length, lim.clock (s.generated + i) < lim.deadline) := by
  induction path with
  | initial s k =>
    have represented := List.mem_toFinset.mpr (List.mem_iff_getElem?.mpr ⟨s.current,known⟩)
    simp [good, known, prefixes, represented]
  | @move s t u k c cs timely moved live rest ih =>
    have represented := List.mem_toFinset.mpr (List.mem_iff_getElem?.mpr ⟨s.current,known⟩)
    obtain ⟨wf, found, keys, time⟩ := (advances m lim.maxStates {s with generated := s.generated + 1} k c good known).2 t moved
    change t.generated = s.generated + 1 at time
    obtain ⟨valid, current, sets, count, before⟩ := ih wf found
    refine ⟨valid,current,?_,?_,?_⟩
    · rw [sets, keys]
      exact successor_key_union m _ k represented c cs
    · simp only [List.length_cons]
      omega
    · intro i bound
      cases i with
      | zero => simpa using timely
      | succ i =>
        have validIndex : i < cs.length := by simpa using bound
        simpa [time, Nat.add_assoc, Nat.add_comm 1] using before i validIndex

theorem ready_keys_before_poll {m : Model K} {lim : Limits} {start : K}
    {prefixWord : List Scalar} {s : State K} (path : ReadyPrefix m lim (seed start) start prefixWord s)
    (suffix : List Scalar) :
    s.states.toFinset =
      ((idealKeys m start (prefixWord ++ suffix)).take (prefixWord.length + 1)).toFinset := by
  have live : Live m start prefixWord := by
    generalize hs : seed start = original at path
    clear hs
    induction path with
    | initial => trivial
    | move _ _ live _ ih => exact ⟨live,ih⟩
  have prefixEq : ∀ {k} {pre : List Scalar}, Live m k pre →
      (idealKeys m k (pre ++ suffix)).take (pre.length + 1) = prefixes m k pre := by
    intro k pre hlive
    induction pre generalizing k with
    | nil =>
      cases suffix with
      | nil => rfl
      | cons c cs => rw [List.nil_append, attempted_cons]; rfl
    | cons c cs ih =>
      obtain ⟨head, tail⟩ := hlive
      rw [List.cons_append, attempted_cons, List.length_cons, List.take_succ_cons]
      simp only [head, Bool.false_eq_true, ite_false, prefixes, List.cons.injEq, true_and]
      exact ih tail
  rw [prefixEq live, (ready_prefix_ids path (start_good m start) rfl).2.2.1]
  simp [seed, prefixes_seed]

end RegexRel.MatchRelE2
