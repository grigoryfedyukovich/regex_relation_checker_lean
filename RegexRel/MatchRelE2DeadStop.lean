module

public import RegexRel.MatchRelE2Prefix

@[expose] public section
namespace RegexRel.MatchRelE2

open RustResidualMatch
open RustDerivativeSearch (Limits)

variable {K : Type} [DecidableEq K]

theorem walk_ready_prefix {m : Model K} {lim : Limits} {s t : State K} {k : K}
    {pre : List Scalar} (path : ReadyPrefix m lim s k pre t)
    (good : Good m s) (known : keyAt s s.current = some k) (suffix : List Scalar) :
    walk m lim (pre ++ suffix) s = walk m lim suffix t := by
  induction path with
  | initial => rfl
  | @move s t u k c cs timely moved live rest ih =>
    obtain ⟨wf, found, _, _⟩ :=
      (advances m lim.maxStates {s with generated := s.generated + 1} k c good known).2 t moved
    simpa [walk, Nat.not_le_of_gt timely, moved, found, live] using ih wf found

/-- A fresh dead successor is refused before the worker can return a
decisive rejection. Refusal leaves the installed table, cache and ID
unchanged and counts the attempted move. -/
theorem fresh_dead_refusal {m : Model K} {lim : Limits} {s : State K}
    {k : K} {c : Scalar} {suffix : List Scalar}
    (good : Good m s) (known : keyAt s s.current = some k)
    (timely : lim.clock s.generated < lim.deadline)
    (_dead : m.dead (m.step k c) = true)
    (fresh : m.step k c ∉ s.states) (full : lim.maxStates ≤ s.states.length) :
    walk m lim (c :: suffix) s = ⟨.stateLimit,{s with generated := s.generated + 1}⟩ := by
  have refuse := (advances m lim.maxStates {s with generated := s.generated + 1} k c good known).1.mpr
    ⟨fresh,full⟩
  simp [walk, Nat.not_le_of_gt timely, refuse]

/-- After an affordable and timely dead visit, the same rejection and
accounting are returned for every remaining suffix. -/
theorem walk_dead_suffix {m : Model K} {lim : Limits} {s t : State K} {k : K} {c : Scalar}
    (good : Good m s) (known : keyAt s s.current = some k) (timely : lim.clock s.generated < lim.deadline)
    (moved : advance m lim.maxStates {s with generated := s.generated + 1} c = some t)
    (dead : m.dead (m.step k c) = true) (suffix : List Scalar) :
    walk m lim (c :: suffix) s = ⟨.decided false,t⟩ := by
  obtain ⟨_,found,_,_⟩ :=
    (advances m lim.maxStates {s with generated := s.generated + 1} k c good known).2 t moved
  have reject : m.accept (m.step k c) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have belongs := (m.accepts _).mp h
    rw [m.rejects _ dead] at belongs
    exact Language.notMem_zero [] belongs
  simp [walk, Nat.not_le_of_gt timely, moved, found, dead, finish, reject]

theorem run_dead_suffix {m : Model K} {lim : Limits} {start : K} {pre : List Scalar}
    {s t : State K} {c : Scalar} (path : ReadyPrefix m lim (seed start) start pre s)
    (timely : lim.clock s.generated < lim.deadline)
    (moved : advance m lim.maxStates {s with generated := s.generated + 1} c = some t)
    (dead : m.dead (m.step (pre.foldl m.step start) c) = true) (suffix : List Scalar) :
    run m lim start (pre ++ c :: suffix) = ⟨.decided false,t⟩ := by
  obtain ⟨good, known, _⟩ := ready_prefix_ids path (start_good m start) rfl
  rw [run, walk_ready_prefix path (start_good m start) rfl]
  exact walk_dead_suffix good known timely moved dead suffix

end RegexRel.MatchRelE2
