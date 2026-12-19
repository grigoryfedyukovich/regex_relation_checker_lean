module

public import RegexRel.MatchRelD1Updates

@[expose] public section

namespace RegexRel.MatchRelD1Reachable

open RustResidualMatch MatchRelD1Store

variable {K : Type} [DecidableEq K]

/-- Every stopping branch keeps a represented, readable current slot. Its
key is the ideal fold through the committed moves. A refused move contributes
its own charge, while neither it nor a timeout advances the fold. -/
theorem walk_invariant (m : Model K) (limits : RustDerivativeSearch.Limits)
    (word : List Scalar) (s : State K) (key : K) (good : Good m s)
    (known : keyAt s s.current = some key) :
    let out := walk m limits word s
    out.stop ≠ .invalidStorage ∧
      ∃ used ≤ word.length,
        StoreRep m (findState out.after.states) out.after ((word.take used).foldl m.step key) ∧
        out.after.generated = s.generated + used + out.stop.TriedExtra := by
  have rep {t : State K} {k : K} (wf : Good m t) (read : keyAt t t.current = some k) :
      StoreRep m (findState t.states) t k := ⟨wf, read, findState_exact wf.1⟩
  induction word generalizing s key with
  | nil =>
      simp only [walk, finish, known]
      exact ⟨by simp, 0, Nat.le_refl _, rep good known, rfl⟩
  | cons c cs ih =>
      simp only [walk]
      split
      next expired =>
        exact ⟨by simp, 0, Nat.zero_le _, rep good known, rfl⟩
      next timely =>
        let charged := {s with generated := s.generated + 1}
        have move := advances m limits.maxStates charged key c good known
        split
        next refused =>
          exact ⟨by simp, 0, Nat.zero_le _, rep good known, rfl⟩
        next t moved =>
          obtain ⟨wf, read, _, count⟩ := move.2 t moved
          rw [read]
          by_cases dead : m.dead (m.step key c) = true
          · simp only [ite_eq_left dead, finish, read]
            exact ⟨by simp, 1, by simp, rep wf read, by simpa [charged, Stop.TriedExtra] using count⟩
          · simp only [ite_eq_right dead]
            obtain ⟨valid, used, within, reached, counter⟩ := ih t _ wf read
            refine ⟨valid, used + 1, Nat.succ_le_succ within, ?_, ?_⟩
            · simpa only [List.take_succ_cons, List.foldl_cons] using reached
            · rw [counter, count]
              change s.generated + 1 + used + _ = s.generated + (used + 1) + _
              omega

theorem residual_store_invariant (m : Model K) (limits : RustDerivativeSearch.Limits)
    (start : K) (word : List Scalar) :
    let out := run m limits start word
    out.stop ≠ .invalidStorage ∧
      ∃ used ≤ word.length,
        StoreRep m (findState out.after.states) out.after ((word.take used).foldl m.step start) ∧
        out.after.generated = used + out.stop.TriedExtra := by
  simpa only [run, seed, Nat.zero_add] using
    walk_invariant m limits word (seed start) start (start_good m start) rfl

end RegexRel.MatchRelD1Reachable
