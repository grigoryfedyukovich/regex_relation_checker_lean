module

public import RegexRel.MatchRelE3Width

@[expose] public section
namespace RegexRel.MatchRelE3

open RustResidualMatch
open RustDerivativeSearch (Limits)
open MatchSource (Samples)

variable {K : Type} [DecidableEq K]

theorem cached_move_storage (m : Model K) (cap : Nat) {s t : State K} {c : Scalar}
    (ran : advance m cap s c = some t) : t.cache.length ≤ s.cache.length + 1 := by
  unfold advance at ran
  split at ran
  · cases ran
    simp
  · cases state : keyAt s s.current with
    | none => simp [state] at ran
    | some k =>
      cases installed : intern s.states (m.step k c) cap with
      | none => simp [state, installed] at ran
      | some pair =>
        obtain ⟨id,states⟩ := pair
        simp [state, installed] at ran
        cases ran
        simp

theorem ready_prefix_storage {m : Model K} {lim : Limits} {s t : State K} {k : K}
    {w : List Scalar} (path : MatchRelE2.ReadyPrefix m lim s k w t) :
    t.cache.length ≤ s.cache.length + w.length := by
  induction path with
  | initial => simp
  | @move s t u k c cs timely moved live rest ih =>
    have bound := cached_move_storage m lim.maxStates moved
    simp only [List.length_cons]
    change t.cache.length ≤ s.cache.length + 1 at bound
    omega

theorem residual_walk_storage {m : Model K} {lim : Limits} {s : State K} {k : K} {w : List Scalar}
    (good : Good m s) (known : keyAt s s.current = some k) :
    let out := walk m lim w s
    out.after.states.length ≤ max s.states.length lim.maxStates ∧
      out.after.cache.length + s.generated ≤ s.cache.length + out.after.generated := by
  induction w generalizing s k with
  | nil => simp [walk, finish, known]
  | cons c cs ih =>
    by_cases late : lim.deadline ≤ lim.clock s.generated
    · simp [walk, late]
    cases moved : advance m lim.maxStates {s with generated := s.generated + 1} c with
    | none => simp [walk, late, moved]
    | some t =>
      obtain ⟨wf, found, _, time⟩ :=
        (advances m lim.maxStates {s with generated := s.generated + 1} k c good known).2 t moved
      change t.generated = s.generated + 1 at time
      have cap := MatchRelE2.advance_capacity good known moved
      have keys : t.states.length ≤ max s.states.length lim.maxStates := cap ▸ Nat.le_max_left ..
      have cache := cached_move_storage m lim.maxStates moved
      change t.cache.length ≤ s.cache.length + 1 at cache
      by_cases dead : m.dead (m.step k c) = true
      · simp [walk, late, moved, found, dead, finish, keys, time]
        omega
      · simpa [walk, late, moved, found, dead] using
          (show (walk m lim cs t).after.states.length ≤ max s.states.length lim.maxStates ∧
            (walk m lim cs t).after.cache.length + s.generated ≤
              s.cache.length + (walk m lim cs t).after.generated from by
            obtain ⟨space,count⟩ := ih wf found
            exact ⟨cap ▸ space, by omega⟩)

theorem residual_run_storage (m : Model K) (k : K) (s : Samples) (cap d : Nat) (w : List Scalar) :
    let out := run m (MatchSource.limits cap d s) k w
    out.after.states.length ≤ max 1 cap ∧ out.after.cache.length ≤ out.after.generated ∧
      out.after.generated ≤ MatchSource.residualPolls out ∧ MatchSource.residualPolls out ≤ w.length := by
  have storage := residual_walk_storage (lim := MatchSource.limits cap d s) (w := w)
    (start_good m k) (show keyAt (seed k) (seed k).current = some k from rfl)
  have pollBound := MatchSource.residual_poll_bound m cap d s w (seed k)
  have charges : ∀ r : Report K, r.after.generated ≤ MatchSource.residualPolls r := by
    intro r
    unfold MatchSource.residualPolls
    omega
  exact ⟨storage.1,by simpa [run,seed] using storage.2,charges _,by simpa [run,seed] using pollBound⟩

theorem residual_counter_words (m : Model K) (k : K) (s : Samples) (cap d : Nat) (w : List Scalar)
    (capFits : cap < USize.size) (subjectFits : w.length < USize.size) :
    let out := run m (MatchSource.limits cap d s) k w
    (USize.ofNat out.after.states.length).toNat = out.after.states.length ∧
      (USize.ofNat out.after.generated).toNat = out.after.generated ∧
      (USize.ofNat (MatchSource.residualPolls out)).toNat = MatchSource.residualPolls out := by
  obtain ⟨store,_,charge,polls⟩ := residual_run_storage m k s cap d w
  have seedFits : 1 < USize.size := by
    unfold USize.size
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have bound : max 1 cap < USize.size := max_lt seedFits capFits
  exact ⟨USize.toNat_ofNat_of_lt' (store.trans_lt bound),
    USize.toNat_ofNat_of_lt' ((charge.trans polls).trans_lt subjectFits),
    USize.toNat_ofNat_of_lt' (polls.trans_lt subjectFits)⟩

end RegexRel.MatchRelE3
