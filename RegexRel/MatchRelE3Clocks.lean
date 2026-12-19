module

public import RegexRel.MatchRelE3Profile

@[expose] public section
namespace RegexRel.MatchRelE3

open MatchSource (Samples clock limits millis elapsed nanos timedNfa timedResidual residualPolls SetupClock)

/-- Only the samples actually polled by the trace can affect its result,
including every counter in the worker report. -/
theorem nfa_trace_observations {g slots cap d o w p r}
    (trace : RustNfaMatch.Trace g slots cap d o w p r)
    (other : Nat → Nat) (agree : ∀ i, p.cursor ≤ i → i < r.polls → other i = o i) :
    RustNfaMatch.Trace g slots cap d other w p r := by
  induction trace with
  | finish accepted => exact .finish accepted
  | @timeout p c cs late =>
    exact .timeout (by rw [agree _ le_rfl (by simp [RustNfaMatch.expired])]; exact late)
  | @limit p c cs q timely moved fresh full =>
    exact .limit (by rw [agree _ le_rfl (by simp [RustNfaMatch.atLimit])]; exact timely) moved fresh full
  | @take p c cs q r timely moved room tail ih =>
    have used : p.cursor < r.polls := by
      have lower := (RustNfaMatch.trace_resource_contract tail).2.1
      have counts := (RustNfaMatch.trace_resource_contract tail).2.2.2.2
      cases hs : r.stop <;>
        simp only [hs, RustNfaMatch.advance] at lower counts <;> omega
    have eq := agree _ le_rfl used
    exact .take (eq ▸ timely) moved room
      (ih (fun i atLeast hi => agree i (by change p.cursor + 1 ≤ i at atLeast; omega) hi))

theorem nfa_terminal_observation {g slots cap d s t w r}
    (ran : RustNfaMatch.run g slots cap d (clock s) w = some r)
    (same : ∀ i < r.polls, clock t i = clock s i) :
    timedNfa g slots cap d t w = some (r,clock t r.polls) := by
  obtain ⟨start,h,ranLoop⟩ := Option.bind_eq_some_iff.mp ran
  have trace := (RustNfaMatch.loop_trace ..).mp ranLoop
  have replaced := nfa_trace_observations trace (clock t) (fun i _ hi => same i hi)
  have result : RustNfaMatch.run g slots cap d (clock t) w = some r :=
    Option.bind_eq_some_iff.mpr ⟨start,h,(RustNfaMatch.loop_trace ..).mpr replaced⟩
  exact MatchSource.timed_nfa_exact.mpr ⟨result,rfl⟩

/-- Agreement on the ideal attempted scalars implies equality of complete
residual reports. The terminal read can be supplied independently. -/
theorem residual_walk_observations [DecidableEq K] (m : RustResidualMatch.Model K)
    (cap d : Nat) (a b : Samples) (s : RustResidualMatch.State K) (k : K) (w : List Scalar)
    (good : RustResidualMatch.Good m s)
    (known : RustResidualMatch.keyAt s s.current = some k)
    (same : ∀ i < (MatchRelE2.attempted m k w).length,
      clock b (s.generated + i) = clock a (s.generated + i)) :
    RustResidualMatch.walk m (limits cap d b) w s = RustResidualMatch.walk m (limits cap d a) w s := by
  open RustResidualMatch in
  induction w generalizing s k with
  | nil => rfl
  | cons c cs ih =>
    have here := same 0 (by simp [MatchRelE2.attempted])
    simp only [Nat.add_zero] at here
    by_cases late : d ≤ clock a s.generated
    · simp [walk, limits, here, late]
    cases moved : advance m cap {s with generated := s.generated + 1} c with
    | none => simp [walk, limits, here, late, moved]
    | some t =>
      obtain ⟨wf, found, _, time⟩ := (advances m cap {s with generated := s.generated+1} k c good known).2 t moved
      change t.generated = s.generated + 1 at time
      by_cases dead : m.dead (m.step k c) = true
      · simp [walk, limits, here, late, moved, found, dead]
      · have more : ∀ i < (MatchRelE2.attempted m (m.step k c) cs).length,
            clock b (t.generated + i) = clock a (t.generated + i) := by
          intro i hi
          have bound : 1 + i < (MatchRelE2.attempted m k (c :: cs)).length := by
            simpa [MatchRelE2.attempted, dead, Nat.add_comm 1] using hi
          simpa [time, Nat.add_assoc] using same (1 + i) bound
        simpa [walk, limits, here, late, moved, found, dead] using ih t _ wf found more

theorem residual_terminal_observation [DecidableEq K] (m : RustResidualMatch.Model K)
    (k : K) (cap d : Nat) (a b : Samples) (w : List Scalar)
    (same : ∀ i < (MatchRelE2.attempted m k w).length, clock b i = clock a i) :
    timedResidual m k cap d b w =
      ((timedResidual m k cap d a w).1,clock b (residualPolls (timedResidual m k cap d a w).1)) := by
  have out := residual_walk_observations m cap d a b _ k w (RustResidualMatch.start_good m k) rfl
    (by simpa [RustResidualMatch.seed] using same)
  unfold timedResidual RustResidualMatch.run
  rw [out]

end RegexRel.MatchRelE3
