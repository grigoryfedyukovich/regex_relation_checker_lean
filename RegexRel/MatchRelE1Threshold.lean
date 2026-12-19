module

public import RegexRel.MatchRelE1Refusal
public import RegexRel.MatchExactAdmission
public import RegexRel.MatchSource

@[expose] public section
namespace RegexRel.MatchRelE1

open RustNfaArena RustNfaMatch
open RustPublicParsedMatch (sourceWord)
open MatchSource (Samples clock asNanos)
open MatchPolledLoop (backend)

theorem run_first_excess {g slots start w keys cap deadline clock} (positive : 0 < cap)
    (initialKey : RustNfaStep.startSubset g slots = some start)
    (path : Route g slots start w keys) (exceeds : cap < keys.toFinset.card)
    (timely : ∀ i < w.length, clock i < deadline) :
    ∃ n < w.length, ∃ report refused,
      run g slots cap deadline clock w = some report ∧
      report.stop = .stateLimit refused ∧ keys[n + 1]? = some refused ∧
      report.position.seen = (keys.take (n + 1)).toFinset ∧
      report.position.seen.card = cap ∧ refused ∉ report.position.seen ∧
      report.polls = n + 1 ∧ report.transitions = n + 1 := by
  obtain ⟨n, active, fit, _, excess⟩ := first_excess path positive exceeds
  have initialSeen (i : Nat) :
      (initial start).seen ∪ (keys.take (i + 1)).toFinset = (keys.take (i + 1)).toFinset := by
    exact Finset.union_eq_right.mpr (by
      simpa [initial] using route_starts (route_take path i))
  obtain ⟨report,refused,ran,stop,key,seen,card,absent,polls,trans⟩ :=
    loop_prefix_limit n (p := initial start) path (by simp [initial]) active
      (by intro j h; rw [initialSeen]; exact fit j h)
      (by change cap < ((initial start).seen ∪ (keys.take (n + 1 + 1)).toFinset).card
          rw [initialSeen, excess]; omega)
      (by intro j h; simpa [initial] using timely j (by omega))
  refine ⟨n,active,report,refused,?_,stop,key,seen.trans (initialSeen _),card,absent,?_,?_⟩
  · simp [run,initialKey,ran]
  · simpa [initial] using polls
  · rw [trans]; simpa [initial] using polls

theorem poll_timely_iff_absolute (s : Samples) (d i : Nat) :
    clock s i < d ↔ s.stamps i < s.start + asNanos d := by
  simpa only [Nat.not_le, MatchSource.clock, MatchSource.nanos, asNanos] using
    not_congr (MatchSource.absolute_poll s.start (s.stamps i) d (s.afterStart i))

/-- Timeout has priority even if the current scalar would require a fresh
key and the installed set is already full. -/
theorem timeout_at_conflict {g slots cap d w p c next} (s : Samples)
    (late : s.start + asNanos d ≤ s.stamps p.cursor)
    (_wouldMove : RustNfaStep.step g slots p.subset c = some next)
    (_fresh : next ∉ p.seen) (_full : cap ≤ p.seen.card) :
    loop g slots cap d (clock s) (c :: w) p = some (expired p) := by
  have cutoff := (MatchSource.absolute_poll s.start (s.stamps p.cursor) d (s.afterStart p.cursor)).mpr
  have clockLate : d ≤ clock s p.cursor := cutoff late
  exact (loop_trace ..).mpr (.timeout clockLate)

/-- Positive caps are compared directly to the number of distinct keys, and
the threshold applies precisely to the original pre-transition timestamps. -/
theorem positive_cap_exact {rs g slots cap d s start keys}
    (samples : Samples) (wf : NfaWF rs g) (room : g.states.length ≤ slots)
    (positive : 0 < cap)
    (first : RustNfaStep.startSubset g slots = some start)
    (route : Route g slots start (sourceWord s) keys) :
    (∃ r b, backend g slots cap d (clock samples) s = some r ∧ r.stop = .decided b) ↔
    keys.toFinset.card ≤ cap ∧
      (∀ i < s.length, samples.stamps i < samples.start + asNanos d) := by
  rw [MatchExactAdmission.exact_completion wf room first route, max_eq_right (by omega : 1 ≤ cap)]
  simp only [poll_timely_iff_absolute]

theorem empty_subject_decides {rs g slots cap d start} (samples : Samples)
    (wf : NfaWF rs g) (room : g.states.length ≤ slots)
    (first : RustNfaStep.startSubset g slots = some start) :
    ∃ r b, backend g slots cap d (clock samples) "" = some r ∧ r.stop = .decided b ∧
      r.position.seen = {start} ∧ r.polls = 0 ∧ r.transitions = 0 := by
  obtain ⟨r,b,ran,dec⟩ := (MatchExactAdmission.exact_completion
    (s := "") (d := d) (clock := clock samples) (cap := cap)
    wf room first (.done start)).mpr (by simp)
  have ranLoop := ran
  rw [MatchPolledLoop.backend_eq, run, first] at ranLoop
  change (RustNfaSubset.accepting g start).map (finish (initial start)) = some r at ranLoop
  obtain ⟨answer, _, rfl⟩ := Option.map_eq_some_iff.mp ranLoop
  exact ⟨_, b, ran, dec, rfl, rfl, rfl⟩

end RegexRel.MatchRelE1
