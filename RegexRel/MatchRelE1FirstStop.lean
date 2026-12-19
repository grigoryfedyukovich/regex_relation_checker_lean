module

public import RegexRel.MatchRelE1OrientedProfile
public import RegexRel.AnalysisFirstStop

@[expose] public section
namespace RegexRel.MatchRelE1

open RustNfaMatch
open AnalysisFirstStop (Earliest first tests next)
open AnalysisAttempt (Outcome)

def stopOutcome : Stop → Outcome
  | .decided _ => .proceed
  | .timeout => .timedOut
  | .stateLimit _ => .atCapacity

/-- The ideal route supplies counterfactual successors independently of the
worker. Its first-stop calculation matches the worker at the exact cursor,
including collisions between timeout and capacity. -/
theorem trace_first_stop {g slots cap d clock w p r keys}
    (trace : Trace g slots cap d clock w p r)
    (path : Route g slots p.subset w keys) :
    first cap d p.cursor (tests clock p.cursor p.seen (keys.drop 1)) =
      (r.position.cursor, stopOutcome r.stop) := by
  induction trace generalizing keys with
  | finish =>
    cases path
    rfl
  | timeout late =>
    cases path with
    | @next _ k _ _ tail moved rest =>
      cases rest <;> simp [first, tests, expired, stopOutcome, late]
  | limit timely moved fresh full =>
    cases path with
    | @next _ k _ _ tail pathStep rest =>
      have same := Option.some.inj (pathStep.symm.trans moved)
      subst k
      cases rest <;>
        simp [first, tests, atLimit, stopOutcome, Nat.not_le_of_gt timely, fresh, full]
  | @take p c rest q r timely moved room traceTail ih =>
    cases path with
    | @next _ k _ _ tail pathStep pathTail =>
      have same := Option.some.inj (pathStep.symm.trans moved)
      subst k
      have good : AnalysisFirstStop.Good cap d ⟨clock p.cursor,p.seen.card,decide (q ∈ p.seen)⟩ := by
        exact ⟨timely,room.imp decide_eq_true (fun h => h)⟩
      have tailShape : tail = q :: tail.drop 1 := by cases pathTail <;> rfl
      have drop : (p.subset :: tail).drop 1 = q :: tail.drop 1 := tailShape
      rw [drop, tests, next good]
      exact ih pathTail

theorem run_earliest_stop {g slots cap d clock w r start keys}
    (ran : run g slots cap d clock w = some r)
    (seed : RustNfaStep.startSubset g slots = some start)
    (path : Route g slots start w keys) :
    Earliest cap d 0 (tests clock 0 (initial start).seen (keys.drop 1))
      r.position.cursor (stopOutcome r.stop) := by
  simp only [run,seed,Option.bind_eq_bind,Option.bind_some] at ran
  exact (AnalysisFirstStop.first_iff ..).mp (trace_first_stop ((loop_trace ..).mp ran) path)

end RegexRel.MatchRelE1
