module

public import RegexRel.MatchRelG3Pipeline

@[expose] public section
namespace RegexRel.MatchRelG3CheckedTime

open MatchReport (Parameters RawResult afterCheck fromOutcome)
open MatchRelA4ValidateRefine
open MatchRelA4ValidateDecode (Matches Plan)
open MatchRelA4ValidateCaptured (captured)
open RustNfaArena (Nfa)

/-- A completed base report can overflow when the validation time is added.
On a claimed verdict, this rejects either an impossible elapsed sample or
an overflowing sum, conditional on matching original-graph replay. -/
theorem validation_overflow (replay : Matches) (v : Nat) (p : Parameters) (s : String)
    (r : RawResult) (g : Nfa) (actual : Bool) (observed : replay g s = some actual)
    (agreed : MatchReport.agrees r.code actual) (base : (fromOutcome p s r).total < 2^128)
    (over : ¬ (afterCheck p s r v).total < 2^128) :
    checkRecord replay v (fromOutcome p s r) g s = none := by
  let x := fromOutcome p s r
  have claim : MatchReport.claim r.code = some actual := by
    cases eq : MatchReport.claim r.code with
    | none =>
      simp only [afterCheck, eq, Option.isSome_none, Bool.false_eq_true, ite_false] at over
      exact False.elim (over base)
    | some b => exact congrArg some (agreed b eq).symm
  have active : MatchReportValidation.claim (ofRecord x).verdict = some actual := by
    rw [← claim]
    dsimp only [x]
    rw [MatchReport.assemble]
    cases code : r.code <;>
      simp [ofRecord, MatchReport.baseReport, MatchReport.verdictOf, toVerdict,
        MatchReportValidation.claim, MatchReport.claim, code]
  have failed : ¬ MatchJSON.sum {x.phases with validate := v} 0 < 2^128 := by
    rw [afterCheck, claim] at over
    exact over
  have stamp : (recordServices reprStr v).now = some 0 := rfl
  have elapsed : (recordServices reprStr v).elapsedMillis 0 = some v := rfl
  have refresh : (recordServices reprStr v).refreshTotal
      { (ofRecord x).timings.phases with validate := v }
      (ofRecord x).timings.renderingMs (ofRecord x).timings.totalMs = none := by
    change MatchRelA4ReportLeaves.refreshTotal {x.phases with validate := v} 0 x.total = _
    rw [MatchRelA4ReportLeaves.refresh_total_exact, ite_eq_right failed]
  dsimp only [x] at refresh
  unfold checkRecord checkRecordWithDebug
  rw [captured_refines,active]
  simp only [stamp, Option.bind_some, observed, ↓reduceIte, Plan.finish, elapsed,
    Option.bind_eq_bind, refresh, Option.bind_none]
  split <;> rfl

theorem validation_width (replay : Matches) (v : Nat) (p : Parameters) (s : String)
    (r : RawResult) (g : Nfa) (actual : Bool) (observed : replay g s = some actual)
    (agreed : MatchReport.agrees r.code actual) (base : (fromOutcome p s r).total < 2^128) :
    checkRecord replay v (fromOutcome p s r) g s =
      if (afterCheck p s r v).total < 2^128 then some (afterCheck p s r v, .ok ()) else none := by
  split
  next h => exact checkRecord_success _ _ _ _ _ _ _ observed agreed h
  next h => exact validation_overflow _ _ _ _ _ _ _ observed agreed base h

end RegexRel.MatchRelG3CheckedTime
