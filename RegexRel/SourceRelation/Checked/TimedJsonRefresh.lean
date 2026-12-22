module

public import RegexRel.SourceRelation.Checked.AuxRoute
public import RegexRel.SourceMatch.Trust.Timings

/-! The timed JSON branch stores its measured rendering duration in
Report.statistics.timings and refreshes the total in the live record. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.TimedJsonDraft

open SourceMatch
open MatchRelA4ReportLeaves (runTiming pinnedTiming timingFields)

def refreshReport (fields : AuxRoute.ReportFields) (ms : Nat) : Option AuxRoute.ReportFields := do
  let newTimes ← runTiming pinnedTiming (fields.baseTimings.set 5 ms)
  return { fields with baseTimings := newTimes }

theorem refresh_report (fields : AuxRoute.ReportFields) (phases : MatchJSON.Phases) (ms old : Nat)
    (typed : fields.baseTimings = timingFields phases 0 old) (fits : MatchJSON.Fits128 phases ms) :
    refreshReport fields ms = some { fields with baseTimings := timingFields phases ms (MatchJSON.sum phases ms) } := by
  have aligned : (timingFields phases 0 old).set 5 ms = timingFields phases ms old := rfl
  unfold refreshReport
  rw [typed,aligned,MatchRelA4ReportLeaves.refresh_total_fields_exact,ite_eq_left (show MatchJSON.sum phases ms < 2^128 from fits)]
  rfl

theorem refresh_overflow (fields : AuxRoute.ReportFields) (phases : MatchJSON.Phases) (ms old : Nat)
    (typed : fields.baseTimings = timingFields phases 0 old)
    (overflow : 2^128 ≤ MatchJSON.sum phases ms) :
    refreshReport fields ms = none := by
  have aligned : (timingFields phases 0 old).set 5 ms = timingFields phases ms old := rfl
  unfold refreshReport
  rw [typed,aligned,MatchRelA4ReportLeaves.refresh_total_fields_exact,
    ite_eq_right (Nat.not_lt.mpr overflow)]
  rfl

/-- The same refresh expressed using the separately decoded MIR
certificate, including its read slots and checked arithmetic. -/
def certifiedRefresh {rows : List String} (cert : Trust.TimingCertificate rows)
    (fields : AuxRoute.ReportFields) (ms : Nat) : Option AuxRoute.ReportFields := do
  let renderTimes := fields.baseTimings.set 5 ms
  let newTimes ← cert.program.refresh (fun i => renderTimes[i]?.getD 0)
  return {fields with baseTimings := (List.range 7).map newTimes}

theorem certified_refresh_same {rows : List String} (cert : Trust.TimingCertificate rows)
    (fields : AuxRoute.ReportFields) (phases : MatchJSON.Phases) (ms old : Nat)
    (typed : fields.baseTimings = timingFields phases 0 old) :
    certifiedRefresh cert fields ms = refreshReport fields ms := by
  have slots : (fields.baseTimings.set 5 ms) = timingFields phases ms old := by
    rw [typed]
    rfl
  unfold certifiedRefresh
  simp only [Bind.bind, slots, Trust.certified_refresh_total]
  by_cases fits : MatchJSON.sum phases ms < 2^128
  · rw [refresh_report fields phases ms old typed fits]
    change (if MatchJSON.sum phases ms < 2^128 then some _ else none).bind _ = _
    rw [ite_eq_left (show MatchJSON.sum phases ms < 2^128 from fits)]
    rfl
  · rw [refresh_overflow fields phases ms old typed (Nat.le_of_not_gt fits)]
    change (if MatchJSON.sum phases ms < 2^128 then some _ else none).bind _ = _
    rw [ite_eq_right fits]
    rfl

end RegexRel.SourceRelation.Checked.TimedJsonDraft
