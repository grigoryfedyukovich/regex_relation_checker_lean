module

public import RegexRel.SourceMatch.ReportTrace

/-!
# What the independent validator checks

Changing the verdict on a decided worker or replaying a subject with
the opposite result reaches the internal error before the final timing
read. The validator checks the decision on the input. The witness value
and its length are protected by construction, not by replay.
-/

@[expose] public section
namespace RegexRel.SourceMatch

open MatchRelG3RawNfa (NativeConfig parameters observedRaw resultRecord)
open MatchJSON (Measured)

variable {files : NfaPin.Files} {p : MatchRelA1MirDecode.Lookup} {f : Service}
  {mem : Edges.Memory} {hash : Seen.Hash} {x : MatchRelC3Timed.Invocation} {stride : Nat}
  {r : RustNfaMatch.Report} {out : Timed.Output Seen.Table} {o : MatchRelA4.Observation}

namespace Report

open MatchRelA4Matches (Methods)
open RustNfaArena (Nfa)
open MatchReport (Record commitCheck)
open MatchRelA4ValidateDecode (Error Plan)
open MatchRelA4ValidateCaptured (captured)
open MatchRelA4ValidateRefine (ofRecord toRecord recordServices record_finish
  checkRecordWithDebug)
open MatchRelG3Diagnostic (debugString)

theorem matched_replay (m : Methods) (timing : Measured) (g : Nfa) (slots : Nat)
    (s : String) (y : Record) (b : Bool)
    (claim : MatchReportValidation.claim (ofRecord y).verdict = some b)
    (played : replay m slots g s = some b) :
    validate m timing g slots s y =
      if (commitCheck y timing.validationMs).total < 2^128
      then some (commitCheck y timing.validationMs, .ok ()) else none := by
  let phase := { y.phases with validate := timing.validationMs }
  have finish : captured.finish (recordServices debugString timing.validationMs) (ofRecord y) 0 =
      if MatchJSON.sum phase 0 < 2^128 then
        some ((ofRecord y).finishUpdate "in_language" timing.validationMs (MatchJSON.sum phase 0),
          .ok ())
      else none := by
    by_cases fits : MatchJSON.sum phase 0 < 2^128
    · rw [ite_eq_left fits]
      have bounded : timing.validationMs < 2^128 := by
        unfold phase MatchJSON.sum at fits
        dsimp only at fits
        omega
      exact MatchRelA4ValidateDecode.finish_success captured _ _ _ _ _ rfl bounded
        (show MatchRelA4ReportLeaves.refreshTotal phase 0 y.total = some (MatchJSON.sum phase 0) by
          rw [MatchRelA4ReportLeaves.refresh_total_exact, ite_eq_left fits])
    · rw [ite_eq_right fits]
      unfold Plan.finish
      simp only [recordServices, Option.bind_eq_bind, Option.bind_some]
      split
      · have overflow : MatchRelA4ReportLeaves.refreshTotal phase 0 y.total = none := by
          rw [MatchRelA4ReportLeaves.refresh_total_exact, ite_eq_right fits]
        change (MatchRelA4ReportLeaves.refreshTotal phase 0 y.total).bind _ = _
        rw [overflow]
        rfl
      · rfl
  rw [validate, checkRecordWithDebug, MatchRelA4ValidateRefine.captured_refines, claim]
  simp only [show (recordServices debugString timing.validationMs).now = some 0 from rfl,
    Option.bind_some, played, ↓reduceIte, finish]
  change _ = if MatchJSON.sum phase 0 < 2^128 then _ else _
  split
  · exact congrArg (fun record => some (record, Except.ok ())) (record_finish y timing.validationMs)
  · rfl

def verdict (answer : Bool) : MatchCLI.Status := if answer then .yes else .no

theorem draft_claim (cfg : NativeConfig) (timing : Measured)
    (x : MatchRelC3Timed.Invocation) (r : RustNfaMatch.Report) (b : Bool)
    (decided : r.stop = .decided b) :
    let y := MatchReport.fromOutcome (parameters cfg timing x.graph) x.subject
      (observedRaw x.samples x.subject r)
    MatchReportValidation.claim (ofRecord y).verdict = some b := by
  dsimp only
  rw [MatchReport.assemble]
  change MatchReportValidation.claim (MatchRelA4ValidateRefine.toVerdict
    (MatchReport.verdictOf (MatchOrient.nfaCode r.stop))) = _
  rw [decided]
  cases b <;> rfl

theorem forged_answer (pin : NfaPin.load files = some p)
    (timing : Measured) (record : Record)
    (e : NfaEvidence files f mem hash x stride r out o) (b : Bool)
    (decided : r.stop = .decided b) :
    let forged := { record with verdict := verdict (!b) }
    validate (Edges.methods f mem) timing x.graph x.slots x.subject forged =
      some (forged, .error (mismatchError x.subject (!b) b)) := by
  have played := (replay_exact pin e).trans (congrArg some (e.agrees b decided))
  apply reject_mismatch _ _ _ _ _ _ _ _ _ played
  · cases b <;> decide
  · cases b <;> rfl

theorem changed_subject (cfg : NativeConfig) (timing : Measured) (width : PhasesFit timing)
    (e : NfaEvidence files f mem hash x stride r out o)
    (b : Bool) (decided : r.stop = .decided b) (other : String)
    (changed : replay (Edges.methods f mem) x.slots x.graph other = some (!b)) :
    run (Edges.methods f mem) cfg timing x.graph x.slots other out.live.report =
      some (MatchReport.fromOutcome (parameters cfg timing x.graph) other
        (observedRaw x.samples x.subject r), .error (mismatchError other b (!b))) := by
  rw [run, draft_checked]
  have room := (MatchRelG3RawNfa.base_le_checked ..).trans_lt (total_fits cfg timing width e)
  rw [MatchReport.assemble, ← worker_raw e] at room
  change timing.parsingMs + timing.buildMs + out.live.report.analysisMs +
    out.live.report.witnessExtractionMs < 2^128 at room
  rw [ite_eq_left room, worker_raw e, Option.bind_some]
  apply reject_mismatch _ _ _ _ _ _ _ _ _ changed
  · cases b <;> decide
  · rw [MatchReport.assemble]
    change MatchReportValidation.claim (MatchRelA4ValidateRefine.toVerdict
      (MatchReport.verdictOf (MatchOrient.nfaCode r.stop))) = _
    rw [decided]
    cases b <;> rfl

theorem changed_replay (cfg : NativeConfig) (timing : Measured) (width : PhasesFit timing)
    (e : NfaEvidence files f mem hash x stride r out o)
    (b : Bool) (decided : r.stop = .decided b) (other : String)
    (changed : replay (Edges.methods f mem) x.slots x.graph other = some (!b)) :
    (draft cfg timing x.graph x.subject out.live.report).bind
        (validate (Edges.methods f mem) timing x.graph x.slots other) =
      some (MatchReport.fromOutcome (parameters cfg timing x.graph) x.subject
        (observedRaw x.samples x.subject r), .error (mismatchError other b (!b))) := by
  rw [draft_exact cfg timing width e, Option.bind_some]
  exact reject_mismatch _ _ _ _ _ _ _ _ (draft_claim cfg timing x r b decided)
    changed (by cases b <;> decide)

end Report
end RegexRel.SourceMatch
