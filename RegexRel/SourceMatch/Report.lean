module

public import RegexRel.SourceMatch.ReportBody

/-!
# Transfer of the timed source run through report construction and validation

The actual worker output is passed to the captured report code. The
independent check calls the same byte-driven replay as the M7 entry.
No agreement of the two results, replay success or checked arithmetic
is required as a separate premise.
-/

@[expose] public section
namespace RegexRel.SourceMatch

open MatchRelG3RawNfa (NativeConfig parameters observedRaw resultRecord)
open MatchJSON (Measured)

variable {files : NfaPin.Files} {p : MatchRelA1MirDecode.Lookup} {f : Service}
  {mem : Edges.Memory} {hash : Seen.Hash} {x : MatchRelC3Timed.Invocation} {stride : Nat}
  {r : RustNfaMatch.Report} {out : Timed.Output Seen.Table} {o : MatchRelA4.Observation}

namespace Report

theorem worker_raw (e : NfaEvidence files f mem hash x stride r out o) :
    out.live.report.raw = observedRaw x.samples x.subject r := by
  rw [e.timed.observations.1, MatchRelC3Timed.project_raw]
  rfl

theorem worker_ms (e : NfaEvidence files f mem hash x stride r out o) :
    MatchSource.clock x.samples r.polls < 2^64 * 1000 := by
  obtain ⟨tape, agrees, _⟩ := e.tape
  have bound := tape.duration
  unfold MatchSource.clock MatchSource.millis MatchSource.nanos MatchSource.elapsed
  rw [agrees.1, agrees.2.2]
  omega

theorem total_fits (cfg : NativeConfig) (timing : Measured) (width : PhasesFit timing)
    (e : NfaEvidence files f mem hash x stride r out o) :
    (resultRecord cfg timing x.graph x.samples x.subject r).total < 2^128 := by
  rw [resultRecord, (MatchReport.validated_clock ..).2, MatchReport.assemble]
  change timing.parsingMs + timing.buildMs + MatchSource.clock x.samples r.polls + 0 +
    MatchReport.charge _ timing.validationMs < 2^128
  rcases width with ⟨parsing, build, validation⟩
  have elapsed := worker_ms e
  unfold MatchReport.charge
  split <;> omega

theorem draft_exact (cfg : NativeConfig) (timing : Measured) (width : PhasesFit timing)
    (e : NfaEvidence files f mem hash x stride r out o) :
    draft cfg timing x.graph x.subject out.live.report =
      some (MatchReport.fromOutcome (parameters cfg timing x.graph) x.subject
        (observedRaw x.samples x.subject r)) := by
  rw [draft_checked]
  have room := (MatchRelG3RawNfa.base_le_checked ..).trans_lt (total_fits cfg timing width e)
  rw [MatchReport.assemble, ← worker_raw e] at room
  change timing.parsingMs + timing.buildMs + out.live.report.analysisMs +
    out.live.report.witnessExtractionMs < 2^128 at room
  rw [ite_eq_left room, worker_raw e]

theorem replay_exact (pin : NfaPin.load files = some p)
    (e : NfaEvidence files f mem hash x stride r out o) :
    replay (Edges.methods f mem) x.slots x.graph x.subject = some o.exit.bit := by
  have played := e.validation
  simp only [NfaPin.validate, NfaPin.link, pin, Option.map_some, Option.bind_some] at played
  rw [replay, played]
  rfl

theorem agrees (e : NfaEvidence files f mem hash x stride r out o) :
    MatchReport.agrees (observedRaw x.samples x.subject r).code o.exit.bit := by
  intro answer claim
  exact e.agrees answer ((MatchOrient.nfa_claim r.stop answer).mp claim)

theorem validate_exact (pin : NfaPin.load files = some p)
    (cfg : NativeConfig) (timing : Measured) (width : PhasesFit timing)
    (e : NfaEvidence files f mem hash x stride r out o) :
    validate (Edges.methods f mem) timing x.graph x.slots x.subject
        (MatchReport.fromOutcome (parameters cfg timing x.graph) x.subject
          (observedRaw x.samples x.subject r)) =
      some (resultRecord cfg timing x.graph x.samples x.subject r, .ok ()) :=
  MatchRelA4ValidateRefine.checkRecordWithDebug_success MatchRelG3Diagnostic.debugString
    (replay (Edges.methods f mem) x.slots) timing.validationMs (parameters cfg timing x.graph)
    x.subject (observedRaw x.samples x.subject r) x.graph o.exit.bit
    (replay_exact pin e) (agrees e) (total_fits cfg timing width e)

end Report

theorem source_report_validation (pin : NfaPin.load files = some p)
    (cfg : NativeConfig) (timing : Measured) (width : Report.PhasesFit timing)
    (e : NfaEvidence files f mem hash x stride r out o) :
    Report.run (Edges.methods f mem) cfg timing x.graph x.slots x.subject out.live.report =
      some (resultRecord cfg timing x.graph x.samples x.subject r, .ok ()) := by
  rw [Report.run, Report.draft_exact cfg timing width e, Option.bind_some]
  exact Report.validate_exact pin cfg timing width e

end RegexRel.SourceMatch
