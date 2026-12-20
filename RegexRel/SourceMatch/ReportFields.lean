module

public import RegexRel.SourceMatch.Report

/-!
# Accepted report fields

The counters refer to inserts and steps of the timed worker alone. In
particular, replay never increases either counter and a transition refused
at the state limit is still a generated transition. A negative answer
stores the original diagnostic input, even for the empty string.
-/

@[expose] public section
namespace RegexRel.SourceMatch

open MatchRelG3RawNfa (NativeConfig parameters observedRaw resultRecord)
open MatchJSON (Measured)

variable {files : NfaPin.Files} {p : MatchRelA1MirDecode.Lookup} {f : Service}
  {mem : Edges.Memory} {hash : Seen.Hash} {x : MatchRelC3Timed.Invocation} {stride : Nat}
  {r : RustNfaMatch.Report} {out : Timed.Output Seen.Table} {o : MatchRelA4.Observation}

namespace Report

open MatchReport (makeWitness)
open MatchOrient (nfaCode)
open MatchJSON (validationCost)

theorem identity (cfg : NativeConfig) (timing : Measured) (x : MatchRelC3Timed.Invocation)
    (r : RustNfaMatch.Report) :
    let y := resultRecord cfg timing x.graph x.samples x.subject r
    y.cfg = cfg.settings ∧ y.id = MatchReport.ident (nfaCode r.stop) ∧
      y.detail = MatchReport.message (nfaCode r.stop) ∧
      y.counters = ⟨x.graph.states.length, r.position.seen.card, r.transitions⟩ := by
  dsimp only [resultRecord, MatchReport.afterCheck]
  rw [MatchReport.assemble]
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem witness_and_input (cfg : NativeConfig) (timing : Measured) (x : MatchRelC3Timed.Invocation)
    (r : RustNfaMatch.Report) :
    let y := resultRecord cfg timing x.graph x.samples x.subject r
    y.witness = (if y.verdict = .yes then some ⟨x.subject, "in_language", x.subject.length⟩
      else none) ∧ y.input = (if y.verdict = .no then some x.subject else none) := by
  dsimp only [resultRecord]
  obtain ⟨chosen, attached, verdict⟩ :=
    MatchReport.kept (parameters cfg timing x.graph) x.subject (observedRaw x.samples x.subject r)
      timing.validationMs
  rw [chosen, attached, verdict, ← MatchReport.witness_spec]
  unfold observedRaw MatchOrient.nfaRaw MatchOrient.emit MatchReport.chosen
  cases stop : r.stop with
  | decided answer => cases answer <;> exact ⟨rfl, rfl⟩
  | timeout | stateLimit => exact ⟨rfl, rfl⟩

theorem validation_charge (r : RustNfaMatch.Report) (timing : Measured) :
    MatchReport.charge (nfaCode r.stop) timing.validationMs = validationCost timing r.stop := by
  cases stop : r.stop with
  | decided answer => cases answer <;> rfl
  | timeout | stateLimit => rfl

theorem timing_fields (cfg : NativeConfig) (timing : Measured) (x : MatchRelC3Timed.Invocation)
    (r : RustNfaMatch.Report) :
    let y := resultRecord cfg timing x.graph x.samples x.subject r
    y.phases = ⟨timing.parsingMs, timing.buildMs, MatchSource.clock x.samples r.polls,
      0, validationCost timing r.stop⟩ ∧ y.total = MatchJSON.sum y.phases 0 := by
  dsimp only [resultRecord]
  obtain ⟨phases, total⟩ :=
    MatchReport.validated_clock (parameters cfg timing x.graph) x.subject
      (observedRaw x.samples x.subject r) timing.validationMs
  rw [phases, total, MatchReport.assemble, ← validation_charge]
  exact ⟨rfl, rfl⟩

theorem trace_counters (cfg : NativeConfig) (timing : Measured)
    (e : NfaEvidence files f mem hash x stride r out o) :
    let y := resultRecord cfg timing x.graph x.samples x.subject r
    y.counters = ⟨x.graph.states.length, 1 + (out.trace.filterMap Timed.Action.installed).length,
      (out.trace.filterMap Timed.Action.stepped).length⟩ := by
  have seen : r.position.seen.card = out.live.report.visitedStates :=
    congrArg MatchReport.RawResult.visited (worker_raw e).symm
  dsimp only
  rw [(identity cfg timing x r).2.2.2, seen, e.insertions, e.timed.steps, Nat.sub_zero]

theorem worker_fields (cfg : NativeConfig) (timing : Measured)
    (e : NfaEvidence files f mem hash x stride r out o) :
    let y := resultRecord cfg timing x.graph x.samples x.subject r
    let b := out.live.report
    y.counters.visited = b.visitedStates ∧ y.counters.generated = b.generatedTransitions ∧
      y.phases.backend = b.analysisMs ∧ y.phases.extract = b.witnessExtractionMs := by
  dsimp only
  rw [(identity cfg timing x r).2.2.2, (timing_fields cfg timing x r).1]
  have same := (worker_raw e).symm
  exact ⟨congrArg MatchReport.RawResult.visited same, congrArg MatchReport.RawResult.generated same,
    congrArg MatchReport.RawResult.analysis same, congrArg MatchReport.RawResult.extraction same⟩

theorem yes_original (cfg : NativeConfig) (timing : Measured) (x : MatchRelC3Timed.Invocation)
    (r : RustNfaMatch.Report) (h : r.stop = .decided true) :
    let y := resultRecord cfg timing x.graph x.samples x.subject r
    y.id = "match.yes" ∧ y.detail = "input belongs to the language" ∧
      y.witness = some ⟨x.subject, "in_language", x.subject.length⟩ ∧ y.input = none := by
  have status := (MatchRelG3RawNfa.report_status cfg timing x.graph x.samples x.subject r).1.mpr h
  have fields := identity cfg timing x r
  have payload := witness_and_input cfg timing x r
  dsimp only
  rw [fields.2.1, fields.2.2.1, payload.1, payload.2, status, h]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem no_original (cfg : NativeConfig) (timing : Measured) (x : MatchRelC3Timed.Invocation)
    (r : RustNfaMatch.Report) (h : r.stop = .decided false) :
    let y := resultRecord cfg timing x.graph x.samples x.subject r
    y.id = "match.no" ∧ y.detail = "input does not belong to the language" ∧
      y.witness = none ∧ y.input = some x.subject := by
  have status := (MatchRelG3RawNfa.report_status cfg timing x.graph x.samples x.subject r).2.1.mpr h
  have fields := identity cfg timing x r
  have payload := witness_and_input cfg timing x r
  dsimp only
  rw [fields.2.1, fields.2.2.1, payload.1, payload.2, status, h]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem unknown_fields (cfg : NativeConfig) (timing : Measured) (x : MatchRelC3Timed.Invocation)
    (r : RustNfaMatch.Report) (h : r.stop = .timeout ∨ ∃ key, r.stop = .stateLimit key) :
    let y := resultRecord cfg timing x.graph x.samples x.subject r
    y.witness = none ∧ y.input = none ∧ y.phases.validate = 0 ∧
      (y.id = "match.timeout" ↔ r.stop = .timeout) ∧
      (y.id = "match.state_limit" ↔ ∃ key, r.stop = .stateLimit key) := by
  have status := (MatchRelG3RawNfa.report_status cfg timing x.graph x.samples x.subject r).2.2.mpr h
  have payload := witness_and_input cfg timing x r
  dsimp only
  rw [(identity cfg timing x r).2.1, (timing_fields cfg timing x r).1, payload.1, payload.2, status]
  rcases h with h | ⟨key, h⟩ <;> rw [h] <;>
    simp [validationCost, nfaCode, MatchReport.ident]

end Report
end RegexRel.SourceMatch
