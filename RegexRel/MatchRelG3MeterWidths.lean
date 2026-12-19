module

public import RegexRel.MatchRelG2MeteredReport
public import RegexRel.MatchRelE3WorkerStorage

@[expose] public section
namespace RegexRel.MatchRelG3MeterWidths

open MatchSource (Samples clock limits millis)
open MatchOrient (Mode send orient receive nfaRaw residualRaw)
open RustNfaArena
open RustPublicParsedMatch (sourceWord)
open RustResidualMatch (brzozowski antimirov)
open RustResidualAlgebra (Reg)
open MatchRelG2MeteredReport (Meter)

def WordCounters (raw : MatchReport.RawResult) : Prop :=
  (USize.ofNat raw.visited).toNat = raw.visited ∧ (USize.ofNat raw.generated).toNat = raw.generated

/-- Every actual oriented worker return preserves the counts under target
word conversion when the positive cap and original scalar length fit.
The NFA proof applies to the selected reversed graph as well. -/
theorem invocation_counter_words {rs g e impl mode subject samples cap d ms raw}
    (wf : NfaWF rs g) (ran : MatchArena.invoke rs g e impl mode (limits cap d samples) subject ms = some raw)
    (positive : 0 < cap) (capFits : cap < USize.size) (subjectFits : subject.length < USize.size) :
    WordCounters raw := by
  have inputFits : (sourceWord (send mode subject)).length < USize.size := by
    rw [MatchOrient.send_length]
    exact subjectFits
  cases impl with
  | nfa =>
    have graphWf : NfaWF rs (MatchArena.routedGraph g mode) := by
      cases mode with
      | auto | forward => exact wf
      | reversed => exact MatchArena.mirror_wf wf
    obtain ⟨r,walk,eq⟩ := Option.map_eq_some_iff.mp ran
    have bounds := MatchRelE3.nfa_counter_words graphWf graphWf.stateSlots walk positive capFits inputFits
    rw [← eq, MatchOrient.receive_payload]
    exact ⟨bounds.1,bounds.2.2⟩
  | derivative =>
    have bounds := MatchRelE3.residual_counter_words brzozowski
      (Reg.fromExpr (orient mode e)) samples cap d (sourceWord (send mode subject)) capFits inputFits
    rw [← Option.some.inj ran, MatchOrient.receive_payload]
    exact ⟨bounds.1,bounds.2.1⟩
  | antimirov =>
    have bounds := MatchRelE3.residual_counter_words antimirov
      (RustAntimirovSearch.sourceForm (orient mode e)) samples cap d
      (sourceWord (send mode subject)) capFits inputFits
    rw [← Option.some.inj ran, MatchOrient.receive_payload]
    exact ⟨bounds.1,bounds.2.1⟩

/-- The largest normalized standard-library duration has u64 whole
seconds and a nanosecond field below one second. -/
def DurationReading (nanos : Nat) : Prop := nanos < 2^64 * 1000000000

theorem millis_fits74 {nanos : Nat} (fits : DurationReading nanos) : millis nanos < 2^74 := by
  unfold DurationReading at fits
  unfold millis
  omega

theorem phase_sum_fits (phases : MatchJSON.Phases) (render : Nat)
    (parse : phases.parse < 2^74) (build : phases.build < 2^74) (worker : phases.backend < 2^74)
    (extract : phases.extract < 2^74) (validate : phases.validate < 2^74) (rendered : render < 2^74) :
    MatchJSON.sum phases render < 2^128 := by
  unfold MatchJSON.sum
  omega

/-- A duration-shaped bound on each reading suffices for the u128 total.
This derives the publication guard from individual measurements before
report summation. -/
theorem measured_document_width {raw : MatchReport.RawResult} {meter : Meter}
    (metered : meter.Matches raw)
    (backend : RegexConfig.Backend) (mode : Mode) (q : MatchCLI.Request) (g : Nfa)
    (decision : MatchJSON.Decision) {parse build elapsed validate render : Nat}
    (parseFits : DurationReading parse) (buildFits : DurationReading build)
    (workerFits : DurationReading elapsed) (validateFits : DurationReading validate)
    (renderFits : DurationReading render) (workerMs : meter.elapsedMs = millis elapsed) :
    let m := MatchRelG2MeteredReport.domainMeasurements parse build validate render
    let doc := MatchReport.normalized (MatchOrient.parameters q g m) raw
      m.validationMs m.renderingMs decision
    MatchCLI.FitsTime (.result (.normal doc)) ∧
      (MatchRelE3.reportTime128 doc.pre.phases doc.renderingMs).toNat =
        MatchCLI.elapsed (.result (.normal doc)) := by
  have validationWidth : MatchReport.charge raw.code (millis validate) < 2^74 := by
    unfold MatchReport.charge
    split
    · exact millis_fits74 validateFits
    · decide
  let m := MatchRelG2MeteredReport.domainMeasurements parse build validate render
  let doc := MatchReport.normalized (MatchOrient.parameters q g m) raw
      m.validationMs m.renderingMs decision
  have metrics := MatchRelG2MeteredReport.observed_worker_meter metered backend mode q g m
  have fields := MatchRelG2MeteredReport.normalized_worker_meter metered backend mode q g m decision
  have actual : doc.pre.phases = ⟨millis parse,millis build,millis elapsed,0,
      MatchReport.charge raw.code (millis validate)⟩ := by
    rw [fields.2.1, metrics.2.2.2.1, workerMs]
    rfl
  have bounds : MatchJSON.sum doc.pre.phases doc.renderingMs < 2^128 := by
    apply phase_sum_fits <;> (try rw [actual])
    · exact millis_fits74 parseFits
    · exact millis_fits74 buildFits
    · exact millis_fits74 workerFits
    · change 0 < 2^74; decide
    · exact validationWidth
    · exact millis_fits74 renderFits
  exact ⟨bounds,(MatchRelE3.report_time_exact _ _).mpr bounds⟩

end RegexRel.MatchRelG3MeterWidths
