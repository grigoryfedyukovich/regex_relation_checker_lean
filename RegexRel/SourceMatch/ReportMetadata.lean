module

public import RegexRel.SourceMatch.ReportFields
public import RegexRel.MatchRelA4Assumptions

/-!
# Fields of the full Rust base constructor before projection

At the call inside the dispatcher the diagnostic has no input. The
dispatcher subsequently attaches one exactly in the negative branch.
The assumptions vector is the output of the pinned assumptions body.
-/

@[expose] public section
namespace RegexRel.SourceMatch

open MatchRelG3RawNfa (NativeConfig parameters observedRaw resultRecord)
open MatchJSON (Measured)

variable {files : NfaPin.Files} {p : MatchRelA1MirDecode.Lookup} {f : Service}
  {mem : Edges.Memory} {hash : Seen.Hash} {x : MatchRelC3Timed.Invocation} {stride : Nat}
  {r : RustNfaMatch.Report} {out : Timed.Output Seen.Table} {o : MatchRelA4.Observation}

namespace Report

open MatchRelA4BaseReport (invocationRuntime pinnedBase runBase expectedReport Value
  runAssumptions pinnedAssumptions)
open MatchRelA4MatchReport (arguments modelCalls modelBase capturedReport)
open MatchRelA4ReportLeaves (timingFields)
open MatchRelG3ApiEntry (defaultBackend)
open MatchRelC3Timed (BackendResult)
open RustNfaArena (Nfa)

def baseArgs (cfg : NativeConfig) (timing : Measured) (g : Nfa) (b : BackendResult) :=
  arguments capturedReport modelCalls g b.raw cfg.settings timing.parsingMs timing.buildMs defaultBackend

theorem base_witness (cfg : NativeConfig) (timing : Measured) (g : Nfa) (b : BackendResult) :
    MatchRelA4MatchReport.executeWitness capturedReport b.raw =
      some (baseArgs cfg timing g b).witness :=
  MatchRelA4MatchReport.executeWitness_matches_arguments _ _ _ _ _ _ _

theorem base_diagnostic (cfg : NativeConfig) (timing : Measured) (g : Nfa) (b : BackendResult) :
    let a := baseArgs cfg timing g b
    a.verdict = MatchReport.verdictOf b.raw.code ∧
      a.id = MatchReport.ident b.raw.code ∧ a.message = MatchReport.message b.raw.code ∧
      a.witness = MatchReport.chosen b.raw := by
  rcases b with ⟨status, _, _, _, _, _, _⟩
  cases status <;> exact ⟨rfl, rfl, rfl, rfl⟩

def baseRow (cfg : NativeConfig) (timing : Measured) (g : Nfa) (b : BackendResult) : Value :=
  let a := baseArgs cfg timing g b
  .row [.text "1", .text "0.1.2",
    .row [.text "in_process_automata", .text "0.1.2", .text "forward", .absent],
    .query .match, .status a.verdict, .witness a.witness,
    .row [.text a.id, .text a.message, .absent, .absent,
      .strings (runAssumptions pinnedAssumptions cfg.settings)],
    .row [.number g.states.length, .rightStates none, .number b.visitedStates,
      .number b.generatedTransitions, .number cfg.cap.toNat, .number cfg.deadline.toNat,
      .flag cfg.settings.ascii,
      .row [.number timing.parsingMs, .number timing.buildMs, .number b.analysisMs,
        .number b.witnessExtractionMs, .number 0, .number 0,
        .number (timing.parsingMs + timing.buildMs + b.analysisMs + b.witnessExtractionMs)]],
    .row [.text "full_string", .text "shortest_codepoint_length_then_lowest_scalar_value",
      .text "ascii_defined", .flag cfg.dot, .flag false]]

theorem base_metadata (cfg : NativeConfig) (timing : Measured) (g : Nfa) (b : BackendResult) :
    let a := baseArgs cfg timing g b
    let svc := invocationRuntime cfg.settings .automata .forward
    expectedReport svc a (timingFields (modelBase a).phases 0 (modelBase a).total) =
      baseRow cfg timing g b := by
  unfold baseRow
  rw [MatchRelA4BaseReport.pinned_assumptions_exact]
  rfl

theorem base_executes (cfg : NativeConfig) (timing : Measured) (width : PhasesFit timing)
    (e : NfaEvidence files f mem hash x stride r out o) :
    runBase pinnedBase (invocationRuntime cfg.settings .automata .forward)
        (baseArgs cfg timing x.graph out.live.report) =
      some (baseRow cfg timing x.graph out.live.report) := by
  have room := (MatchRelG3RawNfa.base_le_checked ..).trans_lt (total_fits cfg timing width e)
  rw [MatchReport.assemble, ← worker_raw e] at room
  change (modelBase (baseArgs cfg timing x.graph out.live.report)).total < 2^128 at room
  rw [MatchRelA4BaseReport.base_report_exact, ite_eq_left room, base_metadata]

theorem report_widths (cfg : NativeConfig) (timing : Measured) (width : PhasesFit timing)
    (e : NfaEvidence files f mem hash x stride r out o) :
    let y := resultRecord cfg timing x.graph x.samples x.subject r
    (UInt64.ofNat y.counters.left).toNat = y.counters.left ∧
      (UInt64.ofNat y.counters.visited).toNat = y.counters.visited ∧
      (UInt64.ofNat y.counters.generated).toNat = y.counters.generated ∧
      (BitVec.ofNat 128 y.total).toNat = y.total := by
  dsimp only
  have fields := worker_fields cfg timing e
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(identity cfg timing x r).2.2.2, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt e.storage.stateWord
  · rw [fields.1, e.services.visited]
    exact congrArg MatchReport.RawResult.visited (worker_raw e).symm
  · rw [fields.2.1, e.services.generated]
    exact congrArg MatchReport.RawResult.generated (worker_raw e).symm
  · rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (total_fits cfg timing width e)

theorem witness_width (e : NfaEvidence files f mem hash x stride r out o) :
    (UInt64.ofNat (MatchReport.makeWitness x.subject).codepoints).toNat = x.subject.length := by
  have bytes := e.storage.input
  unfold MatchRelC1NfaResource.FitsLayout at bytes
  rw [← MatchRelA4ReportLeaves.match_witness_new]
  exact MatchRelA4ReportLeaves.witness_count_fits_word _ _ (by omega)

end Report
end RegexRel.SourceMatch
