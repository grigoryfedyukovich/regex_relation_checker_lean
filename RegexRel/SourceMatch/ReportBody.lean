module

public import RegexRel.SourceMatch.NfaResult
public import RegexRel.MatchRelG3RawApiCompletion

/-!
# Dispatcher and independent report check on the precompiled path

The dispatcher executes the captured witness constructor, base report and
checked timing refresh. The validation entry receives the original string
and calls the byte iterator of the independent validator on that same string.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Report

open RustNfaArena (Nfa)
open MatchRelG3RawNfa (NativeConfig parameters)
open MatchRelA4Matches (Methods)
open MatchRelA4ValidateDecode (Error Matches)
open MatchRelC3Timed (BackendResult)
open MatchJSON (Measured)
open MatchReport (Record)

def PhasesFit (timing : Measured) : Prop :=
  timing.parsingMs < 2^64 * 1000 ∧ timing.buildMs < 2^64 * 1000 ∧
    timing.validationMs < 2^64 * 1000

def draft (cfg : NativeConfig) (timing : Measured) (graph : Nfa)
    (subject : String) (backend : BackendResult) : Option Record :=
  MatchRelA4BaseReport.executeWithBase MatchRelA4MatchReport.capturedReport
    (MatchRelA4BaseReport.invocationRuntime cfg.settings .automata .forward)
    graph subject backend.raw cfg.settings timing.parsingMs timing.buildMs
    MatchRelG3ApiEntry.defaultBackend

def replay (m : Methods) (slots : Nat) : Matches := fun graph subject =>
  (Validator.traced m graph slots subject).map (·.result.exit.bit)

def validate (m : Methods) (timing : Measured) (graph : Nfa) (slots : Nat)
    (subject : String) (record : Record) : Option (Record × Except Error Unit) :=
  MatchRelA4ValidateRefine.checkRecordWithDebug MatchRelG3Diagnostic.debugString
    (replay m slots) timing.validationMs record graph subject

def run (m : Methods) (cfg : NativeConfig) (timing : Measured) (graph : Nfa)
    (slots : Nat) (subject : String) (backend : BackendResult) :
    Option (Record × Except Error Unit) :=
  (draft cfg timing graph subject backend).bind (validate m timing graph slots subject)

theorem draft_checked (cfg : NativeConfig) (timing : Measured) (graph : Nfa)
    (subject : String) (backend : BackendResult) :
    draft cfg timing graph subject backend =
      if timing.parsingMs + timing.buildMs + backend.analysisMs + backend.witnessExtractionMs < 2^128
      then some (MatchReport.fromOutcome (parameters cfg timing graph) subject backend.raw)
      else none :=
  MatchRelA4BaseReport.captured_report_with_base_refines _ _ _ _ _ _ _ _

theorem validation_bypass (m : Methods) (timing : Measured) (g : Nfa) (slots : Nat)
    (s : String) (record : Record) (h : record.verdict = .unknown ∨ record.verdict = .unsupported) :
    validate m timing g slots s record = some (record, .ok ()) := by
  have skipped : MatchReportValidation.claim (MatchRelA4ValidateRefine.ofRecord record).verdict = none := by
    rcases h with h | h <;> simp only [MatchRelA4ValidateRefine.ofRecord, h] <;> rfl
  rw [validate, MatchRelA4ValidateRefine.checkRecordWithDebug,
    MatchRelA4ValidateRefine.captured_nondetermining _ _ _ _ _ skipped]
  simp only [Option.map_some, MatchRelA4ValidateRefine.record_round_trip]

end RegexRel.SourceMatch.Report
