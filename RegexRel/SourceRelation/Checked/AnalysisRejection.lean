module

public import RegexRel.SourceRelation.Checked.ByteWitness

@[expose] public section
namespace RegexRel.SourceRelation.Checked.AnalysisRejection

open RelationModel (Request)
open RegexAbsenceCertificate (Prepared)
open RustNfaBackend (BackendReport)
open MatchJSON (Settings Phases)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- A present but invalid predecessor buffer reaches both checked error
continuations with the original operands' replay diagnosis. -/
theorem invalid_buffer {mir cli : String} (image : ByteWitness.Image mir cli)
    (header : ByteArray) (args : List String) (x : Request) (cfg : Settings) (built : Prepared)
    (raw : BackendReport) (buffer : ByteWitness.Buffer) (times : Phases)
    {rs : RustNfaArena.Resources} {input : RegexScalarCodec.QueryInput}
    (prepared : RegexAbsenceCertificate.prepare rs input = some built)
    (decided : raw.status = .decided)
    (fits : AuxRoute.baseTotal times < 2^128)
    (invalid : RustSearchWitness.decode buffer.text ∉ RegexAbsenceCertificate.counterexampleLanguage input) :
    ∃ trace message, ByteWitness.validate image built raw (some buffer) = some trace ∧
      trace.result = .error buffer.text ∧ trace.diagnostic = some message ∧
      ByteWitness.run image false header args x cfg built raw (some buffer) times =
        some (.direct (.error message)) ∧
      ByteWitness.run image true header args x cfg built raw (some buffer) times =
        some (.terminate ⟨.exit 3,header,ReportContinuation.stderr args message⟩) := by
  let full := ByteWitness.withWitness raw (some buffer)
  let validator := image.caller.caller.returns.validator
  have present : (OutcomeReport.model x cfg built full times).witness.map (·.value) = some buffer.text := by
    simp [OutcomeReport.model,OutcomeReport.expectedWitness,OutcomeReport.found,full,
      ByteWitness.withWitness,decided,MatchRelA4ReportLeaves.witnessNew]
  have copied :
      {full with witness := (OutcomeReport.model x cfg built full times).witness.map (·.value)} = full := by
    rw [present]
    rfl
  have checked : OriginalValidation.validate validator built full = some (Validation.validate built.profile full) := by
    rw [OriginalValidation.validate_exact,WitnessReplay.validate_prepared_exact]
  obtain ⟨trace, ran, _⟩ := Option.map_eq_some_iff.mp checked
  have replayed : AnalysisValidatorFormat.validate image.caller built full = some trace :=
    (AnalysisValidatorFormat.validate_exact _ _ _).trans ran
  have received : ByteWitness.validate image built raw (some buffer) = some trace :=
    (ByteWitness.validate_exact _ _ _ _).trans replayed
  have classified := OriginalValidation.classified validator prepared (show full.witness = some buffer.text from rfl) ran
  have rejected := classified.2.2.2.1.mpr invalid
  obtain ⟨message, diagnostic, direct, cli⟩ := AnalysisValidatorFormat.rejects image.caller header args
    x cfg built full times prepared fits present (by rw [copied]; exact replayed) invalid
  refine ⟨trace,message,received,rejected,diagnostic,?_,?_⟩
  · simpa only [ByteWitness.run_exact] using direct
  · simpa only [ByteWitness.run_exact] using cli

end RegexRel.SourceRelation.Checked.AnalysisRejection
