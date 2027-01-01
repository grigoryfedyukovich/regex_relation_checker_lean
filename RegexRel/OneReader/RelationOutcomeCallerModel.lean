import RegexRel.OneReader.RelationOutcomeCallerEdge
import RegexRel.OneReader.RelationValidatorModelBase

/-! Link the constructor's exact old report model to the typed packet used
by the actual witness validators, and prove the real report call succeeds
without a return-value premise. -/
namespace RegexRel.OneReader.RelationOutcomeCaller
open RelationOutcome
open RustSearchMachine (ProductQuery Side)
open RustNfaArena (Nfa NfaWF)
open RustNfaBackend (BackendReport)
open RegexAbsenceCertificate (Prepared)
open MatchJSON (Phases Settings)
open MatchRelA4BaseReport (Runtime Value)
open MatchRelG3RawNfa (NativeConfig)
open ParserOuter (ConfigForm)
open RegexRel.SourceRelation.Checked
open ReportDropJournal (Journal)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

def validatorVerdict : MatchCLI.Status → Validate.Verdict
  | .yes => .yes | .no => .no | .unknown => .unknown | .unsupported => .unsupported

def validatorWitness (w : MatchReport.Evidence) : Val × Val × Val :=
  (.str w.value,.str w.relation,.nat w.codepoints)

def validatorRecord (x : RelationModel.Request) (cfg : Settings) (built : Prepared)
    (out : BackendReport) (times : Phases) : Validate.Report :=
  let f := OutcomeReport.model x cfg built out times
  ⟨validatorVerdict f.verdict,f.witness.map validatorWitness,
    (.str f.schema,.str f.tool,.node "BackendInfo" [.str f.backend.name,.str f.backend.version,.str f.backend.orientation,.node "None" []],
      queryTag f.query),
    .node "Diagnostic" [.str f.diagnostic.1,.str f.diagnostic.2,.node "None" [],.node "None" [],
      .node "slice" (f.assumptions.map .str)],
    (.nat f.counts.1,BaseReport.optionValue .nat f.counts.2.1,.nat f.counts.2.2.1,.nat f.counts.2.2.2,
      .nat f.limits.1,.nat f.limits.2.1,BaseReport.alphabetValue f.limits.2.2),
    (.nat times.parse,.nat times.build,.nat times.backend,.nat times.extract,.nat 0,.nat 0,.nat (AuxRoute.baseTotal times)),
    .node "Semantics" [.str f.semantics.1,.str f.backend.witnessOrder,.str f.semantics.2.1,
      .bool f.semantics.2.2.1,.bool f.semantics.2.2.2]⟩

private theorem verdict_encoding (v : MatchCLI.Status) :
    Val.node (validatorVerdict v).tag [] = BaseReport.verdictValue v := by cases v <;> rfl
private theorem witness_encoding (w : Option MatchReport.Evidence) :
    Validate.witness (w.map validatorWitness) = BaseReport.optionValue ReportHelpers.encodeWitness w := by
  cases w <;> rfl

/-- No fields are discarded when moving from the independent constructor
model into the typed validator packet. -/
theorem validator_encoding (x : RelationModel.Request) (cfg : Settings) (built : Prepared)
    (out : BackendReport) (times : Phases) :
    let r := validatorRecord x cfg built out times
    Validate.report r (Validate.times r.timings) = encodeFields (OutcomeReport.model x cfg built out times) := by
  simp [validatorRecord,Validate.report,Validate.times,verdict_encoding,witness_encoding,encodeFields,
    OutcomeReport.model,AuxRoute.model,MatchRelA4ReportLeaves.timingFields]

def validatorTiming (x : RelationModel.Request) (cfg : Settings) (built : Prepared) (out : BackendReport)
    (times : Phases) (elapsed : Nat) (fit : Refresh.total times.parse times.build times.backend times.extract elapsed 0 < 2^128) :
    RelationValidator.TimingWords (validatorRecord x cfg built out times) elapsed :=
  ⟨times.parse,times.build,times.backend,times.extract,.nat 0,0,.nat (AuxRoute.baseTotal times),rfl,fit⟩

theorem validatorWitness_present (x : RelationModel.Request) (cfg : Settings) (built : Prepared)
    (out : BackendReport) (times : Phases) (text : String) (decided : out.status = .decided)
    (word : out.witness = some text) :
    (validatorRecord x cfg built out times).witness =
      some (.str text,.str (OutcomeReport.expected.initialRelation x out.relation),.nat text.length) := by
  simp [validatorRecord,OutcomeReport.model,OutcomeReport.expectedWitness,OutcomeReport.found,decided,word,
    validatorWitness,MatchRelA4ReportLeaves.witnessNew,String.length_toList]

theorem validatorWitness_absent (x : RelationModel.Request) (cfg : Settings) (built : Prepared)
    (out : BackendReport) (times : Phases) (absent : OutcomeReport.found out = false) :
    (validatorRecord x cfg built out times).witness = none := by
  simp [validatorRecord,OutcomeReport.model,OutcomeReport.expectedWitness,absent]

/-- The actual logged interpreter returns the exact typed validator record.
Only the independently proved constructor equality and width gate are used,
not a premise that report construction succeeds. -/
theorem source_report_exists {img} (r : Runtime) (enc : Value → Val) (x : RelationModel.Request)
    (cfg : Settings) (built : Prepared) (out : BackendReport) (times : Phases)
    (align : aligned x built.query) (gate : admitted img built.query = true)
    (metaFits : ReportBackendMetadata.Fits r enc) (fit : ReportAssumptions.WordFit cfg)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg)
    (widths : BaseReport.WordInputs (baseInput (fromSource cfg built out times)))
    (total : AuxRoute.baseTotal times < 2^128) :
    ∃ j, let v := validatorRecord x cfg built out times
      invokeLogged img r enc (fromSource cfg built out times) =
          some (Validate.report v (Validate.times v.timings),j) := by
  have value := invokeLogged_value img r enc (fromSource cfg built out times)
  rw [source_model r enc x cfg built out times align gate metaFits fit runtime widths,if_pos total] at value
  cases h : invokeLogged img r enc (fromSource cfg built out times) with
  | none => simp [h] at value
  | some pair =>
    obtain ⟨report,j⟩ := pair
    simp [h] at value
    refine ⟨j,?_⟩
    simp [h,value,validator_encoding]

end RegexRel.OneReader.RelationOutcomeCaller
