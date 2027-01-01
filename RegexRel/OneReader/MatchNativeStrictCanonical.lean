import RegexRel.OneReader.MatchCanonicalStrictPublic
import RegexRel.OneReader.MatchNativeCanonical
import RegexRel.OneReader.MatchCanonicalStrictReportPublic

namespace RegexRel.OneReader.MatchSizeBuilderCalls
open ParserOuter TimedWorker MatchOutcomeCaller
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value invocationRuntime)
open MatchSource (Samples clock)
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def metadataStrictFinalWorld (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf validation vf : Nat) : World :=
  MatchValidatorTail.installStrict
    (installOutcome (metadataClosed img samples pb cfg form r enc parse build sf B R d bf)
      img (ReportVerdictLeaf.world img r enc)) img validation vf

theorem metadataStrictFinalWorld_same {img r enc}
    (admitted : MatchOutcome.admitted img = true) (assumptions : ReportAssumptions.gate img = true)
    (metadata : ReportBackendMetadata.Gates img) (fits : ReportBackendMetadata.Fits r enc)
    (verdict : ReportVerdictLeaf.gate img = true)
    (samples : Samples) (pb : PublicParserBudget) (cfg : NativeConfig) (form : ConfigForm)
    (parse build sf B R d bf validation vf : Nat) :
    metadataStrictFinalWorld img samples pb cfg form r enc parse build sf B R d bf validation vf =
      finalStrictReportWorld img samples pb cfg form r enc parse build sf B R d bf validation vf := by
  unfold metadataStrictFinalWorld finalStrictReportWorld
  simp only [metadataClosed,finalClosed,metadataBase,finalBase,
    MatchMetadataRefusalCalls.installUnsupported_same metadata fits,
    MatchMetadataRefusalCalls.installRefusal_same metadata fits]

def nativeStrictMatchCheck (img : Array String) : Bool :=
  nativeMatchCheck img && MatchValidatorService.strictCheck img

def runNativeStrictPlan (img : Array String) (samples : Samples) (cfg : NativeConfig)
    (form : ConfigForm) (parse build : Nat) (budget : PublicVMPlan) (s : Store)
    (pattern input : String) (fuel : Nat) : Option MatchCheckedEntry.Observation := do
  guard (nativeStrictMatchCheck img)
  MatchCheckedEntry.runPublic img
    (metadataStrictFinalWorld img samples budget.parser cfg form (nativeRuntime cfg) nativeOpaque parse build
      budget.sizeFuel budget.builderFuel budget.repeatFuel budget.depth budget.entryFuel
      budget.validationMs budget.validationFuel)
    s (.str pattern) (.str input) (form.packet cfg) fuel

theorem nativeStrictMatch_bad_capture {img : Array String} (bad : nativeStrictMatchCheck img = false)
    (samples : Samples) (cfg : NativeConfig) (form : ConfigForm) (parse build : Nat)
    (budget : PublicVMPlan) (s : Store) (pattern input : String) (fuel : Nat) :
    runNativeStrictPlan img samples cfg form parse build budget s pattern input fuel = none := by
  simp [runNativeStrictPlan,guard,bad]

/-- All checked first-party report and validation comparisons now run the
actual derived equality leaf, with explicit capture admission and actual
validation verdict promotion. This remains a canonical forward value-level
result, not allocation-order or strict E9 verification. -/
theorem nativeStrictCanonicalMatch_clock {img : Array String} {cfg : NativeConfig}
    (gate : nativeStrictMatchCheck img = true) (texts : List String)
    (scope : SourceMatch.Scope.Canonical cfg texts)
    (pattern input : String) (member : pattern ∈ texts) (subjectMember : input ∈ texts)
    (form : ConfigForm) (s : Store) (samples : Samples)
    (extra parse build validation : Nat) (width : ∀ i, parse+build+clock samples i+validation < 2^128) :
    ∃ budget fuel obs, PublicVMPlan.UsesClock budget validation ∧
      PublicVMSpec img samples cfg (nativeRuntime cfg) nativeOpaque parse build validation s pattern input obs ∧
      ∀ k, runNativeStrictPlan img samples cfg form parse build budget s pattern input (fuel+k) = some obs := by
  have all := Bool.and_eq_true_iff.mp gate
  have normal := Bool.and_eq_true_iff.mp all.1
  have full := fullMatchGates_of_check normal.1
  have metadata := ReportBackendMetadata.gates normal.2
  have verdict := (MatchValidatorService.strictCheck_parts all.2).2.1
  have fit : ReportBackendMetadata.Fits (nativeRuntime cfg) nativeOpaque :=
    ReportBackendMetadata.native_fits cfg.settings nativeOpaque rfl
  have runtime := ReportAssumptionsAdapter.native_runtime_fit cfg.settings .automata .forward
    nativeOpaque (fun _ => rfl)
  obtain ⟨budget,fuel,obs,used,model,ran⟩ := canonicalStrictReportPublicMatch_clock full all.2 texts scope pattern input member subjectMember
    form s samples (nativeRuntime cfg) nativeOpaque runtime metadata fit extra parse build validation width
  refine ⟨budget,fuel,obs,used,model,fun k => ?_⟩
  unfold runNativeStrictPlan
  rw [gate]
  change MatchCheckedEntry.runPublic img
    (metadataStrictFinalWorld img samples budget.parser cfg form (nativeRuntime cfg) nativeOpaque parse build
      budget.sizeFuel budget.builderFuel budget.repeatFuel budget.depth budget.entryFuel
      budget.validationMs budget.validationFuel) s (.str pattern) (.str input) (form.packet cfg) (fuel+k) = some obs
  rw [metadataStrictFinalWorld_same full.report full.assumptions metadata fit verdict]
  exact ran k

theorem nativeStrictCanonicalMatch {img : Array String} {cfg : NativeConfig}
    (gate : nativeStrictMatchCheck img = true) (texts : List String)
    (scope : SourceMatch.Scope.Canonical cfg texts)
    (pattern input : String) (member : pattern ∈ texts) (subjectMember : input ∈ texts)
    (form : ConfigForm) (s : Store) (samples : Samples)
    (extra parse build validation : Nat) (width : ∀ i, parse+build+clock samples i+validation < 2^128) :
    ∃ budget fuel obs,
      PublicVMSpec img samples cfg (nativeRuntime cfg) nativeOpaque parse build validation s pattern input obs ∧
      ∀ k, runNativeStrictPlan img samples cfg form parse build budget s pattern input (fuel+k) = some obs := by
  obtain ⟨p,k,o,_,spec,ran⟩ := nativeStrictCanonicalMatch_clock gate texts scope pattern input member subjectMember form s
    samples extra parse build validation width
  exact ⟨p,k,o,spec,ran⟩

end RegexRel.OneReader.MatchSizeBuilderCalls
