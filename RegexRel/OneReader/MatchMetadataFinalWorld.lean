import RegexRel.OneReader.MatchMetadataRefusalCalls
import RegexRel.OneReader.MatchFinalWorldExtension

/-! The final Match caller now executes the checked concrete backend's
metadata leaf bodies on all three report paths, in addition to its actual
nested assumptions and validation services. The old final-world theorem
transports using whole-world equality under the explicit pinned leaf
checks and native forward AutomataBackend runtime coherence. -/
namespace RegexRel.OneReader.MatchSizeBuilderCalls
open ParserOuter TimedWorker MatchOutcomeCaller
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open MatchSource (Samples)
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

def metadataBase (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build : Nat) : World :=
  installGraphWorkerMIR (installBudget
    (MatchMetadataRefusalCalls.installUnsupported
      (installReportErrorLeaves
        (installReportParser (MatchParserRefusal.clock (externalWorld parse build) parse) img pb cfg form) img)
      img r enc cfg form) img cfg form) img samples

def metadataClosed (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf : Nat) : World :=
  install (MatchMetadataRefusalCalls.installRefusal
    (MatchSizeRefusal.baseWithZero (MatchSizeRefusal.graphDrop
      (metadataBase img samples pb cfg form r enc parse build))) img r enc cfg form)
    img sf B R d bf

def metadataFinalWorld (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf validation vf : Nat) : World :=
  MatchValidatorTail.install
    (installOutcome (metadataClosed img samples pb cfg form r enc parse build sf B R d bf)
      img (ReportBackendMetadata.outcomeWorld img r enc)) img validation vf

theorem metadataFinalWorld_same {img r enc} (gate : ReportBackendMetadata.Gates img)
    (fits : ReportBackendMetadata.Fits r enc)
    (samples : Samples) (pb : PublicParserBudget) (cfg : NativeConfig) (form : ConfigForm)
    (parse build sf B R d bf validation vf : Nat) :
    metadataFinalWorld img samples pb cfg form r enc parse build sf B R d bf validation vf =
      finalWorld img samples pb cfg form r enc parse build sf B R d bf validation vf := by
  simp only [metadataFinalWorld,finalWorld,metadataClosed,finalClosed,metadataBase,finalBase,
    MatchMetadataRefusalCalls.installUnsupported_same gate fits,
    MatchMetadataRefusalCalls.installRefusal_same gate fits,ReportBackendMetadata.outcomeWorld_same gate fits]

/-- The actual leaf-based world retains every result and observable journal
proved for the original final world, including all refusal routes. -/
theorem metadataFinalWorld_returns {img r enc} (gate : ReportBackendMetadata.Gates img)
    (fits : ReportBackendMetadata.Fits r enc)
    (samples : Samples) (pb : PublicParserBudget) (cfg : NativeConfig) (form : ConfigForm)
    (parse build sf B R d bf validation vf : Nat) {g : List Code} {pc : Nat} {s : Store} {P : Store → Prop}
    (old : Returns (finalWorld img samples pb cfg form r enc parse build sf B R d bf validation vf) g pc s P) :
    Returns (metadataFinalWorld img samples pb cfg form r enc parse build sf B R d bf validation vf) g pc s P := by
  rw [metadataFinalWorld_same gate fits]
  exact old

end RegexRel.OneReader.MatchSizeBuilderCalls
