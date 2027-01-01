import RegexRel.OneReader.MatchFullStrictReportWorld
import RegexRel.OneReader.MatchFinalWorld
import RegexRel.OneReader.MatchFullStrictWorld
namespace RegexRel.OneReader.MatchSizeBuilderCalls
open MatchNestedRefusalCalls MatchOutcomeCaller ParserOuter TimedWorker
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open MatchSource (Samples)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def finalStrictReportWorld (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf validation vf : Nat) : World :=
  MatchValidatorTail.installStrict
    (installOutcome (finalClosed img samples pb cfg form r enc parse build sf B R d bf)
      img (ReportVerdictLeaf.world img r enc)) img validation vf

theorem finalStrictReportWorld_same {img : Array String} (hop : BuilderDefault.body.check img = true)
    (worker : TimedWorker.check img = true)
    (unsupported : UnsupportedReport.check img = true) (refusal : BuildRefusal.gate img = true)
    (assumptions : ReportAssumptions.gate img = true)
    (samples : Samples) (pb : PublicParserBudget) (cfg : NativeConfig) (form : ConfigForm)
    (r : Runtime) (enc : Value → Val) (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (parse build sf B R d bf validation vf : Nat) :
    finalStrictReportWorld img samples pb cfg form r enc parse build sf B R d bf validation vf =
      strictReportFullWorld img samples pb cfg form r enc parse build sf B R d bf validation vf := by
  unfold finalStrictReportWorld strictReportFullWorld
  rw [finalClosed_same hop worker unsupported refusal assumptions samples pb cfg form r enc runtime]

end RegexRel.OneReader.MatchSizeBuilderCalls
