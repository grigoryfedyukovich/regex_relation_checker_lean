import RegexRel.OneReader.MatchNestedRefusalCalls
import RegexRel.OneReader.MatchClosedWorld

/-! The same closed service table, with both refusal report constructors
using their checked nested assumptions service. Whole-world equality
transports all earlier caller proofs, including unsuccessful executions and
both caller and report-local journals, under the explicit runtime/gates. -/
namespace RegexRel.OneReader.MatchSizeBuilderCalls
open MatchNestedRefusalCalls ParserOuter TimedWorker
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open MatchSource (Samples)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def closedNestedBase (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build : Nat) : World :=
  installGraphWorker (installBudget
    (installNestedUnsupportedCall
      (installReportErrorLeaves
        (installReportParser (MatchParserRefusal.clock (externalWorld parse build) parse) img pb cfg form) img)
      img r enc cfg form) img cfg form) img samples

theorem closedNestedBase_same {img r enc cfg}
    (unsupported : UnsupportedReport.check img = true) (assumptions : ReportAssumptions.gate img = true)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (samples : Samples) (pb : PublicParserBudget) (form : ConfigForm) (parse build : Nat) :
    closedNestedBase img samples pb cfg form r enc parse build =
      closedBase img samples pb cfg form r enc parse build := by
  simp only [closedNestedBase,closedBase,MatchParserRefusal.world,
    installNestedUnsupported_same unsupported assumptions runtime]

def closedNestedWorld (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf : Nat) : World :=
  install (installNestedRefusal
    (MatchSizeRefusal.baseWithZero (MatchSizeRefusal.graphDrop
      (closedNestedBase img samples pb cfg form r enc parse build))) img r enc cfg form)
    img sf B R d bf

theorem closedNestedWorld_same {img r enc cfg}
    (unsupported : UnsupportedReport.check img = true) (refusal : BuildRefusal.gate img = true)
    (assumptions : ReportAssumptions.gate img = true)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (samples : Samples) (pb : PublicParserBudget) (form : ConfigForm) (parse build sf B R d bf : Nat) :
    closedNestedWorld img samples pb cfg form r enc parse build sf B R d bf =
      closedWorld img samples pb cfg form r enc parse build sf B R d bf := by
  simp only [closedNestedWorld,closedWorld,MatchSizeRefusal.timeoutWorld,MatchSizeRefusal.sizeWorld,
    closedNestedBase_same unsupported assumptions runtime,
    installNestedRefusal_same refusal assumptions runtime]

end RegexRel.OneReader.MatchSizeBuilderCalls
