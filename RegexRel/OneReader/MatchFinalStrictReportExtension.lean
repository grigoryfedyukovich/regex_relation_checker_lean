import RegexRel.OneReader.MatchFinalStrictReportWorld
import RegexRel.OneReader.MatchFinalStrictWorldExtension
import RegexRel.OneReader.MatchFinalWorldExtension
import RegexRel.OneReader.MatchFinalStrictWorld

namespace RegexRel.OneReader.MatchSizeBuilderCalls
open MatchWorldExtension MatchOutcomeCaller ParserOuter TimedWorker
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open MatchSource (Samples)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

theorem finalStrictReportClosed_extension (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf validation vf : Nat) :
    WorldExt (finalClosed img samples pb cfg form r enc parse build sf B R d bf)
      (finalStrictReportWorld img samples pb cfg form r enc parse build sf B R d bf validation vf) := by
  unfold finalStrictReportWorld
  let base := finalClosed img samples pb cfg form r enc parse build sf B R d bf
  let nested := ReportVerdictLeaf.world img r enc
  have nr := finalClosed_refuses_report img samples pb cfg form r enc parse build sf B R d bf
  have nv := finalClosed_refuses_validator img samples pb cfg form r enc parse build sf B R d bf
  have still (args : List Val) (s : Store) :
      (installOutcome base img nested).call "validate_match_witness" args s = none := by
    simpa [installOutcome,base] using nv args s
  exact (outcome_extension base img nested nr).trans (strictValidator_extension _ img validation vf still)

theorem finalStrictReportWorld_ext {img : Array String} (gate : FullMatchGates img)
    (samples : Samples) (pb : PublicParserBudget) (cfg : NativeConfig) (form : ConfigForm)
    (r : Runtime) (enc : Value → Val) (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (parse build sf B R d bf validation vf : Nat) :
    WorldExt (closedWorld img samples pb cfg form r enc parse build sf B R d bf)
      (finalStrictReportWorld img samples pb cfg form r enc parse build sf B R d bf validation vf) := by
  have eq := (finalClosed_nested gate.defaultBody gate.workerBody samples pb cfg form r enc parse build sf B R d bf).trans
    (closedNestedWorld_same gate.unsupported gate.refusal gate.assumptions runtime samples pb form parse build sf B R d bf)
  exact (WorldExt.of_eq eq.symm).trans
    (finalStrictReportClosed_extension img samples pb cfg form r enc parse build sf B R d bf validation vf)

theorem finalStrictReportWorld_returns {img : Array String} (gate : FullMatchGates img)
    (samples : Samples) (pb : PublicParserBudget) (cfg : NativeConfig) (form : ConfigForm)
    (r : Runtime) (enc : Value → Val) (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (parse build sf B R d bf validation vf : Nat) {g : List Code} {pc : Nat} {s : Store} {P : Store → Prop}
    (old : Returns (closedWorld img samples pb cfg form r enc parse build sf B R d bf) g pc s P) :
    Returns (finalStrictReportWorld img samples pb cfg form r enc parse build sf B R d bf validation vf) g pc s P :=
  (finalStrictReportWorld_ext gate samples pb cfg form r enc runtime parse build sf B R d bf validation vf).returns old

end RegexRel.OneReader.MatchSizeBuilderCalls
