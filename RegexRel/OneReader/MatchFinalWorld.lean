import RegexRel.OneReader.MatchFullWorld
import RegexRel.OneReader.MatchClosedNestedRefusals

namespace RegexRel.OneReader.MatchSizeBuilderCalls
open MatchNestedRefusalCalls MatchOutcomeCaller ParserOuter TimedWorker
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open MatchSource (Samples)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- The final closed Match service table with the actual full worker MIR
and actual nested assumptions services on every report route. -/
def finalBase (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build : Nat) : World :=
  installGraphWorkerMIR (installBudget
    (installNestedUnsupportedCall
      (installReportErrorLeaves
        (installReportParser (MatchParserRefusal.clock (externalWorld parse build) parse) img pb cfg form) img)
      img r enc cfg form) img cfg form) img samples

def finalClosed (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf : Nat) : World :=
  install (installNestedRefusal
    (MatchSizeRefusal.baseWithZero (MatchSizeRefusal.graphDrop
      (finalBase img samples pb cfg form r enc parse build))) img r enc cfg form)
    img sf B R d bf

def finalWorld (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf validation vf : Nat) : World :=
  MatchValidatorTail.install
    (installOutcome (finalClosed img samples pb cfg form r enc parse build sf B R d bf)
      img (MatchOutcomeNested.nestedWorld img r enc)) img validation vf

theorem finalClosed_nested {img : Array String} (hop : BuilderDefault.body.check img = true)
    (worker : TimedWorker.check img = true) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf : Nat) :
    finalClosed img samples pb cfg form r enc parse build sf B R d bf =
      closedNestedWorld img samples pb cfg form r enc parse build sf B R d bf := by
  simp only [finalClosed,finalBase,closedNestedWorld,closedNestedBase,installGraphWorkerMIR_exact hop worker]

theorem finalClosed_same {img : Array String} (hop : BuilderDefault.body.check img = true)
    (worker : TimedWorker.check img = true)
    (unsupported : UnsupportedReport.check img = true) (refusal : BuildRefusal.gate img = true)
    (assumptions : ReportAssumptions.gate img = true)
    (samples : Samples) (pb : PublicParserBudget) (cfg : NativeConfig) (form : ConfigForm)
    (r : Runtime) (enc : Value → Val) (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (parse build sf B R d bf : Nat) :
    finalClosed img samples pb cfg form r enc parse build sf B R d bf =
      closedMIRWorld img samples pb cfg form r enc parse build sf B R d bf := by
  rw [finalClosed_nested hop worker,closedNestedWorld_same unsupported refusal assumptions runtime,closedMIRWorld_same hop worker]

theorem finalWorld_same {img : Array String} (hop : BuilderDefault.body.check img = true)
    (worker : TimedWorker.check img = true)
    (unsupported : UnsupportedReport.check img = true) (refusal : BuildRefusal.gate img = true)
    (assumptions : ReportAssumptions.gate img = true)
    (samples : Samples) (pb : PublicParserBudget) (cfg : NativeConfig) (form : ConfigForm)
    (r : Runtime) (enc : Value → Val) (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (parse build sf B R d bf validation vf : Nat) :
    finalWorld img samples pb cfg form r enc parse build sf B R d bf validation vf =
      fullWorld img samples pb cfg form r enc parse build sf B R d bf validation vf := by
  unfold finalWorld fullWorld
  rw [finalClosed_same hop worker unsupported refusal assumptions samples pb cfg form r enc runtime]

/-- One explicit set of body-capture checks for the public Match route.
Neither old source-model answers nor report-construction success is part
of this certificate. -/
structure FullMatchGates (img : Array String) : Prop where
  caller : MatchRoute.check img = true
  promoted : Promotions.check img #[] .matchBackend = true
  parser : parserPublicGate img = true
  errorLeaves : errorLeafGate img = true
  unsupported : UnsupportedReport.check img = true
  size : SizeRec.check img = true
  builderEntry : BuilderEntry.check img = true
  builderBody : BuilderRecRepeat.repeatGate img = true
  budget : RemainingBudget.admitted img = true
  refusal : BuildRefusal.gate img = true
  workerMethods : checkNfa img = true
  defaultBody : BuilderDefault.body.check img = true
  workerBody : TimedWorker.check img = true
  report : MatchOutcome.admitted img = true
  assumptions : ReportAssumptions.gate img = true
  validator : MatchValidatorService.check img = true
  replay : MatchValidatorService.ReplayChecks img
  refresh : BaseReport.refreshCapture.check img = true
  typedRefresh : Refresh.admitted Refresh.text = true

end RegexRel.OneReader.MatchSizeBuilderCalls
