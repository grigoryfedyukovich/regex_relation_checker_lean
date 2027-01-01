import RegexRel.OneReader.MatchFinalWorld
import RegexRel.OneReader.MatchWorldExtension

/-! Transport every previously proved returning Match execution to the
single final MIR world. Refusal paths need no repeated symbolic execution:
the closed worker world still denies report_from_match_outcome and
validate_match_witness until those actual services are installed. -/
namespace RegexRel.OneReader.MatchSizeBuilderCalls
open MatchWorldExtension MatchOutcomeCaller ParserOuter TimedWorker
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open MatchSource (Samples)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem finalClosed_refuses_report (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf : Nat) (args : List Val) (s : Store) :
    (finalClosed img samples pb cfg form r enc parse build sf B R d bf).call
      "report_from_match_outcome" args s = none := rfl

theorem finalClosed_refuses_validator (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf : Nat) (args : List Val) (s : Store) :
    (finalClosed img samples pb cfg form r enc parse build sf B R d bf).call
      "validate_match_witness" args s = none := rfl

theorem finalClosed_extension (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf validation vf : Nat) :
    WorldExt (finalClosed img samples pb cfg form r enc parse build sf B R d bf)
      (finalWorld img samples pb cfg form r enc parse build sf B R d bf validation vf) :=
  final_services_extension _ img (MatchOutcomeNested.nestedWorld img r enc) validation vf
    (finalClosed_refuses_report img samples pb cfg form r enc parse build sf B R d bf)
    (finalClosed_refuses_validator img samples pb cfg form r enc parse build sf B R d bf)

/-- All previously returning caller proofs in the closed frontend/refusal
world transport unchanged to the final actual-body world under its
pinned gates and coherent original runtime. -/
theorem finalWorld_ext {img : Array String} (gate : FullMatchGates img)
    (samples : Samples) (pb : PublicParserBudget) (cfg : NativeConfig) (form : ConfigForm)
    (r : Runtime) (enc : Value → Val) (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (parse build sf B R d bf validation vf : Nat) :
    WorldExt (closedWorld img samples pb cfg form r enc parse build sf B R d bf)
      (finalWorld img samples pb cfg form r enc parse build sf B R d bf validation vf) := by
  have eq := (finalClosed_nested gate.defaultBody gate.workerBody samples pb cfg form r enc parse build sf B R d bf).trans
    (closedNestedWorld_same gate.unsupported gate.refusal gate.assumptions runtime samples pb form parse build sf B R d bf)
  exact (WorldExt.of_eq eq.symm).trans
    (finalClosed_extension img samples pb cfg form r enc parse build sf B R d bf validation vf)

theorem finalWorld_returns {img : Array String} (gate : FullMatchGates img)
    (samples : Samples) (pb : PublicParserBudget) (cfg : NativeConfig) (form : ConfigForm)
    (r : Runtime) (enc : Value → Val) (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (parse build sf B R d bf validation vf : Nat) {g : List Code} {pc : Nat} {s : Store} {P : Store → Prop}
    (old : Returns (closedWorld img samples pb cfg form r enc parse build sf B R d bf) g pc s P) :
    Returns (finalWorld img samples pb cfg form r enc parse build sf B R d bf validation vf) g pc s P :=
  (finalWorld_ext gate samples pb cfg form r enc runtime parse build sf B R d bf validation vf).returns old

end RegexRel.OneReader.MatchSizeBuilderCalls
