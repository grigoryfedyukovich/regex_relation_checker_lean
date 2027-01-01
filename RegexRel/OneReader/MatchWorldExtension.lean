import RegexRel.OneReader.WorldExtension
import RegexRel.OneReader.MatchClosedNestedRefusals
import RegexRel.OneReader.MatchOutcomeCaller
import RegexRel.OneReader.MatchValidatorTail

/-! The previous closed Match world intentionally refused successful
report and witness-validation services. Installing those actual services
is therefore a successful-execution extension: every previously proved
early return still follows the captured caller with the exact same store. -/
namespace RegexRel.OneReader.MatchWorldExtension
open MatchOutcomeCaller
open MatchSizeBuilderCalls ParserOuter TimedWorker
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open MatchSource (Samples)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem outcome_extension (base : World) (img : Array String) (nested : World)
    (refused : ∀ args s, base.call "report_from_match_outcome" args s = none) :
    WorldExt base (installOutcome base img nested) := by
  refine ⟨rfl,rfl,?_⟩
  intro name args s v t ran
  by_cases eq : name = "report_from_match_outcome"
  · subst name
    rw [refused] at ran
    contradiction
  · have neq : (name == "report_from_match_outcome") = false := by simp [eq]
    simpa [installOutcome,neq,eq] using ran

theorem validator_extension (base : World) (img : Array String) (elapsed fuel : Nat)
    (refused : ∀ args s, base.call "validate_match_witness" args s = none) :
    WorldExt base (MatchValidatorTail.install base img elapsed fuel) := by
  refine ⟨rfl,rfl,?_⟩
  intro name args s v t ran
  by_cases eq : name = "validate_match_witness"
  · subst name
    rw [refused] at ran
    contradiction
  · simpa only [MatchValidatorTail.install,if_neg eq] using ran

theorem final_services_extension (base : World) (img : Array String) (nested : World)
    (elapsed fuel : Nat)
    (noReport : ∀ args s, base.call "report_from_match_outcome" args s = none)
    (noValidator : ∀ args s, base.call "validate_match_witness" args s = none) :
    WorldExt base (MatchValidatorTail.install (installOutcome base img nested) img elapsed fuel) := by
  have stillRefused (args : List Val) (s : Store) :
      (installOutcome base img nested).call "validate_match_witness" args s = none := by
    simpa [installOutcome]
      using noValidator args s
  exact (outcome_extension base img nested noReport).trans
    (validator_extension _ img elapsed fuel stillRefused)

/-- Checked frontend and refusal-service table has neither successful
report constructor nor validation installed. No assumptions about its
stores, arguments, or image are needed for these two denials. -/
theorem closedNestedWorld_refuses_report (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf : Nat) (args : List Val) (s : Store) :
    (closedNestedWorld img samples pb cfg form r enc parse build sf B R d bf).call
      "report_from_match_outcome" args s = none := rfl

theorem closedNestedWorld_refuses_validator (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf : Nat) (args : List Val) (s : Store) :
    (closedNestedWorld img samples pb cfg form r enc parse build sf B R d bf).call
      "validate_match_witness" args s = none := rfl

theorem closedNestedWorld_ext (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf elapsed fuel : Nat) (nested : World) :
    WorldExt (closedNestedWorld img samples pb cfg form r enc parse build sf B R d bf)
      (MatchValidatorTail.install
        (installOutcome (closedNestedWorld img samples pb cfg form r enc parse build sf B R d bf) img nested)
        img elapsed fuel) :=
  final_services_extension _ img nested elapsed fuel
    (closedNestedWorld_refuses_report img samples pb cfg form r enc parse build sf B R d bf)
    (closedNestedWorld_refuses_validator img samples pb cfg form r enc parse build sf B R d bf)

end RegexRel.OneReader.MatchWorldExtension
