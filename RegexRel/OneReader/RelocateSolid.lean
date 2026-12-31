import RegexRel.OneReader.RelocateSolidValue
import RegexRel.OneReader.GroupSccNextRank
import RegexRel.OneReader.FrontendErrorModel

namespace RegexRel.OneReader.Relocate
open ParserGroup (modelValue)

theorem frontendError_solid (e : MatchRelA4Unsupported.FrontendError) :
    solid (FrontendErrors.encoded e) = true := by
  obtain ⟨kind, msg, loc, hint⟩ := e
  cases kind <;> cases hint <;> rfl

/-- The model agreement for any recursive parser phase implies solidity of
the result of the actual call, including rejection. -/
theorem sccModelCall_solid {input : String} {config v next : Val}
    {model : ParserSites.Result RustParserRecursive.Parsed}
    (agrees : ParserGroup.SccModelCall input config model (some (v,next))) : solid v = true := by
  cases model with
  | ok parsed =>
    have equal := (Prod.mk.inj (Option.some.inj agrees)).1
    rw [equal]
    simp [solid, solidList, modelValue_solid]
  | error fault =>
    obtain ⟨_, _, actual⟩ := agrees
    have equal := (Prod.mk.inj (Option.some.inj actual)).1
    rw [equal]
    simp [solid, solidList, rawError_solid]

end RegexRel.OneReader.Relocate
