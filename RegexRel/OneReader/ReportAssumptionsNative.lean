import RegexRel.OneReader.ReportAssumptionsCallers
import RegexRel.MatchRelG3RawApi

namespace RegexRel.OneReader.ReportAssumptionsAdapter
open MatchRelA4BaseReport (Runtime Value invocationRuntime assumptionStrings)
open MatchRelG3RawNfa (NativeConfig)
open MatchJSON (Settings)
set_option maxHeartbeats 2000000

/-- The native ABI fields already carry machine-word bounds. -/
theorem native_word_fit (cfg : NativeConfig) : ReportAssumptions.WordFit cfg.settings := by
  exact ⟨cfg.cap.toNat_lt,cfg.deadline.toNat_lt,cfg.repeatLimit.toNat_lt⟩

/-- The old native invocation runtime's assumptions are fixed by its
configuration; only the conventional value representation is required. -/
theorem native_runtime_fit (cfg : Settings) (backend : RegexConfig.Backend) (orientation : MatchOrient.Mode)
    (enc : Value → Val) (strings : ∀ xs, enc (.strings xs) = .node "slice" (xs.map Val.str)) :
    RuntimeFits (invocationRuntime cfg backend orientation) enc cfg :=
  ⟨rfl,strings _⟩

end RegexRel.OneReader.ReportAssumptionsAdapter
