import RegexRel.OneReader.RouteWindows
import RegexRel.OneReader.RelationValidatorCallerCode

namespace RegexRel.OneReader.ClosedRegistry.RouteLanguage
open RelationValidatorCaller (emptyCode binaryCode)
open ValueMemory (runCalls)
set_option maxHeartbeats 24000000
set_option maxRecDepth 45000

theorem empty_checked : check emptyCode false emptyTail = true := by decide +kernel
theorem binary_checked : check binaryCode true binaryTail = true := by decide +kernel

theorem empty_order {w fuel s out cs}
    (run : runCalls w emptyCode fuel 0 s = some (out,cs)) :
    names (common ++ emptyTail) cs ∈ windows false emptyTail := by
  exact List.nil_append _ ▸ sound empty_checked run

theorem binary_order {w fuel s out cs}
    (run : runCalls w binaryCode fuel 0 s = some (out,cs)) :
    names (common ++ binaryTail) cs ∈ windows true binaryTail := by
  exact List.nil_append _ ▸ sound binary_checked run

end RegexRel.OneReader.ClosedRegistry.RouteLanguage
