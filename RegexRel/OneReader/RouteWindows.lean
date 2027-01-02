import RegexRel.OneReader.RouteLanguage
import RegexRel.OneReader.MatchRouteCode

/-! Distinguish size refusal before construction, budget refusal after
construction, and an actual worker path. The binary path retains the
multiplicity of parsing and NFA construction. -/
namespace RegexRel.OneReader.ClosedRegistry.RouteLanguage
open ValueMemory (CallRecord runCalls)
set_option maxHeartbeats 16000000
set_option maxRecDepth 45000

def common := ["parse","Nfa::from_expr","unsupported_report","build_refusal_report"]
def successes (binary : Bool) (tail : List String) :=
  if binary then ["parse","parse","Nfa::from_expr","Nfa::from_expr"] ++ tail
  else ["parse","Nfa::from_expr"] ++ tail

def windows (binary : Bool) (tail : List String) : List (List String) :=
  let ps := if binary then ["parse","parse"] else ["parse"]
  [[] , ["parse"], ["parse","unsupported_report"], ps, ps ++ ["unsupported_report"],
    ps ++ ["build_refusal_report"], successes binary ["build_refusal_report"],
    successes binary tail]

def check (g : List Code) (binary : Bool) (tail : List String) :=
  walk g (common ++ tail) (windows binary tail) 64 0 []

def matchTail := ["<dyn RelationBackend as RelationBackend>::match_input",
  "report_from_match_outcome","validate_match_witness"]
def emptyTail := ["<dyn RelationBackend as RelationBackend>::analyze_empty_expr",
  "report_from_empty_outcome","validate_empty_witness"]
def binaryTail := ["<dyn RelationBackend as RelationBackend>::analyze_binary_expr",
  "report_from_binary_outcome","validate_binary_witness"]

theorem match_checked : check MatchRoute.coreCode false matchTail = true := by decide +kernel

theorem match_order {w fuel s out cs}
    (run : runCalls w MatchRoute.coreCode fuel 0 s = some (out,cs)) :
    names (common ++ matchTail) cs ∈ windows false matchTail := by
  exact List.nil_append _ ▸ sound match_checked run

end RegexRel.OneReader.ClosedRegistry.RouteLanguage
