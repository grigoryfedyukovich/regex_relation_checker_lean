module

public import RegexRel.MatchRelA4BaseReport
public import RegexRel.MatchRelF3Json

@[expose] public section
namespace RegexRel.MatchRelA4BaseReport

open MatchJSON (Settings Text lit dec)
open MatchOrient (Mode nameOfBackend label advertised metadata)
open MatchRelA4MatchReport (BaseArguments modelBase)
open MatchRelA4ReportLeaves (timingFields)

def assumptionTexts (cfg : Settings) : List Text :=
  [lit "regexes use full-string matching semantics",
    lit "alphabet mode is " ++ lit (if cfg.ascii then "ascii" else "unicode"),
    lit "NFA and product-state limit is " ++ dec cfg.cap,
    lit "timeout is " ++ dec cfg.timeout ++ lit " ms",
    lit "max_repeat is " ++ dec cfg.repeatBound,
    lit "dot_matches_newline is " ++ lit (toString cfg.dotNewline)]

def assumptionStrings (cfg : Settings) : List String :=
  (assumptionTexts cfg).map String.ofList

def assumptionsJsonView : List Text → Text
  | [a, b, c, d, e, f] =>
    lit "    \"assumptions\": [\n      \"" ++ a ++ lit "\",\n      \"" ++ b ++
    lit "\",\n      \"" ++ c ++ lit "\",\n      \"" ++ d ++
    lit "\",\n      \"" ++ e ++ lit "\",\n      \"" ++ f ++ lit "\"\n    ]\n  },\n"
  | _ => []

theorem assumption_strings_json_exact (cfg : Settings) :
    assumptionsJsonView ((assumptionStrings cfg).map String.toList) =
      MatchJSON.assumptions.emit cfg := by
  rcases cfg with ⟨ascii, cap, timeout, repeatBound, dots⟩
  simp only [assumptionStrings, List.map_map, Function.comp_def, String.toList_ofList]
  cases ascii <;> cases dots <;>
    simp only [assumptionsJsonView, assumptionTexts, MatchJSON.assumptions, MatchJSON.alphaForm,
      MatchJSON.stateCap, MatchJSON.deadline, MatchJSON.repeats, MatchJSON.dot, MatchJSON.quantity,
      MatchJSON.flag, MatchJSON.pair, MatchJSON.wrap, MatchJSON.via, MatchJSON.select, MatchJSON.numeric,
      Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.append_nil, List.append_assoc] <;> rfl

/-- Runtime for the fresh configured Match call. Duration arguments use their
    already-floored values and the selected backend provides its advertised
    name, version, orientation and witness order. The model has absent
    orientation-selection telemetry on this path. -/
def invocationRuntime (cfg : Settings) (backend : RegexConfig.Backend) (orientation : Mode) : Runtime :=
  ⟨id, id, 0, nameOfBackend backend, MatchRelF3.backendVersion backend,
    label backend orientation, .absent, advertised backend orientation,
    .strings (assumptionStrings cfg), true⟩

theorem invocation_runtime_observations (cfg : Settings) (backend : RegexConfig.Backend) (orientation : Mode) :
    let r := invocationRuntime cfg backend orientation
    (r.name, r.orientation, r.witnessOrder) = metadata backend orientation ∧
    r.version = MatchRelF3.backendVersion backend ∧ r.selection = .absent ∧
    r.assumptions = .strings (assumptionStrings cfg) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Build the runtime from the constructor's actual configuration instead
    of independently choosing input settings and emitted assumption strings. -/
theorem invocation_base_report_exact {Backend : Type} (a : BaseArguments Settings Nat Backend)
    (backend : RegexConfig.Backend) (orientation : Mode) :
    let r := invocationRuntime a.config backend orientation
    run pinnedBase r (baseCalls r) (inputs a) =
      if (modelBase a).total < 2^128 then
        some (expectedReport r a (timingFields (modelBase a).phases 0 (modelBase a).total))
      else none := by
  exact base_report_runtime_contract _ a rfl rfl rfl rfl

end RegexRel.MatchRelA4BaseReport
