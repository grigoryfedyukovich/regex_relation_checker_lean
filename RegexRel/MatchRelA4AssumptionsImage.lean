module

public import RegexRel.MatchRelA4BaseReportRuntime

@[expose] public section
namespace RegexRel.MatchRelA4BaseReport

-- Generated from assumptions MIR SHA-256 da4b65fc8f8c7b2a17dbf80c1002b0fe638d1d43a4aa260724028123807e5c13

inductive AssumptionLine where
  | fixed (text : String)
  | formats (field : Nat) (pre post : String)

open MatchJSON (Settings Text lit dec)

def formatSetting (cfg : Settings) : Nat → Text
  | 0 => lit (if cfg.ascii then "ascii" else "unicode")
  | 1 => dec cfg.cap
  | 2 => dec cfg.timeout
  | 3 => dec cfg.repeatBound
  | 4 => lit (toString cfg.dotNewline)
  | _ => []

def renderAssumption (cfg : Settings) : AssumptionLine → Text
  | .fixed text => lit text
  | .formats field pre post => lit pre ++ formatSetting cfg field ++ lit post

def runAssumptions (image : List AssumptionLine) (cfg : Settings) : List String :=
  image.map (String.ofList ∘ renderAssumption cfg)

def pinnedAssumptions : List AssumptionLine := [
  .fixed "regexes use full-string matching semantics",
  .formats 0 "alphabet mode is " "",
  .formats 1 "NFA and product-state limit is " "",
  .formats 2 "timeout is " " ms",
  .formats 3 "max_repeat is " "",
  .formats 4 "dot_matches_newline is " ""
]

def wrongAssumptionField : List AssumptionLine := [
  .fixed "regexes use full-string matching semantics",
  .formats 0 "alphabet mode is " "",
  .formats 3 "NFA and product-state limit is " "",
  .formats 2 "timeout is " " ms",
  .formats 3 "max_repeat is " "",
  .formats 4 "dot_matches_newline is " ""
]

def wrongAssumptionOrder : List AssumptionLine := [
  .fixed "regexes use full-string matching semantics",
  .formats 0 "alphabet mode is " "",
  .formats 3 "max_repeat is " "",
  .formats 2 "timeout is " " ms",
  .formats 1 "NFA and product-state limit is " "",
  .formats 4 "dot_matches_newline is " ""
]

/-- Rust fmt's scalar spelling and allocation behavior supply the calls in
    this extracted formatting pipeline. The field order and literals are
    checked from the body independently of the logical JSON emitter. -/
theorem pinned_assumptions_exact (cfg : Settings) :
    runAssumptions pinnedAssumptions cfg = assumptionStrings cfg := by
  simp only [runAssumptions, pinnedAssumptions, assumptionStrings, assumptionTexts,
    renderAssumption, formatSetting, List.map_cons, List.map_nil, Function.comp_apply,
    show lit "" = [] from rfl, List.append_nil]

end RegexRel.MatchRelA4BaseReport
