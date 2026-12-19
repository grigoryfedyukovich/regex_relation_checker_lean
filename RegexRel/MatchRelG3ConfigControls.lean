module

public import RegexRel.MatchRelG3ConfigRefine

@[expose] public section
namespace RegexRel.MatchRelG3Config

open RegexConfig (Config)

def zeroState : Config := {captured.defaults with maxProductStates := 0}

def paths : Files Unit Unit where
  isFile path := path == "regexrel.toml"
  read path := if path = "explicit" ∨ path = "regexrel.toml" then .ok path else .error ()
  decode text := if text = "explicit" then .ok zeroState else
    if text = "regexrel.toml" then .ok {captured.defaults with alphabet := .unicode} else .error ()
  displayPath := id

def display : Display Unit Unit Unit where
  error _ := "config failed"
  render cfg := if cfg.alphabet = .ascii then .ok "ascii header" else .error ()
  renderError _ := "render failed"

theorem captured_validation_priorities :
    capturedValidation.run ⟨.ascii, 0, 0, 0, false, 0⟩ = .error .exitCode ∧
    capturedValidation.run ⟨.ascii, 0, 0, 0, false, 1⟩ = .error .stateLimit ∧
    capturedValidation.run ⟨.ascii, 1, 0, 0, false, 1⟩ = .error .repeatLimit ∧
    capturedValidation.run ⟨.ascii, 1, 0, 1, false, 1⟩ = .error .timeout ∧
    capturedValidation.run ⟨.ascii, 1, 1, 1, false, 255⟩ =
      .ok ⟨.ascii, 1, 1, 1, false, 255⟩ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem captured_typed_startup_controls :
    captured.startup paths display (some "explicit") {maxProductStates := some 3} true =
      .ok ({zeroState with maxProductStates := 3}, "ascii header" ++ "\n") ∧
    captured.startup paths display (some "explicit") {} false =
      .error (2, "configuration error: " ++ "config failed") ∧
    captured.prepare paths (some "missing") {} = .error (.read "missing" ()) ∧
    captured.startup paths display none {} true =
      .error (3, "internal error while rendering configuration: " ++ "render failed") ∧
    captured.startup paths display none {} false =
      .ok ({captured.defaults with alphabet := .unicode}, "") := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem captured_configuration_mutations :
    exitUpperChanged.run {captured.defaults with ciExitCode := 255} = .error .exitCode ∧
    stateReadChanged.run zeroState = .ok zeroState ∧
    repeatThresholdChanged.run {captured.defaults with maxRepeat := 1} = .error .repeatLimit ∧
    stateWriteChanged.run {maxProductStates := some 9} captured.defaults =
      {captured.defaults with maxRepeat := 9} ∧
    unicodeMapsToAscii.run {alphabet := some .unicode} captured.defaults = captured.defaults := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end RegexRel.MatchRelG3Config
