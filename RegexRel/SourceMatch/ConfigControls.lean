module

public import RegexRel.SourceMatch.ConfigDiagnostics
public import RegexRel.SourceMatch.ConfigMetadata
public import RegexRel.MatchRelG3RawApiControls

@[expose] public section
namespace RegexRel.SourceMatch.Config.Controls

open MatchRelG3CliEndpoint (Input Options Format defaultSelection)
open MatchRelG3ConfigFile (Services)
open MatchRelG3RawNfa (NativeConfig api)
open MatchRelG3RawNfa.Controls (input files formatter samples timing payload noBudget noCap badCI)
open MatchRelM3Coverage (resources)
open MatchRelG3Dispatch (capturedFactory factoryAutomataToDerivative factorySwappedSubject)
open MatchRelG3Config (capturedValidation stateWriteChanged exitUpperChanged)
open MatchRelG3Orientation (captured resetForward)

def command (opts : Options) : Input := ⟨opts, "a", "ba", by decide, by decide⟩

def observe (cfg : NativeConfig) (pattern subject : String) :=
  (cfg.values, pattern, subject)

theorem default_forward :
    forward (command {}) files formatter observe =
      .ok (ByteArray.empty, some (RegexConfig.defaults, "a", "ba")) := by
  exact forward_ok (command {}) files formatter observe (cfg := {}) rfl rfl rfl

def selected : Services Unit Unit where
  isFile path := path == "regexrel.toml"
  readText path := if path = "missing" then .error () else .ok path
  entries contents :=
    if contents = "regexrel.toml" then .ok [("alphabet", .text "unicode")]
    else if contents = "duplicate" then
      .ok [("max_repeat", .integer 1), ("max_repeat", .boolean false)]
    else .ok [("max_product_states", .integer 0), ("dot_matches_newline", .boolean true)]
  displayPath := id

def rescued : Input :=
  command {
    explicit := some "explicit", flags := {states := some 9}
    backend := some .automata, inner := some .automata, orientation := some .forward }

def fixed : NativeConfig := {cap := 9, dot := true}

/-- A zero file limit is allowed by load_raw. Premature validation or a
write to the wrong destination would reject a successful public call. -/
theorem override_rescues :
    startup rescued selected formatter = .ok (fixed, ByteArray.empty) ∧
    forward rescued selected formatter observe =
      .ok (ByteArray.empty, some (fixed.values, "a", "ba")) ∧
    startup (command {explicit := some "explicit"}) selected formatter =
      .error (inputFailure "max_product_states must be greater than zero") ∧
    capturedValidation.run (stateWriteChanged.run rescued.options.flags.overrides
      {RegexConfig.defaults with maxProductStates := 0, dotMatchesNewline := true}) =
        .error .stateLimit := by
  exact ⟨rfl, forward_ok _ _ _ _ (cfg := fixed) rfl rfl rfl, rfl, rfl⟩

theorem file_failure_priority :
    startup (command {explicit := some "missing", flags := {exit := some 0}}) selected formatter =
      .error (readFailure formatter "missing" ()) ∧
    startup (command {explicit := some "duplicate", flags := {exit := some 0}}) selected formatter =
      .error (parseFailure formatter "duplicate" (.field "duplicate" (.duplicateKey "max_repeat"))) := by
  constructor
  · exact read_diagnostic _ _ _ "missing" (.inl rfl) (e := ()) rfl
  · exact field_diagnostic _ _ _ "duplicate" "duplicate" (.inl rfl)
      (fields := [("max_repeat", .integer 1), ("max_repeat", .boolean false)])
      (e := .duplicateKey "max_repeat") rfl rfl rfl

theorem beyond_signed_limit :
    startup (command {flags := {timeout := some 18446744073709551615}}) files formatter =
      .ok ({deadline := 18446744073709551615}, ByteArray.empty) ∧
    startup (command {flags := {timeout := some 18446744073709551615}, printConfig := true})
      files formatter = .error MatchConfig.renderFailure ∧
    startup (command {
        flags := {timeout := some 18446744073709551615, repetition := some 0}
        printConfig := true }) files formatter =
      .error (inputFailure "max_repeat must be greater than zero") := by
  refine ⟨rfl, ?_, rfl⟩
  apply (rendering_only_after_validation _ _ _
    (v := {RegexConfig.defaults with timeoutMs := 18446744073709551615}) rfl).mpr
  exact ⟨rfl, .inr (.inl (by decide)), rfl⟩

theorem changed_exit_bound :
    startup (input {ciExit := 255}) files formatter = .ok ({ciExit := 255}, ByteArray.empty) ∧
    exitUpperChanged.run ({ciExit := 255} : NativeConfig).values = .error .exitCode :=
  ⟨rfl, rfl⟩

/-- For a fully specified record and no file, every valid raw record enters
analysis with *the same* record, including the largest usize values. -/
theorem all_flags (cfg : NativeConfig) :
    startup (input cfg) files formatter = .ok (cfg, ByteArray.empty) ↔
      RegexConfig.ValidConfig cfg.values := by
  rw [startup_iff]
  constructor
  · rintro ⟨⟨_, _, _, valid⟩, _⟩
    exact valid
  · intro valid
    exact ⟨⟨RegexConfig.defaults, rfl, rfl, valid⟩, rfl⟩

/-- The same zero budgets and invalid CI fixture that produce library results
are rejected at the CLI boundary before the continuation can run. -/
theorem raw_and_cli_separate (k : NativeConfig → String → String → α) :
    payload (api resources samples timing noBudget "a" "a") =
      some (.unknown, "match.timeout", 1, 0, none) ∧
    forward (input noBudget) files formatter k =
      .error (inputFailure "max_product_states must be greater than zero") ∧
    payload (api resources samples timing noCap "a" "a") =
      some (.unknown, "match.state_limit", 1, 1, none) ∧
    forward (input noCap) files formatter k =
      .error (inputFailure "max_product_states must be greater than zero") ∧
    payload (api resources samples timing badCI "a" "a") =
      some (.yes, "match.yes", 2, 1, some ⟨"a", "in_language", 1⟩) ∧
    forward (input badCI) files formatter k =
      .error (inputFailure "ci_exit_code must be between 1 and 255") ∧
    forward (input {deadline := 0}) files formatter k =
      .error (inputFailure "timeout_ms must be greater than zero") := by
  obtain ⟨_, timeout, limited, yes⟩ := MatchRelG3RawNfa.Controls.raw_counterexamples
  exact ⟨timeout, forward_error _ _ _ _ rfl, limited, forward_error _ _ _ _ rfl,
    yes, forward_error _ _ _ _ rfl, forward_error _ _ _ _ rfl⟩

/-- Isolate the deadline boundary from the already inserted seed. The
raw run times out before visiting a transition despite sufficient cap. -/
theorem zero_deadline_only :
    payload (api resources samples timing {cap := 2, deadline := 0} "a" "a") =
      some (.unknown, "match.timeout", 1, 0, none) ∧
    startup (input {cap := 2, deadline := 0}) files formatter =
      .error (inputFailure "timeout_ms must be greater than zero") := by
  refine ⟨?_, rfl⟩
  rw [MatchRelG3RawNfa.Controls.fixture_report {cap := 2, deadline := 0} "a"
    MatchRelG3RawNfa.Controls.timeout rfl (by decide) (by with_unfolding_all rfl) (by decide)]
  rfl

/-- In a file-wins mutant, applying the selected document after flags
would reset the corrected cap to zero. -/
theorem precedence_mutation :
    startup rescued selected formatter = .ok (fixed, ByteArray.empty) ∧
    RegexConfig.fileFields MatchRelG3CliEndpoint.wordMax
        [("max_product_states", .integer 0), ("dot_matches_newline", .boolean true)]
        [] (writes rescued.options.flags RegexConfig.defaults) =
      .ok {fixed.values with maxProductStates := 0} ∧
    capturedValidation.run {fixed.values with maxProductStates := 0} = .error .stateLimit :=
  ⟨rfl, rfl, rfl⟩

theorem noncanonical_selections :
    forward (command {}) selected formatter observe = .ok (ByteArray.empty, none) ∧
    forward (command {orientation := some .auto}) files formatter observe = .ok (ByteArray.empty, none) ∧
    forward (command {inner := some .hkc}) files formatter observe = .ok (ByteArray.empty, none) ∧
    forward (command {backend := some .reversal}) files formatter observe = .ok (ByteArray.empty, none) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem dispatch_mutations :
    capturedFactory.matchCall defaultSelection "a" "ba" ≠
      factoryAutomataToDerivative.matchCall defaultSelection "a" "ba" ∧
    capturedFactory.matchCall defaultSelection "a" "ba" ≠
      factorySwappedSubject.matchCall defaultSelection "a" "ba" ∧
    captured.clear false .forward (some ()) ≠ resetForward.clear false .forward (some ()) := by
  decide

theorem metadata_mutations (cfg : NativeConfig) :
    (orientedRuntime cfg .forward none).orientation ≠ (orientedRuntime cfg .auto none).orientation ∧
    (orientedRuntime cfg .forward none).selection ≠
      (orientedRuntime cfg .forward (some .backend)).selection := by
  constructor
  · exact (by decide : ("forward" : String) ≠ "auto")
  · intro h
    cases h

end RegexRel.SourceMatch.Config.Controls
