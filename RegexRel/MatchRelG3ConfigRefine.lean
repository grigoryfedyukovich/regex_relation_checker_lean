module

public import RegexRel.MatchRelG3ConfigCaptured

@[expose] public section
namespace RegexRel.MatchRelG3Config

open RegexConfig (Config Overrides Error)

theorem captured_validation (config : Config) :
    capturedValidation.run config = RegexConfig.validate config := rfl

theorem captured_validation_success (config actual : Config) :
    capturedValidation.run config = .ok actual ↔ RegexConfig.ValidConfig config ∧ actual = config := by
  rw [captured_validation, RegexConfig.validate_exact]

theorem captured_projection (flags : Overrides) (base : Config) :
    capturedProjection.run flags base = RegexConfig.applyOverrides base flags := by
  obtain ⟨alphabet, states, timeout, count, dot, exit⟩ := flags
  cases alphabet with
  | none => rfl
  | some value => cases value <;> rfl

theorem captured_defaults : captured.defaults = RegexConfig.defaults := rfl

def Failure.project (parseError : ParseError → Error) : Failure ReadError ParseError → Error
  | .read _ _ => .read
  | .parse _ source => parseError source
  | .invalid error => error

/-- At the file boundary, the runtime selects the same explicit or local
path, and the external TOML decoder projects its decoded config or error
to the existing Lean model of the selected file. -/
structure FileAgreement (wordMax : Nat) (fs : Files ReadError ParseError) (model : MatchConfig.Files)
    (parseError : ParseError → Error) : Prop where
  localExists : fs.isFile "regexrel.toml" = model.localFile
  decoded : ∀ path, (fs.loadRaw path).mapError (Failure.project parseError) =
    RegexConfig.loadRaw wordMax (model.read path)

theorem captured_load_project {wordMax : Nat} {fs : Files ReadError ParseError} {model : MatchConfig.Files}
    {parseError : ParseError → Error} (files : FileAgreement wordMax fs model parseError) :
    (captured.load fs model.explicit).mapError (Failure.project parseError) =
      RegexConfig.loadRaw wordMax (MatchConfig.input model) := by
  cases explicit : model.explicit with
  | some path =>
    simpa only [Image.load, MatchConfig.input, MatchConfig.pathOf, explicit] using files.decoded path
  | none =>
    cases localFile : model.localFile with
    | false =>
      have absent : fs.isFile "regexrel.toml" = false := files.localExists.trans localFile
      simp [Image.load, captured, MatchConfig.input, MatchConfig.pathOf, explicit, localFile, absent,
        RegexConfig.loadRaw, RegexConfig.defaults]
      rfl
    | true =>
      have localPresent : fs.isFile "regexrel.toml" = true := files.localExists.trans localFile
      simpa [Image.load, captured, MatchConfig.input, MatchConfig.pathOf, explicit, localFile, localPresent]
        using files.decoded "regexrel.toml"

theorem captured_prepare_project {wordMax : Nat} {fs : Files ReadError ParseError} {model : MatchConfig.Files}
    {parseError : ParseError → Error} (files : FileAgreement wordMax fs model parseError) (flags : Overrides) :
    (captured.prepare fs model.explicit flags).mapError (Failure.project parseError) =
      RegexConfig.resolve wordMax (MatchConfig.input model) flags := by
  rw [RegexConfig.resolve, ← captured_load_project files, Image.prepare]
  cases loaded : captured.load fs model.explicit with
  | error err => rfl
  | ok raw =>
    change (match capturedValidation.run (capturedProjection.run flags raw) with
      | .error err => Except.error (Failure.invalid err)
      | .ok config => Except.ok config).mapError (Failure.project parseError) =
        RegexConfig.validate (RegexConfig.applyOverrides raw flags)
    rw [captured_validation, captured_projection]
    cases RegexConfig.validate (RegexConfig.applyOverrides raw flags) <;> rfl

/-- Validation sees the fully overridden value. The initial on-disk config
may contain numeric fields that would fail validation in isolation. -/
theorem captured_validate_after_overrides (fs : Files ReadError ParseError) (explicit : Option String)
    (flags : Overrides) (raw : Config) (loaded : captured.load fs explicit = .ok raw) :
    captured.prepare fs explicit flags =
      (RegexConfig.validate (RegexConfig.applyOverrides raw flags)).mapError Failure.invalid := by
  rw [Image.prepare, loaded]
  change (match capturedValidation.run (capturedProjection.run flags raw) with
      | .error err => Except.error (Failure.invalid err)
      | .ok config => Except.ok config) = _
  rw [captured_projection, captured_validation]
  cases RegexConfig.validate (RegexConfig.applyOverrides raw flags) <;> rfl

theorem captured_startup_ready (fs : Files ReadError ParseError) (display : Display ReadError ParseError RenderError)
    (explicit : Option String) (flags : Overrides) (showConfig : Bool) (config : Config)
    (ready : captured.prepare fs explicit flags = .ok config) :
    captured.startup fs display explicit flags showConfig =
      if showConfig then
        match display.render config with
        | .error error => .error (3, "internal error while rendering configuration: " ++ display.renderError error)
        | .ok header => .ok (config, header ++ "\n")
      else .ok (config, "") := by
  rw [Image.startup, ready]
  rfl

theorem captured_startup_error (fs : Files ReadError ParseError) (display : Display ReadError ParseError RenderError)
    (explicit : Option String) (flags : Overrides) (showConfig : Bool) (err : Failure ReadError ParseError)
    (failure : captured.prepare fs explicit flags = .error err) :
    captured.startup fs display explicit flags showConfig =
      .error (2, "configuration error: " ++ display.error err) := by
  rw [Image.startup, failure]
  rfl

end RegexRel.MatchRelG3Config
