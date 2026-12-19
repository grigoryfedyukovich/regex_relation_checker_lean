module

public import RegexRel.MatchRelG3CliEndpointStartup

@[expose] public section
namespace RegexRel.MatchRelG3CliEndpoint

open MatchRelG3ConfigFile (Services Failure)
open MatchRelG3Config (capturedValidation capturedProjection)
open MatchConfig (Checked request)
open RegexConfig (Config applyOverrides)

theorem Input.resolve_after_file (input : Input) (services : Services I S) {raw : Config}
    (loaded : MatchRelG3ConfigFile.loadConfig services wordMax input.options.explicit = .ok raw) :
    input.resolve services =
      (RegexConfig.validate (applyOverrides raw input.options.flags.overrides)).mapError Failure.validation := by
  unfold Input.resolve MatchRelG3ConfigFile.resolve
  rw [loaded]
  change (capturedValidation.run (capturedProjection.run input.options.flags.overrides raw)).mapError
    Failure.validation = _
  rw [MatchRelG3Config.captured_validation, MatchRelG3Config.captured_projection]

theorem Input.resolve_stops_on_file (input : Input) (services : Services I S) {err : Failure I S}
    (failed : MatchRelG3ConfigFile.loadConfig services wordMax input.options.explicit = .error err) :
    input.resolve services = .error err := by
  unfold Input.resolve MatchRelG3ConfigFile.resolve
  rw [failed]
  rfl

theorem Input.resolved_source (input : Input) (services : Services I S) (format : Format I S)
    (stateSlots edgeSlots : Nat) {cfg : Checked} {header : ByteArray}
    (started : input.startup services format stateSlots edgeSlots = .ok (cfg, header)) :
    ∃ raw, MatchRelG3ConfigFile.loadConfig services wordMax input.options.explicit = .ok raw ∧
      cfg.val = applyOverrides raw input.options.flags.overrides := by
  rw [input.startup_exact] at started
  have checked := (MatchConfig.startup_ok ..).mp started
  have effective := (MatchConfig.check_ok ..).mp checked.1
  have readTyped := input.resolves_effective services stateSlots edgeSlots
  have resolves : (input.resolve services).mapError Failure.toTyped = .ok cfg.val :=
    readTyped.trans effective
  cases read : MatchRelG3ConfigFile.loadConfig services wordMax input.options.explicit with
  | error err =>
    have stopped := input.resolve_stops_on_file services read
    rw [stopped] at resolves
    contradiction
  | ok raw =>
    rw [input.resolve_after_file services read] at resolves
    refine ⟨raw, rfl, ?_⟩
    cases validated : RegexConfig.validate (applyOverrides raw input.options.flags.overrides) with
    | error err => rw [validated] at resolves; contradiction
    | ok value =>
      rw [validated] at resolves
      exact (Except.ok.inj resolves).symm.trans
        ((RegexConfig.validate_exact _ _).mp validated).2

/-- The path, effective override fields, public request, and validated CI exit
all derive from the same captured CLI inputs. The backend selection is
tracked separately from TOML/override values. -/
theorem Input.request_from_raw (input : Input) (services : Services I S) (format : Format I S)
    (stateSlots edgeSlots : Nat) {cfg : Checked} {header : ByteArray}
    (started : input.startup services format stateSlots edgeSlots = .ok (cfg, header)) :
    let job := input.job services stateSlots edgeSlots
    let q := request job cfg
    ∃ raw, MatchRelG3ConfigFile.loadConfig services wordMax input.options.explicit = .ok raw ∧
      q.pattern = input.pattern ∧ q.subject = input.subject ∧
      q.policy.alphabet = input.options.flags.alphabet.getD raw.alphabet ∧
      q.policy.dotMatchesNewline = input.options.flags.dot.getD raw.dotMatchesNewline ∧
      q.policy.maxRepeat = (input.options.flags.repetition.map UInt64.toNat).getD raw.maxRepeat ∧
      q.cap = (input.options.flags.states.map UInt64.toNat).getD raw.maxProductStates ∧
      q.deadline = (input.options.flags.timeout.map UInt64.toNat).getD raw.timeoutMs ∧
      ((MatchConfig.policy cfg job.rule).value : Int) =
        (input.options.flags.exit.map Int32.toInt).getD raw.ciExitCode := by
  obtain ⟨raw, loaded, effective⟩ := input.resolved_source services format stateSlots edgeSlots started
  refine ⟨raw, loaded, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change cfg.val.alphabet = _; rw [effective]; rfl
  · change cfg.val.dotMatchesNewline = _; rw [effective]; rfl
  · change cfg.val.maxRepeat = _; rw [effective]; rfl
  · change cfg.val.maxProductStates = _; rw [effective]; rfl
  · change cfg.val.timeoutMs = _; rw [effective]; rfl
  · change (cfg.val.ciExitCode.toNat : Int) = _
    rw [Int.toNat_of_nonneg (le_trans (by decide : (0 : Int) ≤ 1) cfg.property.1.1), effective]
    rfl

end RegexRel.MatchRelG3CliEndpoint
