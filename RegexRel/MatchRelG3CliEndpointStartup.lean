module

public import RegexRel.MatchRelG3CliEndpointInput
public import RegexRel.MatchArena

@[expose] public section
namespace RegexRel.MatchRelG3CliEndpoint

open MatchRelG3ConfigFile (Services Failure ParseFailure)
open MatchConfig (Checked)
open MatchCLI (Process)
open RegexConfig (Config Error)

/-- Only source-error Display is external. The pinned program owns the outer
configuration error text, stream, exit and path/source ordering. -/
structure Format (IoError SyntaxError : Type) where
  io : IoError → String
  toml : ParseFailure SyntaxError → String

def Input.resolve (input : Input) (services : Services I S) : Except (Failure I S) Config :=
  MatchRelG3ConfigFile.resolve services wordMax input.options.explicit input.options.flags.overrides

theorem Input.resolves_effective (input : Input) (services : Services I S)
    (stateSlots edgeSlots : Nat) :
    (input.resolve services).mapError Failure.toTyped =
      MatchConfig.effective (input.job services stateSlots edgeSlots).rs.wordMax
        (input.job services stateSlots edgeSlots).files (input.job services stateSlots edgeSlots).flags :=
  MatchRelG3ConfigFile.resolve_exact ..

def Input.errorText (input : Input) (services : Services I S) (format : Format I S) :
    Error → String :=
  fun _ => match input.resolve services with
  | .error err => err.display format.io format.toml (fun _ => "")
  | .ok _ => ""

def Input.startup (input : Input) (services : Services I S) (format : Format I S)
    (stateSlots edgeSlots : Nat) : Except Process (Checked × ByteArray) :=
  match observed : input.resolve services with
  | .error err => .error (MatchRelG3Config.executableRejection
      (fun _ => err.display format.io format.toml (fun _ => "")) err.toTyped)
  | .ok result =>
    let exactConfig := (input.resolves_effective services stateSlots edgeSlots).symm.trans
      (congrArg (Except.mapError Failure.toTyped) observed)
    let checked : Checked := ⟨result, MatchConfig.valid_of_ok exactConfig⟩
    (MatchRelG3Config.executableDisplay input.options.printConfig result).map fun header => (checked, header)

theorem Input.startup_exact (input : Input) (services : Services I S) (format : Format I S)
    (stateSlots edgeSlots : Nat) :
    input.startup services format stateSlots edgeSlots =
      MatchConfig.startup (input.errorText services format) (input.job services stateSlots edgeSlots) := by
  let j := input.job services stateSlots edgeSlots
  have effective := input.resolves_effective services stateSlots edgeSlots
  change _ = MatchConfig.startup _ j
  unfold Input.startup MatchConfig.startup
  split
  · rename_i failure observed
    have failed : MatchConfig.effective j.rs.wordMax j.files j.flags = .error failure.toTyped :=
      effective.symm.trans (congrArg (Except.mapError Failure.toTyped) observed)
    have checked : MatchConfig.resolveJob j = .error failure.toTyped := by
      change MatchConfig.check j.rs.wordMax j.files j.flags = _
      unfold MatchConfig.check
      split
      · rename_i config sane
        rw [failed] at sane
        contradiction
      · rename_i error seen
        rw [failed] at seen
        exact congrArg Except.error (Except.error.inj seen).symm
    rw [checked, MatchRelG3Config.executable_rejection_eq]
    have text : input.errorText services format = (fun _ => failure.display format.io format.toml (fun _ => "")) := by
      unfold Input.errorText
      rw [observed]
    rw [text]
  · rename_i value observed
    have checked : MatchConfig.resolveJob j = .ok ⟨value, MatchConfig.valid_of_ok
        (effective.symm.trans (congrArg (Except.mapError Failure.toTyped) observed))⟩ :=
      (MatchConfig.check_ok ..).mpr (effective.symm.trans (congrArg (Except.mapError Failure.toTyped) observed))
    rw [checked, MatchRelG3Config.executable_display_eq]
    rfl

theorem Input.startup_read_failure (input : Input) (services : Services I S) (format : Format I S)
    (stateSlots edgeSlots : Nat) (path : String) (err : I)
    (givenPath : input.options.explicit = some path) (read : services.readText path = .error err) :
    input.startup services format stateSlots edgeSlots = .error
      ⟨2, ByteArray.empty, MatchCLI.utf
        (MatchJSON.lit "configuration error: " ++
          MatchJSON.lit ("failed to read configuration " ++ services.displayPath path ++ ": " ++ format.io err) ++
          ['\n'])⟩ := by
  unfold Input.startup
  have observed : input.resolve services = .error (.read (services.displayPath path) err) := by
    unfold Input.resolve MatchRelG3ConfigFile.resolve
    rw [givenPath, MatchRelG3ConfigFile.read_failure_precedes_parse services wordMax path err read]
    rfl
  split
  · rename_i failure chosen
    obtain rfl := Except.error.inj (chosen.symm.trans observed)
    rfl
  · rename_i config chosen
    rw [observed] at chosen
    contradiction

theorem Input.startup_document_failure (input : Input) (services : Services I S) (format : Format I S)
    (stateSlots edgeSlots : Nat) (path contents : String) (err : S)
    (givenPath : input.options.explicit = some path) (read : services.readText path = .ok contents)
    (parsed : services.entries contents = .error err) :
    input.startup services format stateSlots edgeSlots = .error
      ⟨2, ByteArray.empty, MatchCLI.utf
        (MatchJSON.lit "configuration error: " ++
          MatchJSON.lit ("invalid configuration " ++ services.displayPath path ++ ": " ++
            format.toml (.document err)) ++ ['\n'])⟩ := by
  unfold Input.startup
  have observed : input.resolve services = .error (.parse (services.displayPath path) (.document err)) := by
    unfold Input.resolve MatchRelG3ConfigFile.resolve
    rw [givenPath, MatchRelG3ConfigFile.document_failure_preserves_payload services wordMax path contents err read parsed]
    rfl
  split
  · rename_i failure chosen
    obtain rfl := Except.error.inj (chosen.symm.trans observed)
    rfl
  · rename_i config chosen
    rw [observed] at chosen
    contradiction

theorem Input.effective_bounds (input : Input) (services : Services I S) (format : Format I S)
    (stateSlots edgeSlots : Nat) {cfg : Checked} {header : ByteArray}
    (started : input.startup services format stateSlots edgeSlots = .ok (cfg, header)) :
    let q := MatchConfig.request (input.job services stateSlots edgeSlots) cfg
    0 < q.cap ∧ q.cap ≤ wordMax ∧ 0 < q.deadline ∧ q.deadline < 2^64 ∧
      0 < q.policy.maxRepeat ∧ q.policy.maxRepeat ≤ wordMax := by
  rw [input.startup_exact] at started
  exact MatchConfig.request_limits _ _
    (MatchArena.startup_size (platform stateSlots edgeSlots) (input.job_typed ..) started)

end RegexRel.MatchRelG3CliEndpoint
