module

public import RegexRel.MatchRelG3CliEndpointRequest
public import RegexRel.MatchRelG3RawApiCompletion

@[expose] public section
namespace RegexRel.SourceMatch.Config

open MatchRelG3CliEndpoint (Input Flags wordMax)
open MatchRelG3ConfigFile (Services Failure deserialize)
open MatchRelG3Config (captured capturedProjection capturedValidation)

/-- Calls made by main.rs::load_config and config.rs::load_raw.
The TOML service supplies ordered entries, the captured field visitor
still checks names, types, duplicate fields and numeric ranges. -/
inductive FileCall where
  | probe (path : String)
  | read (path : String)
  | parse
  | visit
  | defaults
  deriving DecidableEq

structure Load (I S : Type) where
  calls : List FileCall
  result : Except (Failure I S) RegexConfig.Config

def loadPath (fs : Services I S) (path : String) : Load I S :=
  match fs.readText path with
  | .error e => ⟨[.read path], .error (.read (fs.displayPath path) e)⟩
  | .ok contents =>
    match fs.entries contents with
    | .error e => ⟨[.read path, .parse], .error (.parse (fs.displayPath path) (.document e))⟩
    | .ok fields =>
      ⟨[.read path, .parse, .visit], (deserialize wordMax fields).mapError fun e =>
        .parse (fs.displayPath path) (.field contents e)⟩

def load (fs : Services I S) (explicit : Option String) : Load I S :=
  match explicit with
  | some path => loadPath fs path
  | none =>
    if fs.isFile "regexrel.toml" then
      let localLoad := loadPath fs "regexrel.toml"
      { localLoad with calls := .probe "regexrel.toml" :: localLoad.calls }
    else ⟨[.probe "regexrel.toml", .defaults], .ok RegexConfig.defaults⟩

theorem loadPath_eq (fs : Services I S) (path : String) :
    (loadPath fs path).result = MatchRelG3ConfigFile.loadRaw fs wordMax path := by
  unfold loadPath MatchRelG3ConfigFile.loadRaw
  cases fs.readText path with
  | error => rfl
  | ok contents =>
    change _ = (MatchRelG3ConfigFile.parseRaw fs wordMax contents).mapError _
    unfold MatchRelG3ConfigFile.parseRaw
    simp only
    cases fs.entries contents with
    | error => rfl
    | ok fields =>
      change (deserialize wordMax fields).mapError _ =
        ((deserialize wordMax fields).mapError _).mapError _
      cases deserialize wordMax fields <;> rfl

theorem load_eq (fs : Services I S) (explicit : Option String) :
    (load fs explicit).result = MatchRelG3ConfigFile.loadConfig fs wordMax explicit := by
  cases explicit with
  | some path => exact loadPath_eq fs path
  | none =>
    unfold load MatchRelG3ConfigFile.loadConfig
    rw [show captured.localFile = "regexrel.toml" from rfl]
    cases fs.isFile "regexrel.toml" with
    | false => rfl
    | true => exact loadPath_eq fs _

theorem explicit_skips_probe (fs : Services I S) (path : String) :
    (load fs (some path)).calls.head? = some (.read path) := by
  simp only [load, loadPath]
  cases fs.readText path with
  | error => rfl
  | ok contents => simp only; cases fs.entries contents <;> rfl

theorem absent_local (fs : Services I S) (absent : fs.isFile "regexrel.toml" = false) :
    load fs none = ⟨[.probe "regexrel.toml", .defaults], .ok RegexConfig.defaults⟩ := by
  simp [load, absent]

theorem present_local (fs : Services I S) (present : fs.isFile "regexrel.toml" = true) :
    load fs none = ⟨.probe "regexrel.toml" :: (loadPath fs "regexrel.toml").calls,
      (loadPath fs "regexrel.toml").result⟩ := by
  simp [load, present]

theorem read_stops (fs : Services I S) (path : String) {e : I}
    (bad : fs.readText path = .error e) :
    loadPath fs path = ⟨[.read path], .error (.read (fs.displayPath path) e)⟩ := by
  simp [loadPath, bad]

theorem document_stops (fs : Services I S) (path contents : String) {e : S}
    (read : fs.readText path = .ok contents) (bad : fs.entries contents = .error e) :
    loadPath fs path = ⟨[.read path, .parse], .error (.parse (fs.displayPath path) (.document e))⟩ := by
  simp [loadPath, read, bad]

theorem field_stops (fs : Services I S) (path contents : String) {fields e}
    (read : fs.readText path = .ok contents) (parsed : fs.entries contents = .ok fields)
    (bad : deserialize wordMax fields = .error e) :
    loadPath fs path = ⟨[.read path, .parse, .visit],
      .error (.parse (fs.displayPath path) (.field contents e))⟩ := by
  unfold loadPath
  simp only [read, parsed, bad]
  rfl

/-- In the order of the six optional stores in CLI apply_overrides. -/
def writes (flags : Flags) (raw : RegexConfig.Config) : RegexConfig.Config :=
  let c := {raw with alphabet := flags.alphabet.getD raw.alphabet}
  let c := {c with maxProductStates := (flags.states.map UInt64.toNat).getD c.maxProductStates}
  let c := {c with timeoutMs := (flags.timeout.map UInt64.toNat).getD c.timeoutMs}
  let c := {c with maxRepeat := (flags.repetition.map UInt64.toNat).getD c.maxRepeat}
  let c := {c with dotMatchesNewline := flags.dot.getD c.dotMatchesNewline}
  {c with ciExitCode := (flags.exit.map Int32.toInt).getD c.ciExitCode}

theorem writes_eq (flags : Flags) (raw : RegexConfig.Config) :
    writes flags raw = capturedProjection.run flags.overrides raw :=
  (MatchRelG3Config.captured_projection flags.overrides raw).symm

def resolved (input : Input) (fs : Services I S) : Except (Failure I S) RegexConfig.Config :=
  (load fs input.options.explicit).result.bind fun raw =>
    (capturedValidation.run (writes input.options.flags raw)).mapError Failure.validation

theorem resolved_eq (input : Input) (fs : Services I S) :
    resolved input fs = input.resolve fs := by
  unfold resolved Input.resolve MatchRelG3ConfigFile.resolve
  simp only [load_eq, writes_eq]

theorem resolved_iff (input : Input) (fs : Services I S) (v : RegexConfig.Config) :
    resolved input fs = .ok v ↔
      ∃ raw, (load fs input.options.explicit).result = .ok raw ∧
        v = writes input.options.flags raw ∧ RegexConfig.ValidConfig v := by
  unfold resolved
  cases h : (load fs input.options.explicit).result with
  | error e =>
    constructor
    · intro h; contradiction
    · rintro ⟨_, h, _⟩; contradiction
  | ok raw =>
    change (capturedValidation.run (writes input.options.flags raw)).mapError Failure.validation = _ ↔ _
    rw [MatchRelG3Config.captured_validation]
    constructor
    · intro ok
      cases good : RegexConfig.validate (writes input.options.flags raw) with
      | error e => rw [good] at ok; contradiction
      | ok value =>
        rw [good] at ok
        obtain rfl := Except.ok.inj ok
        obtain ⟨valid, eq⟩ := (RegexConfig.validate_exact ..).mp good
        exact ⟨raw, rfl, eq, eq.symm ▸ valid⟩
    · rintro ⟨other, loaded, eq, valid⟩
      obtain rfl := Except.ok.inj loaded
      rw [(RegexConfig.validate_exact _ v).mpr ⟨eq ▸ valid, eq⟩]
      rfl

end RegexRel.SourceMatch.Config
