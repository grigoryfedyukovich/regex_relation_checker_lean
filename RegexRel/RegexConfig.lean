module

import all Batteries.Data.Except
public import RegexRel.RegexSourceLanguage

@[expose] public section

namespace RegexRel.RegexConfig

structure Config where
  alphabet : Alphabet
  maxProductStates : Nat
  timeoutMs : Nat
  maxRepeat : Nat
  dotMatchesNewline : Bool
  ciExitCode : Int
  deriving DecidableEq

def defaults : Config := ⟨.ascii, 100000, 5000, 1000, false, 10⟩

structure Overrides where
  alphabet : Option Alphabet := none
  maxProductStates : Option Nat := none
  timeoutMs : Option Nat := none
  maxRepeat : Option Nat := none
  dotMatchesNewline : Option Bool := none
  ciExitCode : Option Int := none

def applyOverrides (base : Config) (changes : Overrides) : Config :=
  ⟨changes.alphabet.getD base.alphabet, changes.maxProductStates.getD base.maxProductStates,
    changes.timeoutMs.getD base.timeoutMs, changes.maxRepeat.getD base.maxRepeat,
    changes.dotMatchesNewline.getD base.dotMatchesNewline, changes.ciExitCode.getD base.ciExitCode⟩

/-- A decoded TOML value. Decoding the TOML token stream and obtaining
these entries from the selected file are outside this interface. -/
inductive Value where
  | text (value : String)
  | integer (value : Int)
  | boolean (value : Bool)
  | other

inductive Error where
  | read | malformedFile | unknownKey (name : String) | duplicateKey (name : String)
  | wrongType (name : String) | numericRange (name : String)
  | exitCode | stateLimit | repeatLimit | timeout
  deriving DecidableEq

def readNat (maximum : Nat) (name : String) : Value → Except Error Nat
  | .integer value =>
    if 0 ≤ value ∧ value ≤ Int.ofNat maximum then .ok value.toNat else .error (.numericRange name)
  | _ => .error (.wrongType name)

def fileField (wordMax : Nat) (name : String) (value : Value) (cfg : Config) : Except Error Config := do
  match name with
  | "alphabet" =>
    match value with
    | .text "ascii" => pure {cfg with alphabet := .ascii}
    | .text "unicode" => pure {cfg with alphabet := .unicode}
    | _ => throw (.wrongType name)
  | "max_product_states" => pure {cfg with maxProductStates := ← readNat wordMax name value}
  | "timeout_ms" => pure {cfg with timeoutMs := ← readNat (2 ^ 64 - 1) name value}
  | "max_repeat" => pure {cfg with maxRepeat := ← readNat wordMax name value}
  | "dot_matches_newline" =>
    match value with
    | .boolean enabled => pure {cfg with dotMatchesNewline := enabled}
    | _ => throw (.wrongType name)
  | "ci_exit_code" =>
    match value with
    | .integer code =>
      if -(2 ^ 31 : Int) ≤ code ∧ code < 2 ^ 31 then
        pure {cfg with ciExitCode := code}
      else throw (.numericRange name)
    | _ => throw (.wrongType name)
  | _ => throw (.unknownKey name)

def fileFields (wordMax : Nat) : List (String × Value) → List String → Config → Except Error Config
  | [], _, cfg => pure cfg
  | (name, value) :: rest, seen, cfg => do
    if seen.contains name then throw (.duplicateKey name)
    let newer ← fileField wordMax name value cfg
    fileFields wordMax rest (name :: seen) newer

def loadRaw (wordMax : Nat) (file : Except Error (List (String × Value))) : Except Error Config := do
  let fields ← file
  fileFields wordMax fields [] defaults

def ValidConfig (cfg : Config) : Prop :=
  (1 ≤ cfg.ciExitCode ∧ cfg.ciExitCode ≤ 255) ∧
    0 < cfg.maxProductStates ∧ 0 < cfg.maxRepeat ∧ 0 < cfg.timeoutMs

def validate (cfg : Config) : Except Error Config :=
  if ¬ (1 ≤ cfg.ciExitCode ∧ cfg.ciExitCode ≤ 255) then .error .exitCode
  else if cfg.maxProductStates = 0 then .error .stateLimit
  else if cfg.maxRepeat = 0 then .error .repeatLimit
  else if cfg.timeoutMs = 0 then .error .timeout
  else .ok cfg

theorem validate_exact (cfg actual : Config) :
    validate cfg = .ok actual ↔ ValidConfig cfg ∧ actual = cfg := by
  by_cases exit : 1 ≤ cfg.ciExitCode ∧ cfg.ciExitCode ≤ 255
  · by_cases states : cfg.maxProductStates = 0
    · simp [validate, ValidConfig, exit, states]
    · by_cases count : cfg.maxRepeat = 0
      · simp [validate, ValidConfig, exit, states, count]
      · by_cases time : cfg.timeoutMs = 0
        · simp [validate, ValidConfig, exit, states, count, time]
        · simp [validate, ValidConfig, exit, states, count, time, Nat.pos_iff_ne_zero, eq_comm]
  · simp [validate, ValidConfig, exit]

def load (wordMax : Nat) (file : Except Error (List (String × Value))) : Except Error Config :=
  (loadRaw wordMax file).bind validate

def resolve (wordMax : Nat) (file : Except Error (List (String × Value)))
    (cli : Overrides) : Except Error Config := do
  let raw ← loadRaw wordMax file
  validate (applyOverrides raw cli)

inductive Backend where
  | automata | reversal | minimized | derivatives | antimirov | abstraction | antichain | hkc | portfolio
  deriving DecidableEq

inductive InnerBackend where
  | automata | minimized | derivatives | antimirov | antichain | hkc
  deriving DecidableEq

inductive Orientation where
  | forward | reversed | auto
  deriving DecidableEq

structure Selection where
  backend : Backend := .automata
  inner : InnerBackend := .automata
  orientation : Orientation := .forward
  deriving DecidableEq

structure Invocation where
  config : Config
  selection : Selection
  wordMax : Nat
  deriving DecidableEq

def invocation (wordMax : Nat) (file : Except Error (List (String × Value)))
    (cli : Overrides) (selection : Selection) : Except Error Invocation :=
  (resolve wordMax file cli).map (fun config => ⟨config, selection, wordMax⟩)

def sourceProfile (wordMax : Nat) (cfg : Config) : RegexSourceLanguage.Policy :=
  ⟨cfg.alphabet, cfg.dotMatchesNewline, cfg.maxRepeat, wordMax⟩

structure Resources where
  productStates : Nat
  timeoutMs : Nat
  deriving DecidableEq

def resourceProfile (cfg : Config) : Resources := ⟨cfg.maxProductStates, cfg.timeoutMs⟩

/-- Binding this record includes the full language policy and resource
configuration, plus the route selection and numeric platform bound.
Serialization and hashing are separate integration obligations. -/
def snapshotMatches (expected supplied : Invocation) : Bool := decide (expected = supplied)

theorem snapshot_exact (expected supplied : Invocation) :
    snapshotMatches expected supplied = true ↔ expected = supplied := by
  simp [snapshotMatches]

/-- A direct library value is consumed as supplied. In particular the
frontend does not add a configuration-error branch for zero resources. -/
def directSource (wordMax : Nat) (cfg : Config) (form : RegexSourceLanguage.Form) :
    Except RegexSourceLanguage.Diagnostic (PublicAst CharClass) :=
  RegexSourceLanguage.checkForm (sourceProfile wordMax cfg) form

theorem resolve_validate_contract (wordMax : Nat) (file : Except Error (List (String × Value)))
    (cli : Overrides) (selection : Selection) (effective : Invocation) :
    invocation wordMax file cli selection = .ok effective ↔
      ∃ raw, loadRaw wordMax file = .ok raw ∧ ValidConfig (applyOverrides raw cli) ∧
        effective = ⟨applyOverrides raw cli, selection, wordMax⟩ := by
  cases ran : loadRaw wordMax file with
  | error err => simp [invocation, resolve, ran, bind, Except.bind, Except.map]
  | ok raw =>
    simp only [invocation, resolve, ran, bind, Except.bind, Except.ok.injEq, exists_eq_left']
    cases checked : validate (applyOverrides raw cli) with
    | error err =>
      have invalid : ¬ ValidConfig (applyOverrides raw cli) := by
        intro valid
        have eq := (validate_exact _ _).mpr ⟨valid, rfl⟩
        rw [checked] at eq
        contradiction
      simp [invalid, Except.map]
    | ok cfg =>
      obtain ⟨valid, rfl⟩ := (validate_exact _ _).mp checked
      simp [valid, Except.map, eq_comm]

theorem effective_contract (wordMax : Nat) (file : Except Error (List (String × Value)))
    (cli : Overrides) (selection : Selection) (effective : Invocation)
    (ran : invocation wordMax file cli selection = .ok effective) :
    ValidConfig effective.config ∧ effective.selection = selection ∧ effective.wordMax = wordMax ∧
    0 < (resourceProfile effective.config).productStates ∧ 0 < (resourceProfile effective.config).timeoutMs ∧
    ∀ form, directSource wordMax effective.config form =
      RegexSourceLanguage.checkForm (sourceProfile effective.wordMax effective.config) form := by
  obtain ⟨raw, _, valid, rfl⟩ := (resolve_validate_contract _ _ _ _ _).mp ran
  exact ⟨valid, rfl, rfl, valid.2.1, valid.2.2.2, fun _ => rfl⟩

theorem override_precedence (wordMax : Nat) (file : Except Error (List (String × Value)))
    (cli : Overrides) (raw cfg : Config) (fileRan : loadRaw wordMax file = .ok raw)
    (ran : resolve wordMax file cli = .ok cfg) :
    cfg.alphabet = cli.alphabet.getD raw.alphabet ∧
    cfg.maxProductStates = cli.maxProductStates.getD raw.maxProductStates ∧
    cfg.timeoutMs = cli.timeoutMs.getD raw.timeoutMs ∧ cfg.maxRepeat = cli.maxRepeat.getD raw.maxRepeat ∧
    cfg.dotMatchesNewline = cli.dotMatchesNewline.getD raw.dotMatchesNewline ∧
    cfg.ciExitCode = cli.ciExitCode.getD raw.ciExitCode := by
  simp only [resolve, fileRan, bind, Except.bind] at ran
  obtain ⟨_, rfl⟩ := (validate_exact _ _).mp ran
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem load_is_resolve_without_overrides (wordMax : Nat) (file : Except Error (List (String × Value))) :
    load wordMax file = resolve wordMax file {} := rfl

namespace Controls

def zeroFile : Except Error (List (String × Value)) := .ok [("timeout_ms", .integer 0)]

theorem override_can_repair_raw_file :
    load (2 ^ 32 - 1) zeroFile = .error .timeout ∧
      resolve (2 ^ 32 - 1) zeroFile {timeoutMs := some 50} = .ok {defaults with timeoutMs := 50} := by
  decide +kernel

theorem unknown_key_refused_before_validation :
    loadRaw (2 ^ 32 - 1) (.ok [("timeout", .integer 9)]) = .error (.unknownKey "timeout") := by
  decide +kernel

theorem direct_source_has_no_config_validation :
    (directSource (2 ^ 32 - 1) {defaults with maxProductStates := 0} (.raw 'a')).isOk = true := by
  decide +kernel

end Controls

end RegexRel.RegexConfig
