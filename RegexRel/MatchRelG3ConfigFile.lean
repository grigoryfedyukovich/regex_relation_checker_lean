module

public import RegexRel.MatchRelG3ConfigFileVisitor

@[expose] public section
namespace RegexRel.MatchRelG3ConfigFile

open RegexConfig (Config Error Overrides Value)
open MatchRelG3Config (captured capturedValidation capturedProjection)

inductive ParseFailure (SyntaxError : Type) where
  | document (error : SyntaxError)
  | field (input : String) (error : Error)

inductive Failure (IoError SyntaxError : Type) where
  | read (path : String) (source : IoError)
  | parse (path : String) (source : ParseFailure SyntaxError)
  | validation (error : Error)

abbrev Entries := List (String × Value)

/-- Rust calls `is_file`, `read_to_string`, `Path::display`, and the tokenizing
portion of TOML decoding at these boundaries. Only the selected load is used. -/
structure Services (IoError SyntaxError : Type) where
  isFile : String → Bool
  readText : String → Except IoError String
  entries : String → Except SyntaxError Entries
  displayPath : String → String

def parseRaw (services : Services I S) (wordMax : Nat) (contents : String) :
    Except (ParseFailure S) Config := do
  let fields ← (services.entries contents).mapError ParseFailure.document
  (deserialize wordMax fields).mapError (ParseFailure.field contents)

def loadRaw (services : Services I S) (wordMax : Nat) (path : String) :
    Except (Failure I S) Config := do
  let contents ← (services.readText path).mapError (Failure.read (services.displayPath path))
  (parseRaw services wordMax contents).mapError (Failure.parse (services.displayPath path))

def loadConfig (services : Services I S) (wordMax : Nat) (explicit : Option String) :
    Except (Failure I S) Config :=
  match explicit with
  | some path => loadRaw services wordMax path
  | none =>
    if services.isFile captured.localFile then loadRaw services wordMax captured.localFile
    else .ok captured.defaults

def resolve (services : Services I S) (wordMax : Nat) (explicit : Option String) (flags : Overrides) :
    Except (Failure I S) Config :=
  (loadConfig services wordMax explicit).bind fun conf =>
    (capturedValidation.run (capturedProjection.run flags conf)).mapError Failure.validation

def Failure.toTyped : Failure I S → Error
  | .read _ _ => .read
  | .parse _ (.document _) => .malformedFile
  | .parse _ (.field _ error) => error
  | .validation error => error

def Services.typedFiles (services : Services I S) (explicit : Option String) : MatchConfig.Files :=
  ⟨explicit, services.isFile captured.localFile, fun p => do
    let contents ← (services.readText p).mapError (fun _ => Error.read)
    (services.entries contents).mapError (fun _ => Error.malformedFile)⟩

theorem raw_load_exact (services : Services I S) (wordMax : Nat) (path : String) :
    (loadRaw services wordMax path).mapError Failure.toTyped =
      RegexConfig.loadRaw wordMax ((services.typedFiles (some path)).read path) := by
  unfold loadRaw
  change _ = RegexConfig.loadRaw wordMax (do
    let contents ← (services.readText path).mapError (fun _ => Error.read)
    (services.entries contents).mapError (fun _ => Error.malformedFile))
  cases services.readText path with
  | error _ => rfl
  | ok contents =>
    change ((parseRaw services wordMax contents).mapError
      (Failure.parse (services.displayPath path))).mapError Failure.toTyped =
        RegexConfig.loadRaw wordMax ((services.entries contents).mapError (fun _ => Error.malformedFile))
    unfold parseRaw
    cases services.entries contents with
    | error _ => rfl
    | ok entries =>
      change (((deserialize wordMax entries).mapError (ParseFailure.field contents)).mapError
        (Failure.parse (services.displayPath path))).mapError Failure.toTyped =
        RegexConfig.loadRaw wordMax (.ok entries)
      rw [captured_deserialize_exact]
      cases RegexConfig.loadRaw wordMax (.ok entries) <;> rfl

theorem load_config_exact (services : Services I S) (wordMax : Nat) (explicit : Option String) :
    (loadConfig services wordMax explicit).mapError Failure.toTyped =
      MatchRelG3Config.executableLoad wordMax (services.typedFiles explicit) := by
  cases explicit with
  | some path => exact raw_load_exact services wordMax path
  | none =>
    cases localPresent : services.isFile captured.localFile with
    | false => simp only [loadConfig, MatchRelG3Config.executableLoad, Services.typedFiles, localPresent,
        Bool.false_eq_true, ↓reduceIte]; rfl
    | true =>
      simp only [loadConfig, MatchRelG3Config.executableLoad, Services.typedFiles, localPresent, ↓reduceIte]
      exact raw_load_exact services wordMax captured.localFile

theorem resolve_exact (services : Services I S) (wordMax : Nat) (explicit : Option String)
    (flags : Overrides) :
    (resolve services wordMax explicit flags).mapError Failure.toTyped =
      MatchConfig.effective wordMax (services.typedFiles explicit) flags := by
  rw [← MatchRelG3Config.executable_resolve_eq]
  unfold resolve MatchRelG3Config.executableResolve
  rw [← load_config_exact]
  cases loadConfig services wordMax explicit with
  | error _ => rfl
  | ok raw =>
    change ((capturedValidation.run (capturedProjection.run flags raw)).mapError
      (Failure.validation : Error → Failure I S)).mapError Failure.toTyped =
        capturedValidation.run (capturedProjection.run flags raw)
    cases capturedValidation.run (capturedProjection.run flags raw) <;> rfl

theorem read_failure_precedes_parse (services : Services I S) (wordMax : Nat) (path : String) (err : I)
    (observed : services.readText path = .error err) :
    loadConfig services wordMax (some path) = .error (.read (services.displayPath path) err) := by
  simp only [loadConfig, loadRaw, observed]
  rfl

theorem document_failure_preserves_payload (services : Services I S) (wordMax : Nat)
    (path contents : String) (err : S) (read : services.readText path = .ok contents)
    (parsed : services.entries contents = .error err) :
    loadConfig services wordMax (some path) = .error (.parse (services.displayPath path) (.document err)) := by
  simp only [loadConfig, loadRaw, read]
  change (parseRaw services wordMax contents).mapError _ = _
  simp only [parseRaw, parsed]
  rfl

theorem visitor_failure_preserves_document (services : Services I S) (wordMax : Nat)
    (path contents : String) (fields : Entries) (err : Error)
    (read : services.readText path = .ok contents) (parsed : services.entries contents = .ok fields)
    (rejected : deserialize wordMax fields = .error err) :
    loadConfig services wordMax (some path) =
      .error (.parse (services.displayPath path) (.field contents err)) := by
  simp only [loadConfig, loadRaw, read]
  change (parseRaw services wordMax contents).mapError _ = _
  simp only [parseRaw, parsed]
  change ((deserialize wordMax fields).mapError (ParseFailure.field contents)).mapError _ = _
  rw [rejected]
  rfl

/-- The two Display arguments are the error variant's original path and
source. Source formatting belongs to the concrete OS or TOML library. -/
def Failure.display (ioDisplay : I → String) (tomlDisplay : ParseFailure S → String)
    (external : Error → String) (error : Failure I S) : String :=
  match error with
  | .read path source => readPrefix ++ path ++ ": " ++ ioDisplay source
  | .parse path source => parsePrefix ++ path ++ ": " ++ tomlDisplay source
  | .validation e => MatchConfig.detail external e

theorem read_failure_display (services : Services I S) (wordMax : Nat) (path : String) (err : I)
    (observed : services.readText path = .error err) (ioDisplay : I → String)
    (tomlDisplay : ParseFailure S → String) (external : Error → String) :
    (loadConfig services wordMax (some path)).mapError (Failure.display ioDisplay tomlDisplay external) =
      .error ("failed to read configuration " ++ services.displayPath path ++ ": " ++ ioDisplay err) := by
  rw [read_failure_precedes_parse services wordMax path err observed]
  rfl

end RegexRel.MatchRelG3ConfigFile
