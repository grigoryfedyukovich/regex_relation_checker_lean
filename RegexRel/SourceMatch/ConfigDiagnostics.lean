module

public import RegexRel.SourceMatch.Config

@[expose] public section
namespace RegexRel.SourceMatch.Config

open MatchRelG3CliEndpoint (Input Format wordMax)
open MatchRelG3ConfigFile (Services Failure ParseFailure Slot Keys readSlot visit deserialize)
open MatchRelG3Config (capturedValidation executableDisplay)
open MatchCLI (Process utf)
open MatchJSON (lit)

/-- Only visitor errors can reach Parse(field). In particular no validation
code can be mistaken for a TOML diagnostic by Failure.toTyped. -/
def FieldError : RegexConfig.Error → Prop
  | .wrongType _ | .numericRange _ | .unknownKey _ | .duplicateKey _ => True
  | _ => False

theorem read_slot_error (w : Nat) (slot : Slot) (key : String) (value : RegexConfig.Value)
    (base : RegexConfig.Config) {e} (failed : readSlot w slot key value base = .error e) :
    FieldError e := by
  cases slot <;> cases value <;>
    simp [readSlot, RegexConfig.readNat, Except.bind, Bind.bind] at failed <;>
    (try split_ifs at failed) <;> first | contradiction | (obtain rfl := Except.error.inj failed; trivial) | (subst e; trivial)

theorem visitor_error (keys : Keys) (w : Nat) (base : RegexConfig.Config) (seen : List String)
    (entries : MatchRelG3ConfigFile.Entries) {e}
    (failed : visit keys w base seen entries = .error e) : FieldError e := by
  induction entries generalizing base seen with
  | nil => contradiction
  | cons field rest ih =>
    obtain ⟨name, value⟩ := field
    rw [visit] at failed
    cases key : keys.lookup name with
    | none => simp [key] at failed; subst e; trivial
    | some slot =>
      simp only [key] at failed
      split at failed
      · obtain rfl := Except.error.inj failed
        trivial
      · cases result : readSlot w slot name value base with
        | error error =>
          rw [result] at failed
          obtain rfl := Except.error.inj failed
          exact read_slot_error _ _ _ _ _ result
        | ok newer =>
          rw [result] at failed
          exact ih newer (name :: seen) failed

def inputFailure (detail : String) : Process :=
  ⟨2, ByteArray.empty, utf (lit "configuration error: " ++ lit detail ++ ['\n'])⟩

def readFailure (fmt : Format I S) (path : String) (e : I) : Process :=
  inputFailure ("failed to read configuration " ++ path ++ ": " ++ fmt.io e)

def parseFailure (fmt : Format I S) (path : String) (e : ParseFailure S) : Process :=
  inputFailure ("invalid configuration " ++ path ++ ": " ++ fmt.toml e)

theorem reject_field (fmt : Format I S) (path contents : String) (e : RegexConfig.Error)
    (field : FieldError e) :
    rejected fmt (.parse path (.field contents e)) = parseFailure fmt path (.field contents e) := by
  cases e <;> first | rfl | contradiction

/-- An explicit file takes precedence even if unreadable. A local file
takes precedence only on a successful is_file probe. -/
def Chosen (input : Input) (fs : Services I S) (path : String) : Prop :=
  input.options.explicit = some path ∨
    (input.options.explicit = none ∧ fs.isFile "regexrel.toml" = true ∧ path = "regexrel.toml")

theorem chosen_eq (input : Input) (fs : Services I S) (path : String)
    (chosen : Chosen input fs path) :
    (load fs input.options.explicit).result = (loadPath fs path).result := by
  rcases chosen with h | ⟨h, present, rfl⟩
  · rw [h]; rfl
  · rw [h, present_local fs present]

theorem file_precedes_validation (input : Input) (fs : Services I S) (fmt : Format I S)
    {e} (bad : (load fs input.options.explicit).result = .error e) :
    startup input fs fmt = .error (rejected fmt e) := by
  unfold startup resolved
  rw [bad]
  rfl

theorem read_diagnostic (input : Input) (fs : Services I S) (fmt : Format I S) (path : String)
    (chosen : Chosen input fs path) {e} (bad : fs.readText path = .error e) :
    startup input fs fmt = .error (readFailure fmt (fs.displayPath path) e) := by
  have stopped := chosen_eq input fs path chosen
  rw [read_stops fs path bad] at stopped
  rw [file_precedes_validation input fs fmt (e := .read (fs.displayPath path) e) stopped]
  rfl

theorem document_diagnostic (input : Input) (fs : Services I S) (fmt : Format I S)
    (path contents : String) (chosen : Chosen input fs path) {e}
    (read : fs.readText path = .ok contents) (bad : fs.entries contents = .error e) :
    startup input fs fmt = .error (parseFailure fmt (fs.displayPath path) (.document e)) := by
  have stopped := chosen_eq input fs path chosen
  rw [document_stops fs path contents read bad] at stopped
  rw [file_precedes_validation input fs fmt (e := .parse (fs.displayPath path) (.document e)) stopped]
  rfl

theorem field_diagnostic (input : Input) (fs : Services I S) (fmt : Format I S)
    (path contents : String) (chosen : Chosen input fs path) {fields e}
    (read : fs.readText path = .ok contents) (parsed : fs.entries contents = .ok fields)
    (bad : deserialize wordMax fields = .error e) :
    startup input fs fmt = .error (parseFailure fmt (fs.displayPath path) (.field contents e)) := by
  have stopped := chosen_eq input fs path chosen
  rw [field_stops fs path contents read parsed bad] at stopped
  rw [← reject_field fmt _ _ e (visitor_error _ _ _ _ _ bad)]
  exact file_precedes_validation input fs fmt stopped

/-- Configuration validation wins over a potential print-config failure.
The four source error messages below are fixed even under arbitrary
OS and TOML Display implementations. -/
def afterWrites (printConfig : Bool) (v : RegexConfig.Config) :
    Except Process (MatchRelG3RawNfa.NativeConfig × ByteArray) :=
  if ¬ (1 ≤ v.ciExitCode ∧ v.ciExitCode ≤ 255) then
    .error (inputFailure "ci_exit_code must be between 1 and 255")
  else if v.maxProductStates = 0 then
    .error (inputFailure "max_product_states must be greater than zero")
  else if v.maxRepeat = 0 then
    .error (inputFailure "max_repeat must be greater than zero")
  else if v.timeoutMs = 0 then
    .error (inputFailure "timeout_ms must be greater than zero")
  else (executableDisplay printConfig v).map fun bytes => (native v, bytes)

theorem validation_order (input : Input) (fs : Services I S) (fmt : Format I S) {raw}
    (loaded : (load fs input.options.explicit).result = .ok raw) :
    startup input fs fmt = afterWrites input.options.printConfig (writes input.options.flags raw) := by
  unfold startup resolved
  rw [loaded]
  simp only [Except.bind, MatchRelG3Config.captured_validation, RegexConfig.validate, afterWrites]
  generalize writes input.options.flags raw = v
  by_cases exit : 1 ≤ v.ciExitCode ∧ v.ciExitCode ≤ 255
  · by_cases states : v.maxProductStates = 0
    · simp only [exit, states, ↓reduceIte]; rfl
    · by_cases repetition : v.maxRepeat = 0
      · simp only [exit, states, repetition, ↓reduceIte]; rfl
      · by_cases timeout : v.timeoutMs = 0 <;>
          simp only [exit, states, repetition, timeout, ↓reduceIte] <;> rfl
  · simp only [exit, not_false_eq_true, ↓reduceIte]; rfl

theorem rendering_only_after_validation (input : Input) (fs : Services I S)
    (fmt : Format I S) {v exit} (validated : resolved input fs = .ok v) :
    startup input fs fmt = .error exit ↔
      input.options.printConfig = true ∧
      (2^63 ≤ v.maxProductStates ∨ 2^63 ≤ v.timeoutMs ∨ 2^63 ≤ v.maxRepeat) ∧
      exit = MatchConfig.renderFailure := by
  rw [startup_error_iff, ← MatchConfig.unprintable, ← MatchConfig.display_error,
    ← MatchRelG3Config.executable_display_eq]
  simp [validated]

theorem no_print (input : Input) (fs : Services I S) (fmt : Format I S)
    {v} (validated : resolved input fs = .ok v) (skipPrint : input.options.printConfig = false) :
    startup input fs fmt = .ok (native v, ByteArray.empty) := by
  unfold startup
  rw [validated, skipPrint]
  rfl

end RegexRel.SourceMatch.Config
