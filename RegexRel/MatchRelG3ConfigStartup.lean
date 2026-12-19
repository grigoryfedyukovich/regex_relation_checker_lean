module

public import RegexRel.MatchRelG3ConfigRefine

@[expose] public section
namespace RegexRel.MatchRelG3Config

open RegexConfig (Config Overrides Error)
open MatchConfig (Job Checked)
open MatchCLI (Process utf)
open MatchJSON (lit)

/-- The checked path selection specialized to typed, decoded file entries.
The decoding service at this boundary supplies entries or its typed error. -/
def executableLoad (wordMax : Nat) (files : MatchConfig.Files) : Except Error Config :=
  match files.explicit with
  | some path => RegexConfig.loadRaw wordMax (files.read path)
  | none =>
    if files.localFile then RegexConfig.loadRaw wordMax (files.read captured.localFile)
    else .ok captured.defaults

theorem executable_load_eq (wordMax : Nat) (files : MatchConfig.Files) :
    executableLoad wordMax files = RegexConfig.loadRaw wordMax (MatchConfig.input files) := by
  obtain ⟨explicit, localFile, read⟩ := files
  cases explicit <;> cases localFile <;> rfl

def executableResolve (wordMax : Nat) (files : MatchConfig.Files) (flags : Overrides) : Except Error Config :=
  (executableLoad wordMax files).bind fun config =>
    capturedValidation.run (capturedProjection.run flags config)

theorem executable_resolve_eq (wordMax : Nat) (files : MatchConfig.Files) (flags : Overrides) :
    executableResolve wordMax files flags = MatchConfig.effective wordMax files flags := by
  unfold executableResolve MatchConfig.effective RegexConfig.resolve
  simp only [executable_load_eq, captured_validation, captured_projection]
  rfl

def executableCheck (wordMax : Nat) (files : MatchConfig.Files) (flags : Overrides) : Except Error Checked :=
  match execution : executableResolve wordMax files flags with
  | .error err => .error err
  | .ok config =>
    .ok ⟨config, MatchConfig.valid_of_ok ((executable_resolve_eq wordMax files flags).symm.trans execution)⟩

theorem executable_check_eq (wordMax : Nat) (files : MatchConfig.Files) (flags : Overrides) :
    executableCheck wordMax files flags = MatchConfig.check wordMax files flags := by
  unfold executableCheck MatchConfig.check
  split <;> split
  all_goals
    rename_i left executed right checked
    have agrees := executed.symm.trans ((executable_resolve_eq wordMax files flags).trans checked)
    cases agrees
  all_goals rfl

def executableRejection (ext : Error → String) (err : Error) : Process :=
  ⟨captured.inputExit, ByteArray.empty,
    utf (lit captured.inputPrefix ++ lit (MatchConfig.detail ext err) ++ lit captured.newline)⟩

theorem executable_rejection_eq (ext : Error → String) (err : Error) :
    executableRejection ext err = MatchConfig.refusedProcess ext err := rfl

/-- The existing typed TOML serialization model supplies the header bytes.
The captured print-config branch supplies the gate, exit code and diagnostic. -/
def executableDisplay (enabled : Bool) (config : Config) : Except Process ByteArray :=
  if enabled then
    if MatchConfig.Printable config then .ok (utf (MatchConfig.header config))
    else .error ⟨captured.renderingExit, ByteArray.empty,
      utf (lit captured.renderingPrefix ++ lit "out-of-range value for u64 type" ++ lit captured.newline)⟩
  else .ok ByteArray.empty

theorem executable_display_eq (enabled : Bool) (config : Config) :
    executableDisplay enabled config = MatchConfig.display enabled config := by
  unfold executableDisplay MatchConfig.display
  rfl

theorem captured_print_config_bytes (config : Config) (serialized : String)
    (printable : MatchConfig.Printable config)
    (serialization : lit serialized ++ lit captured.newline = MatchConfig.header config) :
    executableDisplay true config = .ok (utf (lit serialized ++ lit captured.newline)) := by
  unfold executableDisplay
  rw [ite_eq_left (show true = true by rfl), ite_eq_left printable, serialization]

/-- Replacement for the existing executable startup at the typed file
boundary. The validation result supplies the erased proof in Checked. -/
def executableStartup (ext : Error → String) (job : Job) : Except Process (Checked × ByteArray) :=
  match executableCheck job.rs.wordMax job.files job.flags with
  | .error err => .error (executableRejection ext err)
  | .ok config => (executableDisplay job.showConfig config.val).map (fun header => (config, header))

theorem executable_startup_eq (ext : Error → String) (job : Job) :
    executableStartup ext job = MatchConfig.startup ext job := by
  unfold executableStartup MatchConfig.startup MatchConfig.resolveJob
  simp only [executable_check_eq, executable_rejection_eq, executable_display_eq]
  rfl

end RegexRel.MatchRelG3Config
