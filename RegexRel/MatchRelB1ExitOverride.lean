module

public import RegexRel.MatchConfig

@[expose] public section
namespace RegexRel.MatchRelB1

open RegexConfig
open MatchConfig (Checked Job Early startup startup_ok blocked input effective refusedProcess)

/-- Validation is ahead of display and parser dispatch. In particular an
    explicit bad exit-code override wins over every later validation defect. -/
theorem invalid_exit_override_startup (job : Job) (render : Error → String)
    (raw : Config) (code : Int)
    (loaded : loadRaw job.rs.wordMax (input job.files) = .ok raw)
    (supplied : job.flags.ciExitCode = some code)
    (invalid : code < 1 ∨ 255 < code) :
    startup render job = .error (refusedProcess render .exitCode) ∧
      ∀ (config : Checked) bytes, startup render job ≠ .ok (config, bytes) := by
  have exitInvalid : ¬ (1 ≤ (applyOverrides raw job.flags).ciExitCode ∧
      (applyOverrides raw job.flags).ciExitCode ≤ 255) := by
    simp only [applyOverrides, supplied, Option.getD_some]
    omega
  have resolved : effective job.rs.wordMax job.files job.flags = .error .exitCode := by
    simp [effective, resolve, loaded, validate, exitInvalid, bind, Except.bind]
  have refusal := (MatchConfig.effective_error ..).mp resolved
  have early : Early render job (refusedProcess render .exitCode) := .inl ⟨.exitCode, refusal, rfl⟩
  exact ⟨(MatchConfig.startup_error ..).mpr early, blocked render job _ early⟩

end RegexRel.MatchRelB1
