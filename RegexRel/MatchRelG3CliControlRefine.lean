module

public import RegexRel.MatchRelG3CliControlCaptured
public import RegexRel.MatchConfig

@[expose] public section
namespace RegexRel.MatchRelG3CliControl

open MatchJSON (lit)
open MatchCLI (Process SyntaxError utf)
open MatchConfig (Job Checked)

def syntaxInput (err : SyntaxError) : AnalysisError :=
  .frontend ⟨.syntax, err.loc.start, err.loc.stop, err.message, some (MatchCLI.help err.advice)⟩

theorem captured_syntax_stderr (header : ByteArray) (debugArgs : List String) (err : SyntaxError) :
    captured.finish header (.error (captured.analysisError debugArgs (syntaxInput err))) =
      ⟨2, header, MatchCLI.syntaxBytes err⟩ := by
  simp only [Image.finish, Image.analysisError, captured, Image.kindName, syntaxInput,
    MatchCLI.syntaxBytes, MatchCLI.stderrText, MatchCLI.location_text, MatchCLI.syntaxPrefix,
    MatchCLI.trailer]
  congr 2
  simp only [List.append_assoc]
  rfl

theorem captured_internal_stderr (header : ByteArray) (debugArgs : List String) (message : String) :
    captured.finish header (.error (captured.analysisError debugArgs (.internal message))) =
      MatchConfig.attach header (MatchText.internal message debugArgs) := by
  simp only [Image.finish, Image.analysisError, captured, MatchConfig.attach, MatchText.internal,
    MatchText.internalText, ByteArray.append_empty]
  congr 2
  simp only [List.append_assoc]
  rfl

theorem captured_renderer_failure (header : ByteArray) (err : RunError) :
    captured.finish header (.error err) = ⟨err.code, header, utf (err.message ++ ['\n'])⟩ := rfl

/-- The pinned control chooses the renderer from the typed format field,
applies CI policy after successful publication, and preserves an already
emitted configuration header if analysis or rendering returns an error. -/
theorem captured_cli_control (calls : Calls Report) (options : Options)
    (policy : ∀ rule verdict, calls.fails rule verdict = MatchCLI.fails rule verdict) :
    captured.run calls options =
      match calls.startup with
      | .error err => some err
      | .ok (config, header) => do
        match ← calls.analyze config with
        | .error err =>
          let diagnostic := captured.analysisError calls.debugArgs err
          return ⟨diagnostic.code, header, utf (diagnostic.message ++ ['\n'])⟩
        | .ok report =>
          let rendered ← if options.json then calls.renderJson report
            else (calls.renderText options.stats report).map Except.ok
          match rendered with
          | .error err => return ⟨err.code, header, utf (err.message ++ ['\n'])⟩
          | .ok bytes =>
            return ⟨MatchCLI.exitCode (MatchConfig.policy config options.rule) (calls.verdict report),
              header ++ bytes, ByteArray.empty⟩ := by
  unfold Image.run
  cases started : calls.startup with
  | error error => rfl
  | ok startup =>
    obtain ⟨config, header⟩ := startup
    cases analyzed : calls.analyze config with
    | none => simp only [analyzed, Option.bind_eq_bind, Option.bind_none]
    | some result =>
      cases result with
      | error error => simp only [analyzed, Option.bind_eq_bind, Option.bind_some, captured_renderer_failure]
      | ok report =>
        have code : (if calls.fails options.rule (calls.verdict report)
            then UInt8.ofNat config.val.ciExitCode.toNat else captured.ordinaryExit) =
            MatchCLI.exitCode (MatchConfig.policy config options.rule) (calls.verdict report) := by
          rw [policy]
          rfl
        simp only [analyzed, Option.bind_eq_bind, Option.bind_some, Image.complete, code]
        cases options.json <;> rfl

/-- An executable entry over a typed job. Analysis and rendering own their
clocks, and their unavailable results remain outside the process contract. -/
def executableMatch (ext : RegexConfig.Error → String) (job : Job) (json : Bool)
    (analyze : Checked → Option (Except AnalysisError Report))
    (renderText : Bool → Report → Option ByteArray) (renderJson : Report → Option (Except RunError ByteArray))
    (verdict : Report → MatchCLI.Status) (debugArgs : List String) : Option Process :=
  captured.run ⟨MatchRelG3Config.executableStartup ext job, analyze, renderText, renderJson,
    verdict, MatchCLI.fails, debugArgs⟩ ⟨json, job.stats, job.rule⟩

theorem executable_match_process (ext : RegexConfig.Error → String) (job : Job) (json : Bool)
    (analyze : Checked → Option (Except AnalysisError Report))
    (renderText : Bool → Report → Option ByteArray) (renderJson : Report → Option (Except RunError ByteArray))
    (verdict : Report → MatchCLI.Status) (debugArgs : List String) :
    executableMatch ext job json analyze renderText renderJson verdict debugArgs =
      match MatchConfig.startup ext job with
      | .error err => some err
      | .ok (config, header) => do
        match ← analyze config with
        | .error err =>
          let diagnostic := captured.analysisError debugArgs err
          return ⟨diagnostic.code, header, utf (diagnostic.message ++ ['\n'])⟩
        | .ok report =>
          let rendered ← if json then renderJson report else (renderText job.stats report).map Except.ok
          match rendered with
          | .error err => return ⟨err.code, header, utf (err.message ++ ['\n'])⟩
          | .ok bytes =>
            return ⟨MatchCLI.exitCode (MatchConfig.policy config job.rule) (verdict report),
              header ++ bytes, ByteArray.empty⟩ := by
  unfold executableMatch
  rw [captured_cli_control _ _ (fun _ _ => rfl)]
  simp only [MatchRelG3Config.executable_startup_eq]

end RegexRel.MatchRelG3CliControl
