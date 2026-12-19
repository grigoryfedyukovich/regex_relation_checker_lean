module

public import RegexRel.MatchRelG2Frontend
public import RegexRel.MatchRelF3ConfiguredJson

@[expose] public section
namespace RegexRel.MatchRelG2

open MatchConfig (Job Checked Sized startup request)
open MatchOrient (Run mode)
open MatchArena (directAnalyze runDirect Room)
open MatchCLI (Process SyntaxError Issue rejectedBy syntaxBytes earlyDoc elapsed)
open MatchRelF3
open ParserSites (Fault)
open RegexConfig (Error Selection)

theorem json_startup_failure {job : Job} {formatError : Error → String} {failure : Process}
    (selection : Selection) (measurements : Run)
    (failed : startup formatError job = .error failure) :
    runConfiguredJson formatError job selection measurements = .ok failure ∧
      runDirect formatError job (selectedRun selection measurements) = some failure ∧
      failure.out = ByteArray.empty ∧ failure.err ≠ ByteArray.empty ∧
      ((∃ reason, MatchConfig.Refused job.rs.wordMax job.files job.flags reason ∧
        failure = MatchConfig.refusedProcess formatError reason ∧ failure.code = 2) ∨
      (∃ config : Checked, MatchConfig.resolveJob job = .ok config ∧
        job.showConfig = true ∧ ¬ MatchConfig.Printable config.val ∧
        failure = MatchConfig.renderFailure ∧ failure.code = 3)) := by
  rw [runConfiguredJson, failed]
  obtain ⟨text, channels⟩ := startup_failure_channels failed
  exact ⟨rfl, text _, channels⟩

theorem json_frontend_rejection {job : Job} {config : Checked} {header : ByteArray}
    {formatError : Error → String} (selection : Selection) (measurements : Run)
    (started : startup formatError job = .ok (config, header)) (fault : Fault)
    (rejected : ParserSites.parse (request job config).policy job.pattern = .error fault) :
    ParserSites.Origin fault.report ∧
      runConfiguredJson formatError job selection measurements =
        emitJson selection (MatchConfig.policy config job.rule) header
          (rejectedBy (request job config) measurements.t fault.report) := by
  rw [runConfiguredJson, started]
  dsimp only
  obtain ⟨origin, early⟩ := MatchRelB2.rejected_never_runs_worker _ fault rejected
  rw [early job.rs (selectedRun selection measurements)]
  exact ⟨origin, rfl⟩

theorem json_frontend_syntax {job : Job} {config : Checked} {header : ByteArray}
    {formatError : Error → String} (selection : Selection) (measurements : Run)
    (started : startup formatError job = .ok (config, header)) (fault : Fault) (syntaxIssue : SyntaxError)
    (rejected : ParserSites.parse (request job config).policy job.pattern = .error fault)
    (category : fault.report = .invalid syntaxIssue) :
    ParserSites.Origin fault.report ∧
    runConfiguredJson formatError job selection measurements = .ok ⟨2, header, syntaxBytes syntaxIssue⟩ ∧
    runDirect formatError job (selectedRun selection measurements) = some ⟨2, header, syntaxBytes syntaxIssue⟩ := by
  obtain ⟨origin, json⟩ := json_frontend_rejection selection measurements started fault rejected
  have text := frontend_syntax_process (selectedRun selection measurements) started fault syntaxIssue rejected category
  rw [category] at json
  refine ⟨origin, json.trans ?_, text.2.2.2.2⟩
  simp [rejectedBy, emitJson, renderJson, MatchConfig.attach, MatchCLI.syntaxProcess, MatchCLI.inputError]

theorem json_frontend_unsupported {job : Job} {config : Checked} {header : ByteArray}
    {formatError : Error → String} (selection : Selection) (measurements : Run)
    (started : startup formatError job = .ok (config, header)) (fault : Fault) (issue : Issue)
    (rejected : ParserSites.parse (request job config).policy job.pattern = .error fault)
    (category : fault.report = .declined issue) :
    let doc := earlyDoc (request job config) measurements.t issue
    let reply := MatchCLI.Reply.declined doc
    ParserSites.Origin fault.report ∧
    runConfiguredJson formatError job selection measurements =
      if measurements.t.parsingMs + measurements.t.renderingMs < 2^128 then
        .ok ⟨MatchCLI.exitCode (MatchConfig.policy config job.rule) .unsupported,
          header ++ jsonBytes selection.backend (mode selection.orientation) reply, ByteArray.empty⟩
      else .error (.rendering .timingOverflow) := by
  obtain ⟨origin, json⟩ := json_frontend_rejection selection measurements started fault rejected
  rw [category] at json
  refine ⟨origin, json.trans ?_⟩
  rw [show rejectedBy (request job config) measurements.t (.declined issue) =
    .result (.declined (earlyDoc (request job config) measurements.t issue)) from rfl,
    emit_json_exact]
  exact rfl

theorem json_plan_unavailable {job : Job} {config : Checked} {header : ByteArray}
    {formatError : Error → String} (selection : Selection) (measurements : Run)
    (started : startup formatError job = .ok (config, header))
    (size : Sized job.rs.wordMax config.val) {tree : RustParserRecursive.Parsed}
    (parsed : ParserSites.parse (request job config).policy job.pattern = .ok tree) :
    runConfiguredJson formatError job selection measurements = .error .analysisUnavailable ↔
      ¬ Room job.rs tree.expr := by
  let u := selectedRun selection measurements
  have unavailable := MatchArena.direct_none (q := request job config) parsed job.rs u
  rw [MatchArena.fit_erased, MatchArena.parsed_fit size parsed] at unavailable
  rw [runConfiguredJson, started, ← unavailable]
  dsimp only
  change (match directAnalyze job.rs (request job config) u with
    | none => _
    | some (.inl _) => _
    | some (.inr _) => _) = _ ↔ _
  have emitAvailable (outcome : MatchCLI.Outcome) :
      emitJson selection (MatchConfig.policy config job.rule) header outcome ≠
        .error .analysisUnavailable := by
    unfold emitJson
    split <;> nofun
  cases analyzed : directAnalyze job.rs (request job config) u with
  | none => simp
  | some result =>
    cases result with
    | inl failure => simpa using emitAvailable failure
    | inr observed =>
      cases formed : reportDocument (selectedRun selection measurements).t.renderingMs observed.data with
      | none => simp [formed]
      | some doc => simpa [formed] using emitAvailable (.result (.normal doc))

end RegexRel.MatchRelG2
