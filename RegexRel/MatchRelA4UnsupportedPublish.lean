module

public import RegexRel.MatchRelA4Unsupported
public import RegexRel.MatchRelA4PrettyJson
public import RegexRel.MatchRelA4CliDraft
public import RegexRel.MatchRelG2JsonFrontend

@[expose] public section
namespace RegexRel.MatchRelA4Unsupported

open MatchCLI (Issue Request Process CI Reply Outcome)
open MatchConfig (Job Checked startup request)
open MatchJSON (Measured)
open MatchRelF3 (runConfiguredJson)

def rejectionError : MatchCLI.Rejection → FrontendError
  | .invalid issue => ofSyntax issue
  | .declined issue => ofIssue issue

/-- Execute the captured early-result slice on the original parser request.
    Successful parses proceed beyond this boundary. -/
def parseEarly (q : Request) (m : Measured) (backend : RegexConfig.Backend)
    (mode : MatchOrient.Mode) : Option (Except Failure DeclinedResult) :=
  match ParserSites.parse q.policy q.pattern with
  | .ok _ => none
  | .error fault => some (rejectResult pinnedGate q m (rejectionError fault.report) backend mode)

theorem native_unsupported_frontend (q : Request) (m : Measured) (backend : RegexConfig.Backend)
    (mode : MatchOrient.Mode) (fault : ParserSites.Fault) (issue : Issue)
    (parsed : ParserSites.parse q.policy q.pattern = .error fault)
    (kind : fault.report = .declined issue) (fits : m.parsingMs < 2^128) :
    ParserSites.Origin fault.report ∧ ∃ result,
      parseEarly q m backend mode = some (.ok result) ∧
      result.pattern = q.pattern ∧ result.subject = q.subject ∧
      result.document = MatchCLI.earlyDoc q m issue := by
  refine ⟨ParserSites.parse_source _ _ _ parsed, ?_⟩
  obtain ⟨result, ran, pattern, subject, doc⟩ := captured_unsupported_is_result q m issue backend mode fits
  refine ⟨result, ?_, pattern, subject, doc⟩
  simp only [parseEarly, parsed, kind, rejectionError, ran]

theorem native_syntax_frontend (q : Request) (m : Measured) (backend : RegexConfig.Backend)
    (mode : MatchOrient.Mode) (fault : ParserSites.Fault) (issue : MatchCLI.SyntaxError)
    (parsed : ParserSites.parse q.policy q.pattern = .error fault)
    (kind : fault.report = .invalid issue) :
    ParserSites.Origin fault.report ∧ parseEarly q m backend mode = some (.error (.input (ofSyntax issue))) := by
  refine ⟨ParserSites.parse_source _ _ _ parsed, ?_⟩
  simp only [parseEarly, parsed, kind, rejectionError, (syntax_remains_input_failure q m issue backend mode).1]

theorem unsupported_result_publication (q : Request) (m : Measured)
    (backend : RegexConfig.Backend) (mode : MatchOrient.Mode) (issue : Issue) (ci : CI)
    (stats : Bool) (result : DeclinedResult)
    (early : rejectResult pinnedGate q m (ofIssue issue) backend mode = .ok result) :
    let reply := Reply.declined result.document
    let serde := MatchRelA4CliJson.capturedSerde backend mode reply 0 m.parsingMs
    MatchRelA4CliJson.runJson MatchRelA4CliJson.pinnedJson MatchRelA4PrettyJson.prettyCall serde ci =
      (if m.parsingMs + m.renderingMs < 2^128 then
        .ok ⟨MatchCLI.exitCode ci .unsupported,
          MatchRelF3.jsonBytes backend mode (.declined (MatchCLI.earlyDoc q m issue)), ByteArray.empty⟩
        else .error .timingOverflow) ∧
    MatchRelA4CliDraft.textProcess stats ci reply m.parsingMs =
      MatchText.runText stats ci (.result (.declined (MatchCLI.earlyDoc q m issue))) := by
  have doc : result.document = MatchCLI.earlyDoc q m issue := by
    rw [captured_match_unsupported] at early
    split at early
    · cases early
      rfl
    · contradiction
  dsimp only
  rw [doc, MatchRelA4CliDraft.pinned_match_text_process]
  refine ⟨?_, rfl⟩
  exact MatchRelA4PrettyJson.pretty_json_process_exact backend mode
    (.declined (MatchCLI.earlyDoc q m issue)) 0 ci

/-- The typed configured entry and the captured early report have a common
    parser fault, settings and selected backend. Optional config output
    remains part of the configured process framing. -/
theorem configured_unsupported_projection {job : Job} {cfg : Checked} {header : ByteArray}
    {formatError : RegexConfig.Error → String} (selection : RegexConfig.Selection)
    (measurements : MatchOrient.Run) (fault : ParserSites.Fault) (issue : Issue)
    (started : startup formatError job = .ok (cfg, header))
    (parsed : ParserSites.parse (request job cfg).policy job.pattern = .error fault)
    (kind : fault.report = .declined issue) (parsedTime : measurements.t.parsingMs < 2^128) :
    ∃ result,
      parseEarly (request job cfg) measurements.t selection.backend (MatchOrient.mode selection.orientation) =
        some (.ok result) ∧ result.subject = job.subject ∧
      result.document = MatchCLI.earlyDoc (request job cfg) measurements.t issue ∧
      runConfiguredJson formatError job selection measurements =
        if measurements.t.parsingMs + measurements.t.renderingMs < 2^128 then
          .ok ⟨MatchCLI.exitCode (MatchConfig.policy cfg job.rule) .unsupported,
            header ++ MatchRelF3.jsonBytes selection.backend (MatchOrient.mode selection.orientation)
              (.declined result.document), ByteArray.empty⟩
        else .error (.rendering .timingOverflow) := by
  obtain ⟨_, result, executes, _, subject, doc⟩ :=
    native_unsupported_frontend (request job cfg) measurements.t selection.backend
      (MatchOrient.mode selection.orientation) fault issue parsed kind parsedTime
  refine ⟨result, executes, subject, doc, ?_⟩
  rw [doc]
  exact (MatchRelG2.json_frontend_unsupported selection measurements started fault issue parsed kind).2

end RegexRel.MatchRelA4Unsupported
