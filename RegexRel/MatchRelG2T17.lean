module

public import RegexRel.MatchRelG2JsonFrontend
public import RegexRel.MatchReport

@[expose] public section
namespace RegexRel.MatchRelG2.Controls

open MatchConfig (Job Checked bare request startup)
open MatchOrient (Run)
open MatchArena (runDirect)
open MatchRelF3 (runConfiguredJson selectedRun)
open MatchCLI
open MatchJSON
open MatchReport
open RegexConfig (Error Selection defaults)

def fixture (pattern : String) : Job :=
  ⟨⟨12, 20, 2^64 - 1⟩, bare, {}, pattern, "雪", .unknown, false, false⟩

def ext : Error → String := fun _ => "configuration"

def selection : Selection := {}

def samples : Run := ⟨.automata, .forward, fun _ => 0, 0, ⟨7, 11, 13, 17⟩, false, false⟩

def config : Checked := ⟨defaults, by simp [RegexConfig.ValidConfig, defaults]⟩

def malformedIssue : SyntaxError :=
  ⟨place ⟨1, 2⟩, "unterminated group", .general⟩

def malformedFault : ParserSites.Fault :=
  ⟨⟨.unmatchedGroup, ⟨1, 2⟩⟩, .invalid malformedIssue⟩

def declinedIssue : Issue :=
  ⟨"lookaround, inline flags, and non-capturing group prefixes are not supported",
    place ⟨0, 2⟩, .group⟩

def declinedFault : ParserSites.Fault :=
  ⟨⟨.groupPrefix, ⟨0, 2⟩⟩, .declined declinedIssue⟩

def invalidConfig : Job := {fixture "a(" with flags := {ciExitCode := some 0}}

private theorem started (pattern : String) :
    startup ext (fixture pattern) = .ok (config, ByteArray.empty) :=
  (MatchConfig.startup_ok ..).mpr ⟨(MatchConfig.check_ok ..).mpr rfl, rfl⟩

set_option maxRecDepth 4096 in
theorem t17_parser_diagnostics :
    ParserSites.parse (request (fixture "a(") config).policy "a(" = .error malformedFault ∧
    ParserSites.parse (request (fixture "(?=a)") config).policy "(?=a)" = .error declinedFault := by
  cbv
  exact ⟨rfl, trivial⟩

/-- The same configured frontends distinguish a syntax error from unsupported
    syntax, with the expected error location and CI exit path. -/
theorem t17_configured_frontend :
    let badSyntax : Process := ⟨2, ByteArray.empty, syntaxBytes malformedIssue⟩
    let badConfig := MatchConfig.refusedProcess ext .exitCode
    let unsupported := earlyDoc (request (fixture "(?=a)") config) samples.t declinedIssue
    runConfiguredJson ext (fixture "a(") selection samples = .ok badSyntax ∧
    runDirect ext (fixture "a(") (selectedRun selection samples) = some badSyntax ∧
    runConfiguredJson ext invalidConfig selection samples = .ok badConfig ∧
    runDirect ext invalidConfig (selectedRun selection samples) = some badConfig ∧
    badConfig.code = 2 ∧ badConfig.out = ByteArray.empty ∧ badConfig.err ≠ badSyntax.err ∧
    runConfiguredJson ext (fixture "(?=a)") selection samples =
      .ok ⟨10, issueBytes unsupported, ByteArray.empty⟩ ∧
    decodeIssue (issueBytes unsupported) = some unsupported := by
  obtain ⟨_, jsonBad, textBad⟩ := json_frontend_syntax selection samples (started "a(")
    malformedFault malformedIssue t17_parser_diagnostics.1 rfl
  have badStart := (MatchRelB1.invalid_exit_override_startup invalidConfig ext defaults 0 rfl rfl
    (.inl (by decide +kernel))).1
  obtain ⟨jsonConfig, textConfig, _⟩ := json_startup_failure selection samples badStart
  obtain ⟨_, jsonUnsupported⟩ := json_frontend_unsupported selection samples (started "(?=a)")
    declinedFault declinedIssue t17_parser_diagnostics.2 rfl
  have fits : samples.t.parsingMs + samples.t.renderingMs < 2^128 := by decide +kernel
  rw [ite_eq_left fits] at jsonUnsupported
  change runConfiguredJson ext (fixture "(?=a)") selection samples =
    .ok ⟨10, ByteArray.empty ++ MatchRelF3.jsonBytes .automata .forward
      (.declined (earlyDoc (request (fixture "(?=a)") config) samples.t declinedIssue)),
      ByteArray.empty⟩ at jsonUnsupported
  rw [MatchRelF3.baseline_json, ByteArray.empty_append] at jsonUnsupported
  have distinct := MatchConfig.distinct_syntax ext .exitCode malformedIssue
  refine ⟨jsonBad, textBad, jsonConfig, textConfig, rfl, rfl, ?_, jsonUnsupported,
    (issue_iff ..).mpr rfl⟩
  intro badEq
  apply distinct
  exact congrArg (Process.mk 2 ByteArray.empty) badEq

theorem t17_backend_unsupported :
    let q := request (fixture "(?=a)") config
    let params : Parameters := ⟨settings q.policy q.cap q.deadline, 2, samples.t.parsingMs, samples.t.buildMs⟩
    let raw : RawResult := ⟨.unsupported, none, none, 0, 0, 0, 0⟩
    let report := fromOutcome params q.subject raw
    validate true 0 report = some report ∧ report.verdict = .unknown ∧
      report.id = "match.unsupported" ∧ report.witness = none ∧ asDecision q.subject raw.code = none ∧
      ∀ actual : RawResult, Forward q.subject actual → actual.code ≠ .unsupported := by
  dsimp only
  let q := request (fixture "(?=a)") config
  let params : Parameters := ⟨settings q.policy q.cap q.deadline, 2, samples.t.parsingMs, samples.t.buildMs⟩
  let raw : RawResult := ⟨.unsupported, none, none, 0, 0, 0, 0⟩
  obtain ⟨replay, verdict, id, witness, decision⟩ := unsupported_pass params q.subject raw rfl true 0
  exact ⟨replay, verdict, id, witness, decision, fun _ forward => forward.1⟩

end RegexRel.MatchRelG2.Controls
