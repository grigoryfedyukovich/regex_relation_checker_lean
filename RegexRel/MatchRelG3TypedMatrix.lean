module

public import RegexRel.MatchRelG3RouteTable
public import RegexRel.MatchRelG3FixtureTiming

@[expose] public section
namespace RegexRel.MatchRelG3

open MatchCLI MatchJSON MatchReport
open MatchConfig (request)
open MatchOrient (Run Observation parameters mode)
open MatchRelF3 MatchRelG2

def quietErrors (_ : RegexConfig.Error) : String := ""

def fixtureRunInput : Run :=
  ⟨.automata, .forward, fun _ => 0, 0, fixtureMeasurements, false, false⟩

def runFixture (call : MatchRegressionCall) : Option Process :=
  let job := polarityFixture call.alphabet call.accepts call.rule
  if call.json then
    match runConfiguredJson quietErrors job call.selection fixtureRunInput with
    | .ok process => some process
    | .error _ => none
  else MatchArena.runDirect quietErrors job (selectedRun call.selection fixtureRunInput)

/-- The same typed fixture publishes both formats, for every backend, inner
selection, orientation, alphabet, and CI rule. -/
theorem typed_fixture_publishes (call : MatchRegressionCall) :
    let job := polarityFixture call.alphabet call.accepts call.rule
    ∃ (x : Observation) (doc : Document),
      x.data.verdict = call.expectedVerdict ∧
      status (.normal doc) = call.expectedVerdict ∧
      x.labels = MatchOrient.metadata call.selection.backend (mode call.selection.orientation) ∧
      (if call.accepts then x.data.witness = some ⟨"aa", "in_language", 2⟩ ∧ x.data.input = none
        else x.data.witness = none ∧ x.data.input = some "a") ∧
      MatchArena.runDirect quietErrors job (selectedRun call.selection fixtureRunInput) =
        some ⟨call.expectedExit, MatchText.bytes job.stats (.normal doc), ByteArray.empty⟩ ∧
      runConfiguredJson quietErrors job call.selection fixtureRunInput =
        .ok ⟨call.expectedExit,
          jsonBytes call.selection.backend (mode call.selection.orientation) (.normal doc), ByteArray.empty⟩ := by
  let job := polarityFixture call.alphabet call.accepts call.rule
  let cfg := polarityConfig call.alphabet
  let samples := MatchRelG1Resources.flatSamples 0
  obtain ⟨platform, typed, _, _⟩ :=
    polarity_fixture_admitted call.alphabet call.accepts call.rule quietErrors
  obtain ⟨z, g, p, tests, terminal, raw, x, started, parsed, compiled, route, fitted, verdict, _, _, _⟩ :=
    polarity_fixture_definite call.alphabet call.accepts call.rule call.selection quietErrors fixtureRunInput 0
  have cert : MatchRelG1.RouteCertificate job cfg (selectedRun call.selection fixtureRunInput)
      samples z g p tests terminal raw x := route
  obtain ⟨ready, _⟩ := compiled
  have size := MatchArena.startup_size platform typed started
  obtain ⟨d, _, pub⟩ := publication_of_certificate started size parsed ready cert
  have expected : x.data.verdict = call.expectedVerdict := verdict
  have fields :
      (if call.accepts then x.data.witness = some ⟨"aa", "in_language", 2⟩ ∧ x.data.input = none
        else x.data.witness = none ∧ x.data.input = some "a") := by
    rw [cert.exactVerdicts.witness, cert.exactVerdicts.input, expected]
    cases positive : call.accepts with
    | false => simp [MatchRegressionCall.expectedVerdict, positive, job, polarityFixture]
    | true =>
      simp [MatchRegressionCall.expectedVerdict, positive, job, polarityFixture]
      decide +kernel
  let doc := normalized (parameters (request job cfg) g fixtureRunInput.t) raw
    fixtureRunInput.t.validationMs fixtureRunInput.t.renderingMs d
  have flatClock : MatchSource.clock samples = fun _ => 0 := funext (flat_clock_zero 0)
  have timedSame : timedMeasurements fixtureRunInput samples terminal = fixtureRunInput := by
    unfold timedMeasurements
    rw [flatClock]
    rfl
  have timing := fixture_publication_numbers 0 cert ready size parsed fitted rfl d
  have timeFits : elapsed (.result (.normal doc)) < 2 ^ 128 := timing.2.2.2.2.2.2
  have exit : exitCode (MatchConfig.policy cfg job.rule) x.data.verdict = call.expectedExit := by
    rw [expected, MatchRegressionCall.expectedExit]
    rfl
  have text := pub.text
  have json := pub.json
  rw [timedSame, ite_eq_left timeFits, exit, ByteArray.empty_append] at text json
  exact ⟨x, doc, expected, pub.verdict.trans expected, cert.labels, fields, text, json⟩

theorem regression_call_exact (call : MatchRegressionCall) :
    ∃ doc, status (.normal doc) = call.expectedVerdict ∧
      runFixture call =
        some ⟨call.expectedExit,
          if call.json then jsonBytes call.selection.backend (mode call.selection.orientation) (.normal doc)
          else MatchText.bytes (polarityFixture call.alphabet call.accepts call.rule).stats (.normal doc),
          ByteArray.empty⟩ := by
  obtain ⟨_, doc, _, verdict, _, _, text, json⟩ := typed_fixture_publishes call
  refine ⟨doc, verdict, ?_⟩
  unfold runFixture
  by_cases format : call.json = true
  · rw [ite_eq_left format, ite_eq_left format, json]
  · rw [ite_eq_right format, ite_eq_right format, text]

theorem opposite_reversed_antimirov_json :
    ∃ yes no, runFixture ⟨.unicode, ⟨.antimirov, .automata, .reversed⟩, true, .nonYes, true⟩ =
        some yes ∧
      runFixture ⟨.unicode, ⟨.antimirov, .automata, .reversed⟩, false, .nonYes, true⟩ =
        some no ∧ yes.code = 0 ∧ no.code = 10 ∧ yes.err = ByteArray.empty ∧ no.err = ByteArray.empty := by
  obtain ⟨_, _, yes⟩ := regression_call_exact ⟨.unicode, ⟨.antimirov, .automata, .reversed⟩, true, .nonYes, true⟩
  obtain ⟨_, _, no⟩ := regression_call_exact ⟨.unicode, ⟨.antimirov, .automata, .reversed⟩, false, .nonYes, true⟩
  exact ⟨_, _, yes, no, rfl, rfl, rfl, rfl⟩

end RegexRel.MatchRelG3
