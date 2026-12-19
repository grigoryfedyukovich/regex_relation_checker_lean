module

public import RegexRel.MatchRelG2Publication
public import RegexRel.MatchRelG1Complete
public import RegexRel.MatchRelE3Width

@[expose] public section
namespace RegexRel.MatchRelG2

open MatchJSON MatchCLI MatchReport
open MatchConfig (Job Checked request startup)
open MatchOrient (Run Observation parameters)
open MatchSource (Samples)
open MatchRelF3

/-- Starting with admitted text and successful typed startup, both output
formats consume the unique compiled route and its exact report. -/
theorem match_process_complete {ext : RegexConfig.Error → String} {j : Job} {c : Checked}
    {configBytes : ByteArray} (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags) (started : startup ext j = .ok (c, configBytes))
    (admitted : MatchRelB4.TextAdmitted j c) (selection : RegexConfig.Selection)
    (measurements : Run) (samples : Samples) :
    ∃ z, ParserSites.parse (request j c).policy j.pattern = .ok z ∧
      ∃! g, MatchRelB4.CompiledGraph j c z g ∧
        ∃ profile tests terminal raw x,
          MatchRelG1.RouteCertificate j c (selectedRun selection measurements) samples
            z g profile tests terminal raw x ∧
          ∃ d, asDecision j.subject raw.code = some d ∧
            Publication ext j c configBytes selection measurements samples terminal raw x
              (normalized (parameters (request j c) g measurements.t) raw
                measurements.t.validationMs measurements.t.renderingMs d) := by
  obtain ⟨z, parsed, g, ⟨compiled, profile, tests, terminal, raw, x, cert⟩, unique⟩ :=
    MatchRelG1.match_relative_complete platform typed started admitted
      (selectedRun selection measurements) samples
  have graphReady := compiled
  obtain ⟨ready, _⟩ := graphReady
  have size := MatchArena.startup_size platform typed started
  obtain ⟨d, decision, publication⟩ := publication_of_certificate started size parsed ready cert
  refine ⟨z, parsed, g, ⟨compiled, profile, tests, terminal, raw, x, cert, d, decision, publication⟩, ?_⟩
  rintro other ⟨graph, p, ts, t, r, observation, origin, _⟩
  exact unique other ⟨graph, p, ts, t, r, observation, origin⟩

theorem Publication.successful_machine_timing {ext j c bytes selection measurements samples terminal raw x doc}
    (publication : Publication ext j c bytes selection measurements samples terminal raw x doc) :
    (∃ text json,
      MatchArena.runDirect ext j (selectedRun selection (timedMeasurements measurements samples terminal)) =
        some text ∧
      runConfiguredJson ext j selection (timedMeasurements measurements samples terminal) = .ok json ∧
      text.code = json.code ∧ text.err = ByteArray.empty ∧ json.err = ByteArray.empty) ↔
        (MatchRelE3.reportTime128 doc.pre.phases doc.renderingMs).toNat =
          sum doc.pre.phases doc.renderingMs := by
  rw [MatchRelE3.report_time_exact, publication.text, publication.json]
  change _ ↔ elapsed (.result (.normal doc)) < 2 ^ 128
  by_cases fits : elapsed (.result (.normal doc)) < 2 ^ 128
  · rw [ite_eq_left fits, ite_eq_left fits]
    exact ⟨fun _ => fits, fun _ => ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩⟩
  · rw [ite_eq_right fits, ite_eq_right fits]
    simp only [reduceCtorEq, false_and, exists_false]
    exact iff_of_false (by decide) fits

end RegexRel.MatchRelG2
