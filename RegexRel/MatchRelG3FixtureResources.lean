module

public import RegexRel.MatchRelG3PolarityFixture
public import RegexRel.MatchRelG1ResourceBounds

@[expose] public section
namespace RegexRel.MatchRelG3

open MatchConfig (request startup)
open MatchOrient (Run mode)
open MatchRelG1 (RouteCertificate)
open MatchRelG1Resources (flatSamples)
open RustPublicParsedMatch (sourceWord)

theorem flat_clock_zero (anchor i : Nat) : MatchSource.clock (flatSamples anchor) i = 0 := by
  simp [MatchSource.clock,MatchSource.nanos,MatchSource.elapsed,MatchSource.millis,flatSamples]

/-- The actual configured polarity fixture is definitive for every typed
selection. Its own oriented ideal profile fits the configured cap and
pre-transition samples, and the selected worker's terminal reading is zero. -/
theorem polarity_fixture_definite (alphabet : Alphabet) (answer : Bool) (rule : MatchCLI.Rule)
    (selection : RegexConfig.Selection) (formatError : RegexConfig.Error → String)
    (measurements : Run) (anchor : Nat) :
    let job := polarityFixture alphabet answer rule
    let config := polarityConfig alphabet
    let u := {measurements with backend := selection.backend, orientation := mode selection.orientation}
    ∃ z g p tests terminal raw x,
      startup formatError job = .ok (config,ByteArray.empty) ∧
      ParserSites.parse (request job config).policy job.pattern = .ok z ∧
      MatchRelB4.CompiledGraph job config z g ∧
      RouteCertificate job config u (flatSamples anchor) z g p tests terminal raw x ∧
      p.Fits (flatSamples anchor) (request job config).cap (request job config).deadline ∧
      x.data.verdict = (if answer then .yes else .no) ∧
      x.data.counters.visited = p.need ∧ x.data.counters.generated = p.attempts ∧
      x.data.phases.backend = 0 := by
  let job := polarityFixture alphabet answer rule
  let config := polarityConfig alphabet
  let u := {measurements with backend := selection.backend, orientation := mode selection.orientation}
  obtain ⟨platform,typed,started,_,admitted,meaning,len,cap,_⟩ :=
    polarity_fixture_admitted alphabet answer rule formatError
  obtain ⟨z,parsed,g,⟨compiled,p,tests,terminal,raw,x,cert⟩,_⟩ :=
    MatchRelG1.match_relative_complete platform typed started admitted u (flatSamples anchor)
  have enough : job.subject.length + 1 ≤ (request job config).cap := by
    rw [MatchSubjectIdentity.source_length] at len
    change job.subject.length ≤ 2 at len
    rw [cap]
    omega
  have fits := cert.flat_fit anchor compiled.1.2.1 enough
  have verdict : x.data.verdict = (if answer then .yes else .no) := by
    cases answer
    · exact cert.exactVerdicts.no.mpr ⟨fits,fun h => Bool.noConfusion (meaning.mp h)⟩
    · exact cert.exactVerdicts.yes.mpr ⟨fits,meaning.mpr rfl⟩
  have readback :=
    cert.exactVerdicts.elapsed.trans (cert.terminalElapsed.trans (flat_clock_zero anchor terminal))
  exact ⟨z,g,p,tests,terminal,raw,x,started,parsed,compiled,cert,fits,verdict,
    (cert.metered fits).1,(cert.metered fits).2,readback⟩

end RegexRel.MatchRelG3
