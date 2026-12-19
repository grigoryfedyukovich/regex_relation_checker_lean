module
public import RegexRel.MatchRelG3Endpoint
public import RegexRel.MatchRelG3FixtureTiming

@[expose] public section
namespace RegexRel.MatchRelG3TimeEnvelope

open RustNfaArena (NfaWF)
open MatchSource (Samples clock)
open MatchRelG3Domain (Certified Receipt)
open MatchOrient (Run send orient)
open RustPublicParsedMatch (sourceWord)
open MatchRelG3MeterWidths (DurationReading)
open RustResidualMatch (brzozowski antimirov)

/-- A single physical bound on the last possible sample covers all polls
and the elapsed read, including early returns and timeout priority. -/
theorem terminal_bound {rs g impl expr mode subject cap deadline samples n}
    (wf : NfaWF rs g)
    (terminal : MatchRelG1.terminalPoll impl rs g expr mode subject cap deadline samples = some n) :
    n ≤ subject.length := by
  cases impl with
  | nfa =>
    obtain ⟨active,valid,chosen,_,_⟩ := MatchRelC4.oriented_graph_semantics wf mode
    simp only [MatchRelG1.terminalPoll,MatchRelC4.orientedRun,chosen,Option.bind_some,
      MatchPolledLoop.backend_eq] at terminal
    obtain ⟨report,ran,rfl⟩ := Option.map_eq_some_iff.mp terminal
    have bound := (RustNfaMatch.match_input_contract valid valid.stateSlots ran).2.2.2.1
    rwa [MatchOrient.send_length] at bound
  | derivative =>
    rw [← Option.some.inj terminal]
    have bound := (MatchRelE3.residual_run_storage brzozowski
      (RustResidualAlgebra.Reg.fromExpr (orient mode expr)) samples cap deadline
      (sourceWord (send mode subject))).2.2.2
    rw [MatchOrient.send_length] at bound
    exact bound
  | antimirov =>
    rw [← Option.some.inj terminal]
    have bound := (MatchRelE3.residual_run_storage antimirov
      (RustAntimirovSearch.sourceForm (orient mode expr)) samples cap deadline
      (sourceWord (send mode subject))).2.2.2
    rw [MatchOrient.send_length] at bound
    exact bound

structure Within (s : String) (u : Run) (samples : Samples) : Prop where
  parse : u.t.parsingMs < 2^74
  build : u.t.buildMs < 2^74
  validate : u.t.validationMs < 2^74
  render : u.t.renderingMs < 2^74
  last : DurationReading (MatchSource.nanos samples s.length)

variable {ext : RegexConfig.Error → String} {j : MatchConfig.Job} {sel : RegexConfig.Selection}
  {u : Run} {samples : Samples} {r : Receipt}

theorem certified_times (cert : Certified ext j sel u samples r)
    (within : Within j.subject u samples) :
    r.analysis.terminal ≤ j.subject.length ∧
    MatchCLI.FitsTime (.result (.normal (r.analysis.document j r.config u))) := by
  have route := cert.2.1.route
  have terminal := terminal_bound cert.2.1.compiled.1.2.1 route.sampled
  have worker : clock samples r.analysis.terminal < 2^74 :=
    (MatchSource.clock_order samples terminal).trans_lt (MatchRelG3MeterWidths.millis_fits74 within.last)
  have valid : MatchReport.charge r.analysis.raw.code u.t.validationMs < 2^74 := by
    unfold MatchReport.charge
    split
    · exact within.validate
    · decide
  refine ⟨terminal,?_⟩
  let doc := r.analysis.document j r.config u
  change MatchJSON.sum doc.pre.phases doc.renderingMs < 2^128
  apply MatchRelG3MeterWidths.phase_sum_fits
  · exact within.parse
  · exact within.build
  · change r.analysis.raw.analysis < _
    rw [route.terminalElapsed]
    exact worker
  · change r.analysis.raw.extraction < _
    rw [MatchRelG3.raw_match_extraction_zero route.rawRun]
    decide
  · exact valid
  · exact within.render

end RegexRel.MatchRelG3TimeEnvelope
