module

public import RegexRel.MatchRelG1Observation
public import RegexRel.MatchRelB4Coherence
public import RegexRel.MatchRelD4Terminal

@[expose] public section
namespace RegexRel.MatchRelG1

open RustNfaArena (Nfa)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open RustPublicParsedMatch (sourceWord)
open MatchConfig (Job Checked Sized request)
open MatchOrient MatchReport
open MatchArena (Ready source runWorker directAnalyze)
open MatchSource (Samples clock)
open MatchRelD4Exact (routeProfile)
open MatchRelD4Terminal (routeTerminal)
open MatchRelD4FirstStop (terminalIndex rawCursor routeTests codeOutcome)

theorem compiled_residual_exact {j : Job} {c : Checked} {z : Parsed}
    (size : Sized j.rs.wordMax c.val)
    (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z)
    {g : Nfa} (ready : Ready j.rs z.expr g)
    (meaning : (eraseAnchors z.expr).denote = source j c)
    (u : Run) (residualWorker : worker u.backend ≠ .nfa) (samples : Samples) :
    let q := request j c
    let expr := eraseAnchors z.expr
    let lim := limits q (clock samples)
    let p := routeProfile (worker u.backend) residualWorker u.orientation expr j.subject
    let terminal := routeTerminal (worker u.backend) residualWorker u.orientation expr j.subject lim
    let timed := {u with clock := clock samples, ms := clock samples terminal}
    ∃ raw x,
      runWorker j c z g timed = some raw ∧ result j c timed = some (.inr x) ∧
      directAnalyze j.rs q timed = some (.inr x) ∧ x.labels = metadata u.backend u.orientation ∧
      PublicExact j.subject (sourceWord j.subject ∈ source j c)
        (p.Fits samples q.cap q.deadline) x.data raw ∧
      AnalysisFirstStop.Earliest q.cap q.deadline 0
        (routeTests (worker u.backend) residualWorker u.orientation expr j.subject lim)
        (rawCursor raw) (codeOutcome raw.code) ∧
      terminalIndex raw = terminal ∧ raw.analysis = clock samples terminal ∧
      (p.Fits samples q.cap q.deadline →
        x.data.counters.visited = p.need ∧ x.data.counters.generated = p.attempts) := by
  let q := request j c
  let expr := eraseAnchors z.expr
  let lim := limits q (clock samples)
  let p := routeProfile (worker u.backend) residualWorker u.orientation expr j.subject
  let terminal := routeTerminal (worker u.backend) residualWorker u.orientation expr j.subject lim
  let timed := {u with clock := clock samples, ms := clock samples terminal}
  obtain ⟨raw, ran, _, exactRoute⟩ := MatchRelD4Terminal.timed_residual_invoke_exact j.rs g expr
    (worker u.backend) residualWorker u.orientation j.subject samples q.cap q.deadline
  have ranWorker : runWorker j c z g timed = some raw := ran
  obtain ⟨expected, unique, _, _, direct⟩ := MatchArena.raw_exact size parsed ready timed
  have same := (unique raw).mp ranWorker
  rw [← same] at direct
  have positive := (MatchConfig.request_limits j c size).1
  have absolute := MatchRelD4Exact.fits_absolute p samples positive (d := q.deadline)
  have correct : Correct (source j c) j.subject raw := meaning ▸ exactRoute.correct
  have cert := public_exact correct (exactRoute.decides.trans absolute)
    (exactRoute.blocked.trans (not_congr absolute)) (parameters q g u.t) u.t.validationMs
  have earliest := MatchRelD4FirstStop.raw_earliest_stop residualWorker ran
  obtain ⟨readAt, elapsed⟩ := MatchRelD4Terminal.invoke_terminal residualWorker ran
  refine ⟨raw, _, ranWorker, (MatchArena.analysis_eq ..).symm.trans direct, direct, rfl,
    cert, earliest, readAt, elapsed, ?_⟩
  intro fit
  obtain ⟨a, claim⟩ := exactRoute.decides.mpr (absolute.mpr fit)
  have counts := exactRoute.metered a claim
  exact ⟨cert.visited.trans counts.1, cert.generated.trans counts.2⟩

theorem configured_residual_exact {ext : RegexConfig.Error → String} {j : Job} {c : Checked}
    {bytes : ByteArray} (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (startup : MatchConfig.startup ext j = .ok (c, bytes))
    (admitted : MatchRelB4.TextAdmitted j c)
    (u : Run) (residualWorker : worker u.backend ≠ .nfa) (samples : Samples) :
    let q := request j c
    ∃ (z : Parsed) (g : Nfa) (raw : RawResult) (x : Observation),
      ParserSites.parse q.policy j.pattern = .ok z ∧ MatchRelB4.CompiledGraph j c z g ∧
      let expr := eraseAnchors z.expr
      let p := routeProfile (worker u.backend) residualWorker u.orientation expr j.subject
      let lim := limits q (clock samples)
      let terminal := routeTerminal (worker u.backend) residualWorker u.orientation expr j.subject lim
      let timed := {u with clock := clock samples, ms := clock samples terminal}
      runWorker j c z g timed = some raw ∧ result j c timed = some (.inr x) ∧
      (∀ other, result j c timed = some (.inr other) ↔ other = x) ∧
      x.labels = metadata u.backend u.orientation ∧
      PublicExact j.subject (sourceWord j.subject ∈ source j c)
        (p.Fits samples q.cap q.deadline) x.data raw ∧
      AnalysisFirstStop.Earliest q.cap q.deadline 0
        (routeTests (worker u.backend) residualWorker u.orientation expr j.subject lim)
        (rawCursor raw) (codeOutcome raw.code) ∧
      terminalIndex raw = terminal ∧ raw.analysis = clock samples terminal ∧
      (p.Fits samples q.cap q.deadline →
        x.data.counters.visited = p.need ∧ x.data.counters.generated = p.attempts) := by
  obtain ⟨z, parsed, _, _, meaning, g, built, _⟩ :=
    MatchRelB4.compiled_request_coherent platform typed startup admitted
  have compiled := built
  obtain ⟨ready, _⟩ := built
  have size := MatchArena.startup_size platform typed startup
  obtain ⟨raw, x, ranWorker, ran, _, labels, report, earliest, terminal, elapsed, counters⟩ :=
    compiled_residual_exact size parsed ready meaning u residualWorker samples
  exact ⟨z, g, raw, x, parsed, compiled, ranWorker, ran, unique_configured_observation ran,
    labels, report, earliest, terminal, elapsed, counters⟩

end RegexRel.MatchRelG1
