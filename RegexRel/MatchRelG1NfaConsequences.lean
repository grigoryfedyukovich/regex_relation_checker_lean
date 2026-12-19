module

public import RegexRel.MatchRelG1NfaExact

@[expose] public section
namespace RegexRel.MatchRelG1Nfa

open RustNfaArena RustNfaMatch
open MatchConfig (Job Checked Sized request)
open MatchOrient MatchReport MatchRelC4
open MatchArena (source)
open MatchSource (Samples clock asNanos)
open RustPublicParsedMatch (sourceWord)

theorem oriented_route_conservative {m : Mode} {s : String} {g slots start keys cap deadline}
    {samples : Samples}
    (route : Route g slots start (sourceWord (send m s)) keys)
    (capRoom : s.length + 1 ≤ cap)
    (timely : ∀ i < s.length, samples.stamps i < samples.start + asNanos deadline) :
    Fits cap deadline samples s keys := by
  have size := route_count route
  rw [send_length] at size
  exact ⟨(List.toFinset_card_le _).trans (size ▸ capRoom), timely⟩

theorem configured_nfa_conservative {ext : RegexConfig.Error → String} {j : Job} {c : Checked}
    {bytes : ByteArray} (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (startup : MatchConfig.startup ext j = .ok (c, bytes)) (admitted : Admitted j c)
    (u : Run) (selected : worker u.backend = .nfa) (samples : Samples)
    (capRoom : j.subject.length + 1 ≤ (request j c).cap)
    (timely : ∀ i < j.subject.length,
      samples.stamps i < samples.start + asNanos (request j c).deadline) :
    ∃ x, result j c {u with clock := clock samples} = some (.inr x) ∧
      (x.data.verdict = .yes ↔ sourceWord j.subject ∈ source j c) ∧
      (x.data.verdict = .no ↔ sourceWord j.subject ∉ source j c) := by
  obtain ⟨_, _, _, _, _, _, x, _, _, _, _, route, _, _, actual, _, _, _, _, _, yes, no, _⟩ :=
    configured_nfa_exact platform typed startup admitted u selected samples
  have fit := oriented_route_conservative route capRoom timely
  exact ⟨x, actual, yes.trans (and_iff_right fit), no.trans (and_iff_right fit)⟩

/-- Agreement requires the same reference input. The two runs may use
different configurations, orientation, clocks and worker selections. -/
theorem configured_definitive_pair {j k : Job} {c d : Checked}
    (sizedJ : Sized j.rs.wordMax c.val) (sizedK : Sized k.rs.wordMax d.val)
    {z t : RustParserRecursive.Parsed}
    (parsedJ : ParserSites.parse (request j c).policy j.pattern = .ok z)
    (parsedK : ParserSites.parse (request k d).policy k.pattern = .ok t)
    (samePattern : j.pattern = k.pattern) (sameSubject : j.subject = k.subject)
    (samePolicy : (request j c).policy = (request k d).policy)
    {u v : Run} {x y : Observation}
    (first : result j c u = some (.inr x)) (second : result k d v = some (.inr y))
    (dx : x.data.verdict = .yes ∨ x.data.verdict = .no)
    (dy : y.data.verdict = .yes ∨ y.data.verdict = .no) :
    x.data.verdict = y.data.verdict ∧ x.data.witness = y.data.witness ∧
      x.data.input = y.data.input := by
  obtain ⟨yesX, noX, witnessX, inputX, _⟩ := MatchArena.source_verdict sizedJ parsedJ
    ((MatchArena.analysis_eq ..).trans first)
  obtain ⟨yesY, noY, witnessY, inputY, _⟩ := MatchArena.source_verdict sizedK parsedK
    ((MatchArena.analysis_eq ..).trans second)
  have sameLanguage : sourceWord j.subject ∈ source j c ↔ sourceWord k.subject ∈ source k d := by
    unfold source
    rw [sameSubject, samePolicy, samePattern]
  have equal := observed_definite_agrees yesX noX
    (fun yes => sameLanguage.mpr (yesY yes))
    (fun no present => noY no (sameLanguage.mp present)) dx dy
  exact ⟨equal, by rw [witnessX, witnessY, sameSubject, equal],
    by rw [inputX, inputY, sameSubject, equal]⟩

theorem observed_worker_telemetry (b : RegexConfig.Backend) (m : Mode) (q : MatchCLI.Request)
    (g : Nfa) (t : MatchJSON.Measured) (ms : Nat) (r : Report) :
    let x := observed b m q g t (receive m (nfaRaw (send m q.subject) ms r))
    x.data.phases.backend = ms ∧
    x.data.counters.visited = r.position.seen.card ∧
    x.data.counters.generated = r.transitions ∧ x.data.verdict = verdictOf (nfaCode r.stop) := by
  dsimp only [observed, nfaRaw]
  rw [receive_emit]
  unfold afterCheck
  rw [assemble]
  split <;> split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The configured worker's elapsed field reads the sample after its last
poll. The additional sample is used when publishing the result. -/
theorem configured_nfa_terminal_measurement {ext : RegexConfig.Error → String} {j : Job} {c : Checked}
    {bytes : ByteArray} (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (startup : MatchConfig.startup ext j = .ok (c, bytes)) (admitted : Admitted j c)
    (u : Run) (selected : worker u.backend = .nfa) (samples : Samples) :
    let q := request j c
    ∃ (g : Nfa) (report : Report) (before after : Observation),
      orientedRun u.orientation g j.rs.stateSlots q.cap q.deadline samples j.subject = some report ∧
      result j c {u with clock := clock samples} = some (.inr before) ∧
      result j c {u with clock := clock samples, ms := clock samples report.polls} =
        some (.inr after) ∧
      after.data.phases.backend = clock samples report.polls ∧
      after.data.counters.visited = report.position.seen.card ∧
      after.data.counters.generated = report.transitions ∧
      after.data.verdict = before.data.verdict := by
  obtain ⟨_, g, _, _, _, report, _, parsed, ready, _, _, _, _, ran, _⟩ :=
    configured_nfa_exact platform typed startup admitted u selected samples
  have size := MatchArena.startup_size platform typed startup
  have scanned := (oriented_run_is_configured ready.2.1 u.orientation
    (request j c).cap (request j c).deadline samples j.subject).symm.trans ran
  obtain ⟨before, _, _⟩ := configured_nfa_observation size parsed ready
    (u := {u with clock := clock samples}) selected scanned
  obtain ⟨after, _, _⟩ := configured_nfa_observation size parsed ready
    (u := {u with clock := clock samples, ms := clock samples report.polls}) selected scanned
  obtain ⟨ms, visited, generated, verdict⟩ := observed_worker_telemetry u.backend u.orientation
    (request j c) g u.t (clock samples report.polls) report
  have beforeVerdict := (observed_worker_telemetry u.backend u.orientation
    (request j c) g u.t u.ms report).2.2.2
  exact ⟨g, report, _, _, ran, before, after, ms, visited, generated, verdict.trans beforeVerdict.symm⟩

end RegexRel.MatchRelG1Nfa
