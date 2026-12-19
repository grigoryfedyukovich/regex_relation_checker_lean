module

public import RegexRel.MatchRelG1NfaConfigured
public import RegexRel.MatchRelC1
public import RegexRel.MatchRelC4
public import RegexRel.AnalysisExecute

@[expose] public section
namespace RegexRel.MatchRelG1Nfa

open RustNfaArena RustNfaMatch
open MatchConfig (Job Checked request)
open MatchOrient MatchRelC4
open MatchArena (Ready source routedGraph nfaScan)
open MatchSource (Samples clock)
open RustPublicParsedMatch (sourceWord)

theorem oriented_graph_is_routed {rs : Resources} {g : Nfa} (wf : NfaWF rs g) (m : Mode) :
    orientedGraph m g = some (routedGraph g m) := by
  cases m with
  | auto | forward => rfl
  | reversed => exact (MatchRelC1.array_eq_mirror wf).1

theorem oriented_run_is_configured {rs : Resources} {g : Nfa} (wf : NfaWF rs g) (m : Mode)
    (cap deadline : Nat) (samples : Samples) (subject : String) :
    orientedRun m g rs.stateSlots cap deadline samples subject =
      nfaScan rs g m ⟨cap, deadline, clock samples⟩ subject := by
  simp [orientedRun, oriented_graph_is_routed wf m, nfaScan, MatchPolledLoop.backend_eq]

/-- A successfully configured NFA request determines its graph, oriented key
profile, worker report and exact public observation. The independent replay
uses the original stored graph and the original input. -/
theorem configured_nfa_exact {ext : RegexConfig.Error → String} {j : Job} {c : Checked}
    {bytes : ByteArray} (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (startup : MatchConfig.startup ext j = .ok (c, bytes)) (admitted : Admitted j c)
    (u : Run) (selected : worker u.backend = .nfa) (samples : Samples) :
    let q := request j c
    let timed := {u with clock := clock samples}
    ∃ (z : RustParserRecursive.Parsed) (g active : Nfa) (start : Key) (keys : List Key)
      (report : Report) (x : Observation),
      ParserSites.parse q.policy j.pattern = .ok z ∧
      Ready j.rs z.expr g ∧ orientedGraph u.orientation g = some active ∧
      RustNfaStep.startSubset active j.rs.stateSlots = some start ∧
      Route active j.rs.stateSlots start (sourceWord (send u.orientation j.subject)) keys ∧
      prefixStates active j.rs.stateSlots (sourceWord (send u.orientation j.subject)) start =
        some keys ∧
      orientedRun u.orientation g j.rs.stateSlots q.cap q.deadline samples j.subject =
        some report ∧
      result j c timed = some (.inr x) ∧
      (∀ other, result j c timed = some (.inr other) ↔ other = x) ∧
      MatchExactAdmission.Charges j.subject.length report ∧
      AnalysisFirstStop.Earliest q.cap q.deadline 0
        (AnalysisFirstStop.tests (clock samples) 0 {start} keys.tail)
        report.position.cursor (AnalysisExecute.reason report.stop) ∧
      (∀ a, report.stop = .decided a →
        ∃ replay, MatchRelA4.validate g j.rs.stateSlots (sourceWord j.subject) = some replay ∧
          replay.exit.bit = a ∧ replay.visits ≤ report.transitions) ∧
      let fit := Fits q.cap q.deadline samples j.subject keys
      let member := sourceWord j.subject ∈ source j c
      ((x.data.verdict = .yes ∨ x.data.verdict = .no) ↔ fit) ∧
      (x.data.verdict = .yes ↔ fit ∧ member) ∧
      (x.data.verdict = .no ↔ fit ∧ ¬ member) ∧
      (x.data.verdict = .unknown ↔ ¬ fit) ∧
      (x.data.verdict = .unknown ↔ report.stop = .timeout ∨ ∃ key, report.stop = .stateLimit key) ∧
      x.data.witness = (if x.data.verdict = .yes then
        some ⟨j.subject, "in_language", j.subject.length⟩ else none) ∧
      x.data.input = (if x.data.verdict = .no then some j.subject else none) := by
  let q := request j c
  let timed := {u with clock := clock samples}
  obtain ⟨size, z, parsed, g, ready, _⟩ := admitted_startup_graph platform typed startup admitted
  have positive := (MatchConfig.request_limits j c size).1
  obtain ⟨active, start, keys, report, prepared, began, route, ran, _, yesStop, noStop, refused⟩ :=
    oriented_nfa_exact ready.2.1 u.orientation j.rs.stateSlots q.cap q.deadline
      ready.2.1.stateSlots positive samples j.subject
  have scan := (oriented_run_is_configured ready.2.1 u.orientation q.cap q.deadline samples
    j.subject).symm.trans ran
  let raw := receive u.orientation (nfaRaw (send u.orientation q.subject) u.ms report)
  let x := observed u.backend u.orientation q g u.t raw
  obtain ⟨actual, direct, _⟩ := configured_nfa_observation size parsed ready (u := timed) selected scan
  have status := observed_nfa_stop u.backend u.orientation q g u.t u.ms report
  have sameLanguage : (interpret g ready.2.1).toMathlib.accepts = source j c :=
    (MatchArena.source_graph size parsed ready).1
  rw [sameLanguage] at yesStop noStop
  have yesIff := status.1.trans yesStop
  have noIff := status.2.1.trans noStop
  have projected := MatchArena.source_verdict size parsed direct
  have ranBackend : MatchPolledLoop.backend active j.rs.stateSlots q.cap q.deadline
      (clock samples) (send u.orientation j.subject) = some report := by
    simpa [orientedRun, prepared] using ran
  have charges : MatchExactAdmission.Charges j.subject.length report := by
    simpa only [mode_preserves_scalar_length] using MatchExactAdmission.exact_charges ranBackend
  have earliest := AnalysisExecute.earliest began route (by
    rw [AnalysisExecute.refines, ← MatchPolledLoop.backend_eq]; exact ranBackend)
  refine ⟨z, g, active, start, keys, report, x, parsed, ready, prepared, began, route,
    MatchExactAdmission.route_function route, ran, actual, ?_, charges, earliest, ?_, ?_,
    yesIff, noIff, status.2.2.1.trans refused, status.2.2.1, projected.2.2.1, projected.2.2.2.1⟩
  · intro other
    exact ⟨fun h => Sum.inr.inj (Option.some.inj (h.symm.trans actual)),
      fun eq => eq.symm ▸ actual⟩
  · intro answer decided
    obtain ⟨o, checked, returned, visited, _⟩ := oriented_decision_replay ready.2.1 u.orientation
      j.rs.stateSlots q.cap q.deadline ready.2.1.stateSlots samples j.subject ran decided
    exact ⟨o, checked, returned, visited⟩
  · rw [yesIff, noIff]
    by_cases belongs : sourceWord j.subject ∈ source j c <;> simp [belongs, q]

end RegexRel.MatchRelG1Nfa
