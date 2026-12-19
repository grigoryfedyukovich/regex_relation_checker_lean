module

public import RegexRel.MatchRelG1NfaShared
public import RegexRel.MatchRelG1NfaConsequences

@[expose] public section
namespace RegexRel.MatchRelG1

open RustNfaArena (Nfa Resources)
open RustAstAdapter (Expr)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open RustPublicParsedMatch (sourceWord)
open RustPublicMembership (Implementation)
open MatchConfig (Job Checked Sized request)
open MatchArena (Ready source runWorker)
open MatchOrient MatchReport
open MatchSource (Samples clock)
open MatchRelD4Exact (routeProfile)
open MatchRelD4Terminal (routeTerminal)
open MatchRelD4FirstStop (routeTests)

theorem compiled_route {j : Job} {c : Checked} {z : Parsed}
    (size : Sized j.rs.wordMax c.val)
    (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z)
    {g : Nfa} (ready : Ready j.rs z.expr g)
    (meaning : (eraseAnchors z.expr).denote = source j c)
    (u : Run) (samples : Samples) :
    ∃ p tests terminal raw x, RouteCertificate j c u samples z g p tests terminal raw x := by
  by_cases selected : worker u.backend = .nfa
  · exact compiled_nfa_route size parsed ready u selected samples
  · let q := request j c
    let expr := eraseAnchors z.expr
    let lim := limits q (clock samples)
    let p := routeProfile (worker u.backend) selected u.orientation expr j.subject
    let terminal := routeTerminal (worker u.backend) selected u.orientation expr j.subject lim
    let tests := routeTests (worker u.backend) selected u.orientation expr j.subject lim
    obtain ⟨raw, x, workerRun, actual, _, labels, outcome, earliest, readAt, elapsed, counted⟩ :=
      compiled_residual_exact size parsed ready meaning u selected samples
    exact ⟨p, tests, terminal, raw, x,
      ideal_for_residual selected j.rs g expr u.orientation j.subject,
      tests_for_residual selected j.rs g expr u.orientation j.subject lim,
      poll_for_residual selected j.rs g expr u.orientation j.subject q.cap q.deadline samples,
      workerRun, actual, unique_configured_observation actual, labels, outcome, earliest,
      readAt, elapsed, counted⟩

/-- The configured unary analysis starts at admitted text and startup.
One canonical compilation supplies the exact modeled worker result. -/
theorem match_relative_complete {ext : RegexConfig.Error → String} {j : Job} {c : Checked}
    {bytes : ByteArray} (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (startup : MatchConfig.startup ext j = .ok (c, bytes))
    (admitted : MatchRelB4.TextAdmitted j c) (u : Run) (samples : Samples) :
    ∃ z, ParserSites.parse (request j c).policy j.pattern = .ok z ∧
      ∃! g, MatchRelB4.CompiledGraph j c z g ∧
        ∃ p tests terminal raw x, RouteCertificate j c u samples z g p tests terminal raw x := by
  obtain ⟨z, parsed, _, _, meaning, g, compiled, unique⟩ :=
    MatchRelB4.compiled_request_coherent platform typed startup admitted
  have built := compiled
  obtain ⟨ready, _⟩ := built
  have size := MatchArena.startup_size platform typed startup
  exact ⟨z, parsed, g, ⟨compiled, compiled_route size parsed ready meaning u samples⟩,
    fun other h => unique other h.1⟩

def builtinBackend : Implementation → RegexConfig.Backend
  | .nfa => .automata
  | .derivative => .derivatives
  | .antimirov => .antimirov

theorem builtin_selected (impl : Implementation) : worker (builtinBackend impl) = impl := by
  cases impl <;> rfl

/-- The nine configurations share one graph and source denotation.
Each route may supply its own absolute time observations. -/
theorem nine_worker_orientation_pairs {ext : RegexConfig.Error → String} {j : Job} {c : Checked}
    {bytes : ByteArray} (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (startup : MatchConfig.startup ext j = .ok (c, bytes))
    (admitted : MatchRelB4.TextAdmitted j c) (base : Run)
    (samples : Implementation → Mode → Samples) :
    ∃ z, ParserSites.parse (request j c).policy j.pattern = .ok z ∧
      ∃! g, MatchRelB4.CompiledGraph j c z g ∧
        ∀ impl mode,
          let u := {base with backend := builtinBackend impl, orientation := mode}
          ∃ p tests terminal raw x, RouteCertificate j c u (samples impl mode) z g p tests terminal raw x := by
  obtain ⟨z, parsed, _, _, meaning, g, compiled, unique⟩ :=
    MatchRelB4.compiled_request_coherent platform typed startup admitted
  have built := compiled
  obtain ⟨ready, _⟩ := built
  have size := MatchArena.startup_size platform typed startup
  refine ⟨z, parsed, g, ⟨compiled, ?_⟩, fun other h => unique other h.1⟩
  intro impl mode
  exact compiled_route size parsed ready meaning
    {base with backend := builtinBackend impl, orientation := mode} (samples impl mode)

theorem route_agreement {j : Job} {c : Checked} {z : Parsed} {g : Nfa}
    {u v : Run} {s t : Samples} {p q a b i k r w x y}
    (left : RouteCertificate j c u s z g p a i r x)
    (right : RouteCertificate j c v t z g q b k w y)
    (fitsLeft : p.Fits s (request j c).cap (request j c).deadline)
    (fitsRight : q.Fits t (request j c).cap (request j c).deadline) :
    x.data.verdict = y.data.verdict ∧ x.data.witness = y.data.witness ∧ x.data.input = y.data.input := by
  have l := left.exactVerdicts
  have r := right.exactVerdicts
  have verdict := MatchRelG1Nfa.observed_definite_agrees
    (fun h => (l.yes.mp h).2) (fun h => (l.no.mp h).2)
    (fun h => (r.yes.mp h).2) (fun h => (r.no.mp h).2)
    (l.definite.mpr fitsLeft) (r.definite.mpr fitsRight)
  exact ⟨verdict, by rw [l.witness, r.witness, verdict], by rw [l.input, r.input, verdict]⟩

theorem automatic_route_follows_forward (impl : Implementation) (rs : Resources) (g : Nfa)
    (expr : Expr) (s : String) (cap deadline : Nat) (samples : Samples) :
    idealProfile impl rs g expr .auto s = idealProfile impl rs g expr .forward s ∧
    idealTests impl rs g expr .auto s (clock samples) =
      idealTests impl rs g expr .forward s (clock samples) ∧
    terminalPoll impl rs g expr .auto s cap deadline samples =
      terminalPoll impl rs g expr .forward s cap deadline samples := by
  cases impl <;> exact ⟨rfl, rfl, rfl⟩

/-- Reaching automatic Match clears the previous selection and takes the
forward route, with automatic public metadata for this invocation. -/
theorem automatic_after_selection {α : Type} (prior : Option α)
    {j : Job} {c : Checked} {z : Parsed} {g : Nfa} {u : Run}
    {samples : Samples} {p tests terminal raw x}
    (cert : RouteCertificate j c {u with orientation := .auto} samples z g p tests terminal raw x) :
    nextSelection .auto true prior = none ∧ reportedSelection .auto true prior = none ∧
    idealProfile (worker u.backend) j.rs g (eraseAnchors z.expr) .forward j.subject = some p ∧
    idealTests (worker u.backend) j.rs g (eraseAnchors z.expr) .forward j.subject
      (clock samples) = some tests ∧
    terminalPoll (worker u.backend) j.rs g (eraseAnchors z.expr) .forward j.subject
      (request j c).cap (request j c).deadline samples = some terminal ∧
    runWorker j c z g {u with orientation := .forward, clock := clock samples, ms := clock samples terminal} =
      some raw ∧ x.labels = metadata u.backend .auto := by
  obtain ⟨profile, tests, stamp⟩ := automatic_route_follows_forward (worker u.backend) j.rs g
    (eraseAnchors z.expr) j.subject (request j c).cap (request j c).deadline samples
  have rawRun := cert.rawRun
  simp only [runWorker] at rawRun ⊢
  rw [MatchArena.auto_eq] at rawRun
  exact ⟨rfl, rfl, profile.symm.trans cert.profile, tests.symm.trans cert.counterfactuals,
    stamp.symm.trans cert.sampled, rawRun, cert.labels⟩

end RegexRel.MatchRelG1
