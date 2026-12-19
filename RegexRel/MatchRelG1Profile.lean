module

public import RegexRel.MatchRelG1Residual
public import RegexRel.MatchRelE1OrientedProfile
public import RegexRel.MatchRelC4

@[expose] public section
namespace RegexRel.MatchRelG1

open RustNfaArena (Nfa Resources)
open RustAstAdapter (Expr)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open RustPublicMembership (Implementation)
open RustPublicParsedMatch (sourceWord)
open MatchConfig (Job Checked request)
open MatchOrient MatchReport
open MatchSource (Samples clock)
open MatchRelE3 (Profile nfaProfile)
open MatchRelD4Exact (routeProfile)
open MatchRelD4Terminal (routeTerminal)
open MatchRelD4FirstStop (terminalIndex rawCursor codeOutcome)

def idealProfile (impl : Implementation) (rs : Resources) (g : Nfa) (e : Expr)
    (mode : Mode) (s : String) : Option Profile :=
  match impl with
  | .nfa => (MatchRelE1.orientedProfile g rs.stateSlots mode s).map fun keys => nfaProfile keys s.length
  | .derivative => some (routeProfile .derivative (by decide) mode e s)
  | .antimirov => some (routeProfile .antimirov (by decide) mode e s)

def idealTests (impl : Implementation) (rs : Resources) (g : Nfa) (e : Expr)
    (mode : Mode) (s : String) (timeAt : Nat → Nat) : Option (List AnalysisFirstStop.Test) :=
  match impl with
  | .nfa => do
    let keys ← MatchRelE1.orientedProfile g rs.stateSlots mode s
    let start ← keys.head?
    return AnalysisFirstStop.tests timeAt 0 {start} keys.tail
  | .derivative => some (MatchRelD4FirstStop.routeTests .derivative (by decide) mode e s ⟨0,0,timeAt⟩)
  | .antimirov => some (MatchRelD4FirstStop.routeTests .antimirov (by decide) mode e s ⟨0,0,timeAt⟩)

def terminalPoll (impl : Implementation) (rs : Resources) (g : Nfa) (e : Expr)
    (mode : Mode) (s : String) (cap deadline : Nat) (samples : Samples) : Option Nat :=
  match impl with
  | .nfa => (MatchRelC4.orientedRun mode g rs.stateSlots cap deadline samples s).map RustNfaMatch.Report.polls
  | .derivative =>
    some (routeTerminal .derivative (by decide) mode e s (MatchSource.limits cap deadline samples))
  | .antimirov =>
    some (routeTerminal .antimirov (by decide) mode e s (MatchSource.limits cap deadline samples))

theorem ideal_for_residual {impl : Implementation} (selected : impl ≠ .nfa)
    (rs : Resources) (g : Nfa) (e : Expr) (mode : Mode) (s : String) :
    idealProfile impl rs g e mode s = some (routeProfile impl selected mode e s) := by
  cases impl with
  | nfa => exact False.elim (selected rfl)
  | derivative | antimirov => rfl

theorem tests_for_residual {impl : Implementation} (selected : impl ≠ .nfa)
    (rs : Resources) (g : Nfa) (e : Expr) (mode : Mode) (s : String) (lim : Limits) :
    idealTests impl rs g e mode s lim.clock =
      some (MatchRelD4FirstStop.routeTests impl selected mode e s lim) := by
  cases impl with
  | nfa => exact False.elim (selected rfl)
  | derivative | antimirov => rfl

theorem poll_for_residual {impl : Implementation} (selected : impl ≠ .nfa)
    (rs : Resources) (g : Nfa) (e : Expr) (mode : Mode) (s : String)
    (cap deadline : Nat) (samples : Samples) :
    terminalPoll impl rs g e mode s cap deadline samples =
      some (routeTerminal impl selected mode e s (MatchSource.limits cap deadline samples)) := by
  cases impl with
  | nfa => exact False.elim (selected rfl)
  | derivative | antimirov => rfl

/-- A route fixes its ideal resource profile before examining the run.
The terminal measurement is separately selected by the actual stop. -/
structure RouteCertificate (j : Job) (c : Checked) (u : Run) (samples : Samples)
    (z : Parsed) (g : Nfa) (p : Profile) (tests : List AnalysisFirstStop.Test)
    (terminal : Nat) (raw : RawResult) (x : Observation) : Prop where
  profile : idealProfile (worker u.backend) j.rs g (eraseAnchors z.expr) u.orientation j.subject = some p
  counterfactuals : idealTests (worker u.backend) j.rs g (eraseAnchors z.expr) u.orientation j.subject
    (clock samples) = some tests
  sampled : terminalPoll (worker u.backend) j.rs g (eraseAnchors z.expr) u.orientation j.subject
    (request j c).cap (request j c).deadline samples = some terminal
  rawRun : MatchArena.runWorker j c z g {u with clock := clock samples, ms := clock samples terminal} =
    some raw
  analysis : result j c {u with clock := clock samples, ms := clock samples terminal} = some (.inr x)
  unique : ∀ other, result j c {u with clock := clock samples, ms := clock samples terminal} =
    some (.inr other) ↔ other = x
  labels : x.labels = metadata u.backend u.orientation
  exactVerdicts : PublicExact j.subject (sourceWord j.subject ∈ MatchArena.source j c)
    (p.Fits samples (request j c).cap (request j c).deadline) x.data raw
  earliest : AnalysisFirstStop.Earliest (request j c).cap (request j c).deadline 0 tests
    (rawCursor raw) (codeOutcome raw.code)
  terminalIndex : terminalIndex raw = terminal
  terminalElapsed : raw.analysis = clock samples terminal
  metered : p.Fits samples (request j c).cap (request j c).deadline →
    x.data.counters.visited = p.need ∧ x.data.counters.generated = p.attempts

end RegexRel.MatchRelG1
