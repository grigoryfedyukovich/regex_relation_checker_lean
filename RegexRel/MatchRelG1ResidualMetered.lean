module

public import RegexRel.MatchRelG1Profile
public import RegexRel.MatchRelD4Metered

@[expose] public section

namespace RegexRel.MatchRelG1ResidualMetered

open RustNfaArena (Nfa)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open MatchConfig (Job Checked request)
open MatchOrient MatchReport
open MatchSource (Samples clock)
open MatchRelG1 (RouteCertificate tests_for_residual)
open MatchRelD4FirstStop (terminalIndex codeOutcome rawCursor)
open MatchRelD4Metered (routePrefixNeed invoke_metered)

/-- The selected public observation has exact counters even when a
residual worker stops without a definitive answer. Its diagnostic reason,
prefix length and terminal sample all come from the same invocation. -/
theorem configured_residual_metered {j : Job} {c : Checked} {z : Parsed} {g : Nfa}
    {u : Run} {samples : Samples} {p tests terminal raw x}
    (selected : worker u.backend ≠ .nfa)
    (cert : RouteCertificate j c u samples z g p tests terminal raw x) :
    let q := request j c
    let stopped := AnalysisFirstStop.first q.cap q.deadline 0 tests
    let need := routePrefixNeed (worker u.backend) selected u.orientation (eraseAnchors z.expr) j.subject
    (x.data.id = "match.state_limit" ↔ stopped.2 = .atCapacity) ∧
      (x.data.id = "match.timeout" ↔ stopped.2 = .timedOut) ∧
      x.data.counters.visited = need stopped.1 ∧
      x.data.counters.generated = stopped.1 + (if stopped.2 = .atCapacity then 1 else 0) ∧
      terminal = stopped.1 + (if stopped.2 = .atCapacity ∨ stopped.2 = .timedOut then 1 else 0) ∧
      x.data.phases.backend = (samples.stamps terminal - samples.start) / 1000000 := by
  let q := request j c
  let lim := limits q (clock samples)
  let expr := eraseAnchors z.expr
  let workerId := worker u.backend
  let need := routePrefixNeed workerId selected u.orientation expr j.subject
  let path := MatchRelD4FirstStop.routeTests workerId selected u.orientation expr j.subject lim
  have ran : MatchArena.invoke j.rs g expr workerId u.orientation lim j.subject (clock samples terminal) =
      some raw := cert.rawRun
  have counted := invoke_metered selected ran
  have sameTests : path = tests :=
    Option.some.inj ((tests_for_residual selected j.rs g expr u.orientation j.subject lim).symm.trans
      cert.counterfactuals)
  have first : AnalysisFirstStop.first q.cap q.deadline 0 tests = (rawCursor raw, codeOutcome raw.code) :=
    sameTests ▸ counted.first
  change (_ ↔ (AnalysisFirstStop.first q.cap q.deadline 0 tests).2 = .atCapacity) ∧ _
  rw [first]
  have atCapacity : codeOutcome raw.code = .atCapacity ↔ raw.code = .limit := by
    cases raw.code <;> simp [codeOutcome]
  have timedOut : codeOutcome raw.code = .timedOut ↔ raw.code = .timeout := by
    cases raw.code <;> simp [codeOutcome]
  refine ⟨cert.exactVerdicts.stateLimit.trans atCapacity.symm,
    cert.exactVerdicts.timeout.trans timedOut.symm,
    cert.exactVerdicts.visited.trans counted.visits, ?_, ?_, ?_⟩
  · rw [cert.exactVerdicts.generated, counted.transitions]
    simp only [atCapacity]
  · rw [← cert.terminalIndex, counted.polls]
    simp only [atCapacity, timedOut]
  · exact cert.exactVerdicts.elapsed.trans cert.terminalElapsed

end RegexRel.MatchRelG1ResidualMetered
