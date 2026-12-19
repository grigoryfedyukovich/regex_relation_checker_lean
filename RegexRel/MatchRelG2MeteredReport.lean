module

public import RegexRel.MatchArena
public import RegexRel.MatchRelE3Timing
public import RegexRel.MatchRelE3Width
public import RegexRel.MatchReport

@[expose] public section
namespace RegexRel.MatchRelG2MeteredReport

open MatchSource (Samples clock limits timedNfa timedResidual residualPolls millis)
open MatchOrient (Mode send receive orient nfaRaw residualRaw observed parameters)
open MatchReport (RawResult)
open RustPublicParsedMatch (sourceWord)
open RustResidualMatch (Model brzozowski antimirov)
open RustResidualAlgebra (Reg)

structure Meter where
  visited : Nat
  generated : Nat
  elapsedMs : Nat

def Meter.Matches (m : Meter) (r : RawResult) : Prop :=
  r.visited = m.visited ∧ r.generated = m.generated ∧ r.analysis = m.elapsedMs ∧ r.extraction = 0

theorem receives_meter (m : Meter) (r : RawResult) (mode : Mode) :
    m.Matches (receive mode r) ↔ m.Matches r := by
  rw [MatchOrient.receive_payload]
  rfl

/-- NFA publication is tied to the original active graph, oriented subject,
and the terminal reading after the report's last actual poll. -/
theorem nfa_invocation_meter {rs g e} {mode : Mode} {q : MatchCLI.Request} {samples : Samples}
    {r : RustNfaMatch.Report} {ms : Nat}
    (ran : timedNfa (MatchArena.routedGraph g mode) rs.stateSlots q.cap q.deadline samples
      (sourceWord (send mode q.subject)) = some (r,ms)) :
    let raw := receive mode (nfaRaw (send mode q.subject) ms r)
    let meter : Meter := ⟨r.position.seen.card,r.transitions,clock samples r.polls⟩
    MatchArena.invoke rs g e .nfa mode (limits q.cap q.deadline samples) q.subject ms = some raw ∧
      meter.Matches raw := by
  obtain ⟨finished,rfl⟩ := MatchSource.timed_nfa_exact.mp ran
  refine ⟨?_,(receives_meter _ _ _).mpr ⟨rfl,rfl,rfl,rfl⟩⟩
  simp [MatchArena.invoke,MatchArena.nfaScan,limits,finished]

theorem residual_worker_meter {K : Type} [DecidableEq K] (m : Model K) (k : K)
    (mode : Mode) (q : MatchCLI.Request) (samples : Samples) :
    let result := timedResidual m k q.cap q.deadline samples (sourceWord (send mode q.subject))
    let raw := receive mode (residualRaw (send mode q.subject) result.2 result.1)
    let meter : Meter :=
      ⟨result.1.after.states.length,result.1.after.generated,clock samples (residualPolls result.1)⟩
    meter.Matches raw :=
  (receives_meter _ _ _).mpr ⟨rfl,rfl,rfl,rfl⟩

/-- Both residual constructors consume the selected oriented initial key
and return the counters from that run, applying witness reorientation only. -/
theorem derivative_invocation_meter (rs : RustNfaArena.Resources) (g : RustNfaArena.Nfa)
    (e : RustAstAdapter.Expr) (mode : Mode) (q : MatchCLI.Request) (samples : Samples) :
    let result := timedResidual brzozowski (Reg.fromExpr (orient mode e)) q.cap q.deadline samples
      (sourceWord (send mode q.subject))
    let raw := receive mode (residualRaw (send mode q.subject) result.2 result.1)
    let meter : Meter :=
      ⟨result.1.after.states.length,result.1.after.generated,clock samples (residualPolls result.1)⟩
    MatchArena.invoke rs g e .derivative mode (limits q.cap q.deadline samples) q.subject result.2 =
      some raw ∧ meter.Matches raw :=
  ⟨rfl,residual_worker_meter ..⟩

theorem antimirov_invocation_meter (rs : RustNfaArena.Resources) (g : RustNfaArena.Nfa)
    (e : RustAstAdapter.Expr) (mode : Mode) (q : MatchCLI.Request) (samples : Samples) :
    let result := timedResidual antimirov (RustAntimirovSearch.sourceForm (orient mode e))
      q.cap q.deadline samples (sourceWord (send mode q.subject))
    let raw := receive mode (residualRaw (send mode q.subject) result.2 result.1)
    let meter : Meter :=
      ⟨result.1.after.states.length,result.1.after.generated,clock samples (residualPolls result.1)⟩
    MatchArena.invoke rs g e .antimirov mode (limits q.cap q.deadline samples) q.subject result.2 =
      some raw ∧ meter.Matches raw :=
  ⟨rfl,residual_worker_meter ..⟩

/-- Parsing, eager graph construction, validation and rendering are
separate supplied duration readings. Each is floored in its own domain. -/
def domainMeasurements (parseNanos buildNanos validationNanos renderingNanos : Nat) :
    MatchJSON.Measured :=
  ⟨millis parseNanos,millis buildNanos,millis validationNanos,millis renderingNanos⟩

theorem observed_worker_meter {meter : Meter} {raw : RawResult} (exact : meter.Matches raw)
    (backend : RegexConfig.Backend) (mode : Mode) (q : MatchCLI.Request) (g : RustNfaArena.Nfa)
    (m : MatchJSON.Measured) :
    let x := (observed backend mode q g m raw).data
    let v := MatchReport.charge raw.code m.validationMs
    x.counters.left = g.states.length ∧ x.counters.visited = meter.visited ∧
      x.counters.generated = meter.generated ∧
      x.phases = ⟨m.parsingMs,m.buildMs,meter.elapsedMs,0,v⟩ ∧
      x.total = m.parsingMs + m.buildMs + meter.elapsedMs + v := by
  rcases exact with ⟨visited,generated,analysis,extraction⟩
  dsimp only [observed]
  unfold MatchReport.afterCheck
  rw [MatchReport.assemble]
  by_cases checked : (MatchReport.claim raw.code).isSome = true <;>
    simp [checked, MatchReport.baseReport, MatchReport.basePhases, MatchReport.commitCheck,
      parameters, MatchReport.charge, MatchJSON.sum, visited, generated, analysis, extraction]

theorem normalized_worker_meter {meter : Meter} {raw : RawResult} (exact : meter.Matches raw)
    (backend : RegexConfig.Backend) (mode : Mode) (q : MatchCLI.Request) (g : RustNfaArena.Nfa)
    (m : MatchJSON.Measured) (decision : MatchJSON.Decision) :
    let x := (observed backend mode q g m raw).data
    let doc := MatchReport.normalized (parameters q g m) raw m.validationMs m.renderingMs decision
    let total := m.parsingMs + m.buildMs + meter.elapsedMs + MatchReport.charge raw.code m.validationMs +
      m.renderingMs
    doc.pre.counters = x.counters ∧ doc.pre.phases = x.phases ∧
      MatchCLI.elapsed (.result (.normal doc)) = total ∧
      (MatchCLI.FitsTime (.result (.normal doc)) ↔ total < 2^128) := by
  have fields := MatchReport.normalized_fields (parameters q g m) q.subject raw
    m.validationMs m.renderingMs decision
  have measured := observed_worker_meter exact backend mode q g m
  have total := MatchReport.report_total (parameters q g m) q.subject raw
    m.validationMs m.renderingMs decision
  have equality : MatchCLI.elapsed (.result (.normal
      (MatchReport.normalized (parameters q g m) raw m.validationMs m.renderingMs decision))) =
        m.parsingMs + m.buildMs + meter.elapsedMs + MatchReport.charge raw.code m.validationMs +
          m.renderingMs := total.trans (congrArg (· + m.renderingMs) measured.2.2.2.2)
  exact ⟨fields.1,fields.2.1,equality, by
    simp only [MatchCLI.FitsTime, equality]⟩

end RegexRel.MatchRelG2MeteredReport
