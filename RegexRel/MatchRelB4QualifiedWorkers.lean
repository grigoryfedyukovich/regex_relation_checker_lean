module

public import RegexRel.MatchRelB4Coherence
public import RegexRel.MatchSource

@[expose] public section
namespace RegexRel.MatchRelB4

open MatchConfig (Job Checked Typed request startup)
open MatchSource (Sources qualify Samples asNanos prepareGraph nfaFromSource timedResidual)
open RustPublicParsedMatch (sourceWord)
open RustParserAnchors (eraseAnchors)
open RustResidualAlgebra (Reg)
open RustResidualMatch (brzozowski antimirov)

/-- Instantiate the stage-1871 qualified worker-fragment theorem with the
    parser and compiler model. Qualification concerns the worker fragments;
    the caller supplies neither a stored graph nor its language equality. -/
theorem qualified_compiled_request {job : Job} {config : Checked} {bytes : ByteArray}
    {render : RegexConfig.Error → String} {source : Sources}
    (qualification : qualify source = true)
    (platform : 100000 ≤ job.rs.wordMax) (typed : Typed job.rs.wordMax job.flags)
    (started : startup render job = .ok (config, bytes))
    (admitted : TextAdmitted job config)
    (nfaClock derivativeClock antimirovClock : Samples)
    (space : (sourceWord job.subject).length + 1 ≤ (request job config).cap)
    (nfaTimely : ∀ i < (sourceWord job.subject).length,
      nfaClock.stamps i < nfaClock.start + asNanos (request job config).deadline)
    (derivativeTimely : ∀ i < (sourceWord job.subject).length,
      derivativeClock.stamps i < derivativeClock.start + asNanos (request job config).deadline)
    (antimirovTimely : ∀ i < (sourceWord job.subject).length,
      antimirovClock.stamps i < antimirovClock.start + asNanos (request job config).deadline) :
    let q := request job config
    let w := sourceWord q.subject
    ∃ tree graph, ParserSites.parse q.policy q.pattern = .ok tree ∧
      CompiledGraph job config tree graph ∧
      (∃ reverse, prepareGraph source.nfa .reversed graph = some reverse ∧
        reverse.start = graph.accept ∧ reverse.accept = graph.start ∧
        reverse.states.length = graph.states.length) ∧
      ∃ report elapsed answer,
        nfaFromSource source.analysis graph job.rs.stateSlots q.cap q.deadline nfaClock w =
          some (report, elapsed) ∧ report.stop = .decided answer ∧
        (timedResidual brzozowski (Reg.fromExpr (eraseAnchors tree.expr))
          q.cap q.deadline derivativeClock w).1.stop = .decided answer ∧
        (timedResidual antimirov (RustAntimirovSearch.sourceForm (eraseAnchors tree.expr))
          q.cap q.deadline antimirovClock w).1.stop = .decided answer ∧
        (answer = true ↔ w ∈ MatchArena.source job config) := by
  obtain ⟨tree, parsed, _, _, textMeaning, graph, coherent, _⟩ :=
    compiled_request_coherent platform typed started admitted
  have certified := coherent
  obtain ⟨ready, _, graphMeaning, _, _⟩ := coherent
  obtain ⟨reversal, report, elapsed, answer, ran, decided, derivative, partialDerivative, meaning⟩ :=
    MatchSource.contract qualification ready.2.1 (eraseAnchors tree.expr) graphMeaning
      job.rs.stateSlots (request job config).cap (request job config).deadline ready.2.1.stateSlots
      nfaClock derivativeClock antimirovClock (sourceWord job.subject) space
      nfaTimely derivativeTimely antimirovTimely
  exact ⟨tree, graph, parsed, certified, reversal, report, elapsed, answer, ran, decided,
    derivative, partialDerivative, textMeaning ▸ meaning⟩

end RegexRel.MatchRelB4
