module

public import RegexRel.MatchRelG1Profile
public import RegexRel.MatchRelG1NfaExact

@[expose] public section
namespace RegexRel.MatchRelG1

open RustNfaArena RustNfaMatch
open RustParserRecursive (Parsed)
open RustPublicParsedMatch (sourceWord)
open MatchConfig (Job Checked Sized request)
open MatchOrient MatchReport
open MatchArena (Ready source routedGraph)
open MatchSource (Samples clock)
open MatchRelC4 (oriented_nfa_exact orientedRun orientedGraph Definite raw_witness_restored)
open MatchRelG1Nfa (oriented_graph_is_routed oriented_run_is_configured configured_nfa_observation)
open MatchRelE3 (nfaProfile)
open MatchRelD4FirstStop (terminalIndex rawCursor codeOutcome)

private theorem nfa_indices (s : String) (ms : Nat) (r : Report)
    (charges : MatchExactAdmission.Charges s.length r) :
    let raw := nfaRaw s ms r
    rawCursor raw = r.position.cursor ∧ terminalIndex raw = r.polls ∧
      codeOutcome raw.code = AnalysisExecute.reason r.stop := by
  dsimp only
  cases stop : r.stop with
  | decided a =>
    simp only [MatchExactAdmission.Charges, stop] at charges
    cases a <;>
      simp [nfaRaw, emit, nfaCode, decision, stop, rawCursor, terminalIndex, codeOutcome,
        AnalysisExecute.reason, charges.1, charges.2.1, charges.2.2]
  | timeout =>
    simp only [MatchExactAdmission.Charges, stop] at charges
    simp [nfaRaw, emit, nfaCode, stop, rawCursor, terminalIndex, codeOutcome,
      AnalysisExecute.reason, charges.2.1, charges.2.2]
  | stateLimit key =>
    simp only [MatchExactAdmission.Charges, stop] at charges
    simp [nfaRaw, emit, nfaCode, stop, rawCursor, terminalIndex, codeOutcome,
      AnalysisExecute.reason, charges.2.2.1, charges.2.2.2]

theorem compiled_nfa_route {j : Job} {c : Checked} {z : Parsed}
    (size : Sized j.rs.wordMax c.val)
    (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z)
    {g : Nfa} (ready : Ready j.rs z.expr g)
    (u : Run) (selected : worker u.backend = .nfa) (samples : Samples) :
    ∃ p tests terminal raw x, RouteCertificate j c u samples z g p tests terminal raw x := by
  let q := request j c
  have positive := (MatchConfig.request_limits j c size).1
  obtain ⟨active, start, keys, report, prepared, began, route, ran, decides, _, _, stopped⟩ :=
    oriented_nfa_exact ready.2.1 u.orientation j.rs.stateSlots q.cap q.deadline
      ready.2.1.stateSlots positive samples j.subject
  let p := nfaProfile keys j.subject.length
  let tests := AnalysisFirstStop.tests (clock samples) 0 {start} keys.tail
  let timed := {u with clock := clock samples, ms := clock samples report.polls}
  let raw := receive u.orientation (nfaRaw (send u.orientation j.subject) timed.ms report)
  let x := observed u.backend u.orientation q g u.t raw
  have scan := (oriented_run_is_configured ready.2.1 u.orientation q.cap q.deadline samples
    j.subject).symm.trans ran
  obtain ⟨actual, _, ranWorker⟩ := configured_nfa_observation size parsed ready
    (u := timed) selected scan
  have displayed : raw = nfaRaw j.subject timed.ms report :=
    raw_witness_restored u.orientation j.subject timed.ms report
  have claimStop (a : Bool) : claim raw.code = some a ↔ report.stop = .decided a := by
    rw [displayed]
    exact nfa_claim report.stop a
  have exactFit : (∃ a, claim raw.code = some a) ↔ p.Fits samples q.cap q.deadline := by
    simpa only [claimStop, Definite, p, nfaProfile, MatchRelE3.Profile.Fits, MatchRelC4.Fits] using decides
  have blocked : (raw.code = .limit ∨ raw.code = .timeout) ↔ ¬ p.Fits samples q.cap q.deadline := by
    rw [displayed]
    change (nfaCode report.stop = .limit ∨ nfaCode report.stop = .timeout) ↔ _
    refine Iff.trans ?_ stopped
    cases stop : report.stop with
    | decided a => cases a <;> simp [nfaCode, decision]
    | timeout | stateLimit => simp [nfaCode]
  obtain ⟨expected, unique, guarantee, _, _⟩ := MatchArena.raw_exact size parsed ready timed
  have same := (unique raw).mp ranWorker
  have correct : Correct (source j c) j.subject raw := same.symm ▸ guarantee.1
  have publicResult := public_exact correct exactFit blocked (parameters q g u.t) u.t.validationMs
  have ranBackend : MatchPolledLoop.backend active j.rs.stateSlots q.cap q.deadline
      (clock samples) (send u.orientation j.subject) = some report := by
    simpa [orientedRun, prepared] using ran
  have charges : MatchExactAdmission.Charges j.subject.length report := by
    simpa only [MatchRelC4.mode_preserves_scalar_length] using MatchExactAdmission.exact_charges ranBackend
  have indices := nfa_indices j.subject timed.ms report charges
  have computed := MatchExactAdmission.route_function route
  have sameGraph : active = routedGraph g u.orientation :=
    Option.some.inj (prepared.symm.trans (oriented_graph_is_routed ready.2.1 u.orientation))
  have profileRead : MatchRelE1.orientedProfile g j.rs.stateSlots u.orientation j.subject = some keys := by
    simp [MatchRelE1.orientedProfile, ← sameGraph, began, computed]
  have head : keys.head? = some start := by
    generalize sourceWord (send u.orientation j.subject) = word at route
    cases route <;> rfl
  have modelRun := (MatchPolledLoop.backend_eq active j.rs.stateSlots q.cap q.deadline
    (clock samples) (send u.orientation j.subject)).symm.trans ranBackend
  have earliest := AnalysisExecute.earliest began route (by
    rw [AnalysisExecute.refines]; exact modelRun)
  refine ⟨p, tests, report.polls, raw, x, ?_, ?_, ?_, ranWorker, actual,
    unique_configured_observation actual, rfl, publicResult, ?_, ?_, ?_, ?_⟩
  · simp [idealProfile, selected, profileRead, p]
  · simp [idealTests, selected, profileRead, head, tests]
  · simp [terminalPoll, selected, ran, q]
  · rw [displayed, indices.1, indices.2.2]
    exact earliest
  · rw [displayed]
    exact indices.2.1
  · rw [displayed]
    rfl
  · intro fit
    obtain ⟨a, decided⟩ := decides.mpr fit
    have counted := charges
    simp only [MatchExactAdmission.Charges, decided] at counted
    obtain ⟨seed, installed, started, builtPrefix, visited⟩ :=
      MatchRelC3.terminal_installed_keys modelRun
    have seedEq : seed = start := Option.some.inj (started.symm.trans began)
    subst seed
    rw [counted.1, ← send_length u.orientation j.subject, List.take_length] at builtPrefix
    have keysEq : installed = keys := Option.some.inj (builtPrefix.symm.trans computed)
    refine ⟨publicResult.visited.trans ?_, publicResult.generated.trans ?_⟩
    · rw [displayed]
      change report.position.seen.card = keys.toFinset.card
      rw [visited, keysEq]
    · rw [displayed]
      exact counted.2.2

end RegexRel.MatchRelG1
