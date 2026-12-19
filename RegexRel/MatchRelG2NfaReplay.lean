module

public import RegexRel.MatchRelG1NfaExact
public import RegexRel.MatchRelG2Startup
public import RegexRel.MatchRelF3Process

@[expose] public section

namespace RegexRel.MatchRelG2NfaReplay

open RustNfaArena RustNfaMatch
open RustPublicParsedMatch (sourceWord)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open MatchConfig (Job Checked request startup)
open MatchOrient (Observation Run observed parameters worker receive send nfaRaw limits)
open MatchReport (Evidence)
open MatchArena (directAnalyze inspectRun invoke nfaScan)

def replayBit (graph : Nfa) (slots : Nat) (subject : String) : Option Bool :=
  (MatchRelA4.validate graph slots (sourceWord subject)).map fun observation => observation.exit.bit

theorem publication_replays_original_graph (resources : Resources) (graph : Nfa)
    (expression : RustAstAdapter.Expr) (u : Run) (q : MatchCLI.Request) :
    inspectRun resources graph expression u q =
      (invoke resources graph expression (worker u.backend) u.orientation (limits q u.clock) q.subject u.ms).bind
        (fun raw => (MatchOrient.validateWith (parameters q graph u.t) q.subject raw u.t.validationMs
          (fun _ => replayBit graph resources.stateSlots q.subject) u.strict).map
            (Observation.mk (MatchOrient.metadata u.backend u.orientation))) := by
  unfold inspectRun replayBit
  rw [(MatchRelA4.validate_projection graph resources.stateSlots (sourceWord q.subject)).2]

private theorem original_decision {resources : Resources} {graph : Nfa}
    (wf : NfaWF resources graph) (q : MatchCLI.Request) (u : Run) {report : Report} {answer : Bool}
    (scan : nfaScan resources graph u.orientation (limits q u.clock) q.subject = some report)
    (decided : report.stop = .decided answer) :
    ∃ replay, MatchRelA4.validate graph resources.stateSlots (sourceWord q.subject) = some replay ∧
      replay.exit.bit = answer ∧ replay.visits ≤ report.transitions := by
  obtain ⟨active, activeWf, prepared, size, meaning⟩ :=
    MatchRelC4.oriented_graph_semantics wf u.orientation
  have named := Option.some.inj (prepared.symm.trans
    (MatchRelG1Nfa.oriented_graph_is_routed wf u.orientation))
  subst active
  have canRun : run (MatchArena.routedGraph graph u.orientation) resources.stateSlots
      q.cap q.deadline u.clock (sourceWord (send u.orientation q.subject)) = some report := scan
  have room := size.symm ▸ wf.stateSlots
  have original := (((match_input_contract activeWf room canRun).2.2.2.2.2 answer decided).1).trans
    (meaning q.subject)
  obtain ⟨replay, ⟨replayed, correct, _, _, visits, _, _⟩, _⟩ :=
    MatchRelA4.validator_refines_model wf wf.stateSlots (sourceWord q.subject)
  have agreeing : replay.exit.bit = answer := by
    have eq := correct.trans original.symm
    cases b : replay.exit.bit <;> cases answer <;> simp [b] at eq ⊢
  obtain ⟨initial, _, inLoop⟩ := Option.bind_eq_some_iff.mp canRun
  have counts := (trace_resource_contract ((loop_trace ..).mp inLoop)).2.2.2.2
  rw [decided] at counts
  have allScalars : report.transitions = q.subject.length := by
    simpa [RustNfaMatch.initial, MatchOrient.send_length] using counts.2.2.trans counts.1
  rw [MatchSubjectIdentity.source_length] at visits
  exact ⟨replay, replayed, agreeing, allScalars.symm ▸ visits⟩

theorem selected_nfa_yes_replays {resources : Resources} {q : MatchCLI.Request} {u : Run}
    {x : Observation} (selected : worker u.backend = .nfa)
    (analyzed : directAnalyze resources q u = some (.inr x)) (yes : x.data.verdict = .yes) :
    ∃ tree graph report raw replay,
      ParserSites.parse q.policy q.pattern = .ok tree ∧
      RustNfaCompile.fromExpr resources (eraseAnchors tree.expr) = some graph ∧
      NfaWF resources graph ∧
      nfaScan resources graph u.orientation (limits q u.clock) q.subject = some report ∧
      report.stop = .decided true ∧
      raw = nfaRaw q.subject u.ms report ∧
      x.data.witness = some (MatchReport.makeWitness q.subject) ∧
      (∀ evidence, x.data.witness = some evidence →
        MatchRelA4.validate graph resources.stateSlots (sourceWord evidence.value) = some replay ∧
        MatchOrient.validateWith (parameters q graph u.t) q.subject raw u.t.validationMs
          (fun _ => replayBit graph resources.stateSlots evidence.value) u.strict = some x.data) ∧
      replay.exit.bit = true ∧ replay.visits ≤ report.transitions := by
  unfold directAnalyze at analyzed
  cases parsed : ParserSites.parse q.policy q.pattern with
  | error error => simp [parsed] at analyzed
  | ok tree =>
    rw [parsed] at analyzed
    obtain ⟨graph, compiled, branch⟩ := Option.bind_eq_some_iff.mp analyzed
    obtain ⟨inner, inspected, same⟩ := Option.map_eq_some_iff.mp branch
    obtain rfl := Sum.inr.inj same
    have a4Inspected := (publication_replays_original_graph resources graph (eraseAnchors tree.expr) u q).symm.trans inspected
    obtain ⟨raw, invoked, validated⟩ := Option.bind_eq_some_iff.mp a4Inspected
    have fromWorker := invoked
    unfold invoke at fromWorker
    rw [selected] at fromWorker
    obtain ⟨report, scanned, restored⟩ := Option.map_eq_some_iff.mp fromWorker
    have dispatched := (MatchArena.invoke_eq compiled (worker u.backend) u.orientation
      (limits q u.clock) q.subject u.ms).symm.trans invoked
    have observedRaw : inner = observed u.backend u.orientation q graph u.t raw :=
      Option.some.inj (inspected.symm.trans ((MatchArena.inspect_eq compiled u q).trans
        (MatchOrient.observe_exact dispatched u.t u.strict)))
    have stop : report.stop = .decided true := by
      apply (MatchRelG1Nfa.observed_nfa_stop u.backend u.orientation q graph u.t u.ms report).1.mp
      rwa [observedRaw, ← restored] at yes
    have rawExact : raw = nfaRaw q.subject u.ms report :=
      restored.symm.trans (MatchRelC4.raw_witness_restored u.orientation q.subject u.ms report)
    have witness : inner.data.witness = some (MatchReport.makeWitness q.subject) := by
      rw [observedRaw, rawExact]
      change (MatchReport.afterCheck (parameters q graph u.t) q.subject
        (nfaRaw q.subject u.ms report) u.t.validationMs).witness = _
      rw [(MatchReport.kept ..).1]
      apply (MatchReport.chosen_exact ..).mpr
      simp [nfaRaw, MatchOrient.nfaCode, MatchOrient.decision, MatchOrient.emit, stop]
    have wf := (MatchArena.built compiled).1
    obtain ⟨replay, replayed, bit, visits⟩ := original_decision wf q u scanned stop
    refine ⟨tree, graph, report, raw, replay, rfl, compiled, wf, scanned, stop, rawExact, witness, ?_, bit, visits⟩
    intro evidence publishedWitness
    obtain rfl := Option.some.inj (publishedWitness.symm.trans witness)
    obtain ⟨record, checked, same⟩ := Option.map_eq_some_iff.mp validated
    exact ⟨replayed, (congrArg Observation.data same) ▸ checked⟩

theorem configured_nfa_yes_publication {ext : RegexConfig.Error → String} {job : Job}
    {config : Checked} {header : ByteArray} (platform : 100000 ≤ job.rs.wordMax)
    (typed : MatchConfig.Typed job.rs.wordMax job.flags)
    (started : startup ext job = .ok (config, header))
    (selection : RegexConfig.Selection) (measurements : Run)
    (selected : worker selection.backend = .nfa) {x : Observation}
    (analyzed : directAnalyze job.rs (request job config) (MatchRelF3.selectedRun selection measurements) =
      some (.inr x)) (yes : x.data.verdict = .yes) :
    let q := request job config
    let u := MatchRelF3.selectedRun selection measurements
    ∃ tree graph report raw replay,
      ParserSites.parse q.policy q.pattern = .ok tree ∧
      RustNfaCompile.fromExpr job.rs (eraseAnchors tree.expr) = some graph ∧
      nfaScan job.rs graph u.orientation (limits q u.clock) q.subject = some report ∧
      report.stop = .decided true ∧
      x.data.witness = some (MatchReport.makeWitness job.subject) ∧
      MatchRelA4.validate graph job.rs.stateSlots (sourceWord job.subject) = some replay ∧
      replay.exit.bit = true ∧ replay.visits ≤ report.transitions ∧
      let doc := MatchReport.normalized (parameters q graph u.t) raw u.t.validationMs u.t.renderingMs
        (.yes job.subject)
      let reply := MatchCLI.Reply.normal doc
      MatchArena.runDirect ext job u =
        if MatchCLI.elapsed (.result reply) < 2 ^ 128 then
          some ⟨MatchCLI.exitCode (MatchConfig.policy config job.rule) .yes,
            header ++ MatchText.bytes job.stats reply, ByteArray.empty⟩
        else none := by
  let q := request job config
  let u := MatchRelF3.selectedRun selection measurements
  obtain ⟨tree, graph, report, raw, replay, parsed, compiled, _, scanned, decided, sameRaw, witness,
    replayOn, bit, visits⟩ := selected_nfa_yes_replays (u := u) selected analyzed yes
  have sized := MatchArena.startup_size platform typed started
  obtain ⟨publishedGraph, publishedRaw, d, origin, decision, _, _, _, _, _, _, process⟩ :=
    MatchRelF3.process_matches_report sized parsed started selection measurements analyzed
  have exactGraph : publishedGraph = graph := Option.some.inj (origin.1.1.symm.trans compiled)
  subst publishedGraph
  have used : publishedRaw = raw := by
    have working := origin.2.1
    rw [MatchArena.runWorker, show worker u.backend = .nfa from selected, MatchArena.invoke] at working
    change (nfaScan job.rs graph u.orientation (limits q u.clock) q.subject).map
      (fun r => receive u.orientation (nfaRaw (send u.orientation q.subject) u.ms r)) =
        some publishedRaw at working
    rw [scanned, Option.map_some] at working
    have sent : receive u.orientation (nfaRaw (send u.orientation q.subject) u.ms report) = raw :=
      (MatchRelC4.raw_witness_restored ..).trans sameRaw.symm
    exact Option.some.inj (working.symm.trans (congrArg some sent))
  subst publishedRaw
  have positive : raw.code = .found := by rw [sameRaw]; simp [nfaRaw, MatchOrient.nfaCode,
    MatchOrient.emit, MatchOrient.decision, decided]
  have dPositive : d = .yes job.subject := by
    rw [positive] at decision
    exact (Option.some.inj decision).symm
  subst d
  exact ⟨tree, graph, report, raw, replay, parsed, compiled, scanned, decided, witness,
    (replayOn _ witness).1, bit, visits, by simpa only [yes] using process⟩

end RegexRel.MatchRelG2NfaReplay
