module

public import RegexRel.MatchRelG3NfaReplayFixture
public import RegexRel.MatchRelF3ConfiguredJson

@[expose] public section

namespace RegexRel.MatchRelG2NfaReplay

open MatchConfig (Job Checked request startup)
open MatchOrient (Run Observation worker)
open RustPublicParsedMatch (sourceWord)

/-- The JSON entry consumes the same accepted observation as the validator.
An oversized rendering total leaves the source/replay receipt intact. -/
theorem configured_nfa_yes_json {ext : RegexConfig.Error → String} {job : Job}
    {config : Checked} {header : ByteArray} (started : startup ext job = .ok (config, header))
    (selection : RegexConfig.Selection) (measurements : Run)
    (selected : worker selection.backend = .nfa) {x : Observation}
    (analyzed : MatchArena.directAnalyze job.rs (request job config)
      (MatchRelF3.selectedRun selection measurements) = some (.inr x))
    (yes : x.data.verdict = .yes) :
    ∃ tree graph replay,
      ParserSites.parse (request job config).policy job.pattern = .ok tree ∧
      RustNfaCompile.fromExpr job.rs (RustParserAnchors.eraseAnchors tree.expr) = some graph ∧
      x.data.witness = some (MatchReport.makeWitness job.subject) ∧
      MatchRelA4.validate graph job.rs.stateSlots (sourceWord job.subject) = some replay ∧ replay.exit.bit = true ∧
      let doc : MatchJSON.Document :=
        ⟨⟨.yes job.subject, x.data.cfg, x.data.counters, x.data.phases⟩, measurements.t.renderingMs⟩
      let reply := MatchCLI.Reply.normal doc
      MatchRelF3.runConfiguredJson ext job selection measurements =
        if MatchCLI.elapsed (.result reply) < 2 ^ 128 then
          .ok ⟨MatchCLI.exitCode (MatchConfig.policy config job.rule) .yes,
            header ++ MatchRelF3.jsonBytes selection.backend (MatchOrient.mode selection.orientation) reply,
            ByteArray.empty⟩
        else .error (.rendering .timingOverflow) := by
  obtain ⟨tree, graph, _, _, replay, parsed, compiled, _, _, _, _, witness, replayOn, bit, _⟩ :=
    selected_nfa_yes_replays (u := MatchRelF3.selectedRun selection measurements) selected analyzed yes
  let doc : MatchJSON.Document :=
    ⟨⟨.yes job.subject, x.data.cfg, x.data.counters, x.data.phases⟩, measurements.t.renderingMs⟩
  have document : MatchRelF3.reportDocument measurements.t.renderingMs x.data = some doc := by
    simp [MatchRelF3.reportDocument, MatchRelF3.reportDecision, yes, witness, MatchReport.makeWitness, doc]
    rfl
  refine ⟨tree, graph, replay, parsed, compiled, witness, (replayOn _ witness).1, bit, ?_⟩
  rw [MatchRelF3.runConfiguredJson, started]
  dsimp only
  rw [analyzed]
  change (match MatchRelF3.reportDocument measurements.t.renderingMs x.data with
    | none => Except.error MatchRelF3.ConfiguredJsonError.reportShape
    | some body => MatchRelF3.emitJson selection (MatchConfig.policy config job.rule) header
        (.result (.normal body)) ) = _
  rw [document]
  exact MatchRelF3.emit_json_exact selection (MatchConfig.policy config job.rule) header (.normal doc)

namespace Controls

open MatchRelG3NfaReplayFixture

theorem reversed_unicode_json (formatError : RegexConfig.Error → String) :
    MatchRelF3.runConfiguredJson formatError job selection measurements =
      .ok ⟨0, MatchRelF3.jsonBytes .automata .reversed (.normal document), ByteArray.empty⟩ := by
  obtain ⟨_, _, _, _, _, _, _, _, output⟩ := configured_nfa_yes_json (starts formatError) selection
    measurements rfl analyzed_and_origin.1 rfl
  rw [output]
  rfl

end Controls

end RegexRel.MatchRelG2NfaReplay
