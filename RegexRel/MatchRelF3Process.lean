module

public import RegexRel.MatchArena
public import RegexRel.MatchRelB1Request
public import RegexRel.MatchRelF2Bytes

@[expose] public section
namespace RegexRel.MatchRelF3

open MatchJSON MatchCLI MatchReport
open MatchConfig (Job Checked Sized request startup)
open MatchOrient (Run Observation parameters mode worker metadata)

def selectedRun (selection : RegexConfig.Selection) (measurements : Run) : Run :=
  {measurements with
    backend := selection.backend
    orientation := mode selection.orientation
    guardT := false}

/-- Publish the very report returned by configured analysis, retaining its
selected route, measured fields, and effective CI configuration. -/
theorem process_matches_report {j : Job} {c : Checked} (size : Sized j.rs.wordMax c.val)
    {z : RustParserRecursive.Parsed} (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z)
    {ext : RegexConfig.Error → String} {configBytes : ByteArray}
    (started : startup ext j = .ok (c, configBytes)) (selection : RegexConfig.Selection)
    (measurements : Run) {x : Observation}
    (observed : MatchArena.directAnalyze j.rs (request j c) (selectedRun selection measurements) =
      some (.inr x)) :
    let u := selectedRun selection measurements
    ∃ (g : RustNfaArena.Nfa) (raw : RawResult) (d : Decision), MatchArena.Origin j c z u x (g, raw) ∧
      asDecision j.subject raw.code = some d ∧
      x.labels = metadata selection.backend (mode selection.orientation) ∧
      let doc := normalized (parameters (request j c) g u.t) raw
        u.t.validationMs u.t.renderingMs d
      let reply := Reply.normal doc
      status reply = x.data.verdict ∧
      doc.pre.counters = x.data.counters ∧ doc.pre.phases = x.data.phases ∧
      doc.pre.settings = x.data.cfg ∧ doc.renderingMs = measurements.t.renderingMs ∧
      MatchArena.runDirect ext j u =
        if elapsed (.result reply) < 2 ^ 128 then
          some ⟨exitCode (MatchConfig.policy c j.rule) x.data.verdict,
            configBytes ++ MatchText.bytes j.stats reply, ByteArray.empty⟩
        else none := by
  let u := selectedRun selection measurements
  obtain ⟨⟨g, raw⟩, source, _⟩ := MatchArena.direct_origin size parsed observed
  obtain ⟨d, decision, consumed⟩ := MatchArena.direct_lines size parsed started source
  let doc := normalized (parameters (request j c) g u.t) raw u.t.validationMs u.t.renderingMs d
  let reply := Reply.normal doc
  have record : x.data = afterCheck (parameters (request j c) g u.t) j.subject raw u.t.validationMs :=
    congrArg Observation.data source.2.2
  have label : x.labels = metadata selection.backend (mode selection.orientation) :=
    congrArg Observation.labels source.2.2
  have verdict : status reply = x.data.verdict := by
    rw [record, (kept ..).2.2, ← ((decode_decision ..).mp decision).1, verdict_origin]
    rfl
  have fields := normalized_fields (parameters (request j c) g u.t) j.subject raw
    u.t.validationMs u.t.renderingMs d
  refine ⟨g, raw, d, source, decision, label, verdict, ?_, ?_, ?_, rfl, ?_⟩
  · rw [record]
    exact fields.1
  · rw [record]
    exact fields.2.1
  · rw [record]
    exact fields.2.2.1
  · change MatchArena.runDirect ext j u = _
    rw [consumed]
    change (MatchLines.runLines false j.stats (MatchConfig.policy c j.rule) (.result reply)).map
      (MatchConfig.attach configBytes) = _
    rw [MatchLines.run_lines, MatchBytes.run_ref, MatchText.runText]
    by_cases fits : elapsed (.result reply) < 2 ^ 128
    · rw [ite_eq_left fits, ite_eq_left fits]
      simp only [Option.map_some, MatchText.send, verdict, MatchConfig.attach, report]
      rfl
    · rw [ite_eq_right fits, ite_eq_right fits]
      rfl

end RegexRel.MatchRelF3
