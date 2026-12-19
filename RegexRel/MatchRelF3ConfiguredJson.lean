module

public import RegexRel.MatchRelF3Json

@[expose] public section
namespace RegexRel.MatchRelF3

open MatchJSON MatchCLI MatchReport
open MatchConfig (Job Checked Sized request startup)
open MatchOrient (Run Observation parameters mode worker metadata)

def reportDecision (record : Record) : Option Decision :=
  match record.verdict with
  | .yes => record.witness.map (fun witness => .yes witness.value)
  | .no => record.input.map .no
  | .unknown =>
    if record.id = "match.state_limit" then some (.unknown true)
    else if record.id = "match.timeout" then some (.unknown false)
    else none
  | .unsupported => none

def reportDocument (renderingMs : Nat) (record : Record) : Option Document :=
  (reportDecision record).map fun decision =>
    ⟨⟨decision, record.cfg, record.counters, record.phases⟩, renderingMs⟩

theorem report_decision_exact (p : Parameters) (s : String) (r : RawResult) (v : Nat)
    (faithful : Faithful s r) :
    reportDecision (afterCheck p s r v) = asDecision s r.code := by
  obtain ⟨w, i, verdict⟩ := kept p s r v
  have payload := public_preserved p s r v
  rw [assemble] at payload
  have id : (afterCheck p s r v).id = ident r.code := congrArg (fun x => x.2.2.1) payload
  cases k : r.code with
  | found =>
    have exactWitness := (chosen_exact r s).mpr ⟨k, faithful k⟩
    simp only [reportDecision, verdict, k, verdictOf, w, exactWitness, Option.map_some,
      makeWitness, asDecision]
  | exhausted => simp [reportDecision, verdict, k, verdictOf, i, asDecision]
  | limit => simp [reportDecision, verdict, k, verdictOf, id, ident, asDecision]
  | timeout => simp [reportDecision, verdict, k, verdictOf, id, ident, asDecision]
  | unsupported => simp [reportDecision, verdict, k, verdictOf, id, ident, asDecision]

theorem report_document_exact (p : Parameters) (s : String) (r : RawResult) (v u : Nat)
    (faithful : Faithful s r) :
    reportDocument u (afterCheck p s r v) = (asDecision s r.code).map (normalized p r v u) := by
  rw [reportDocument, report_decision_exact p s r v faithful]
  cases h : asDecision s r.code with
  | none => rfl
  | some d =>
    have fields := normalized_fields p s r v u d
    simp only [Option.map_some, Option.some.injEq]
    rw [← fields.1, ← fields.2.1, ← fields.2.2.1]
    rfl

inductive ConfiguredJsonError where
  | analysisUnavailable
  | reportShape
  | rendering (err : JsonPublishError)
  deriving DecidableEq, Repr

def emitJson (selection : RegexConfig.Selection) (ci : CI) (configBytes : ByteArray)
    (outcome : Outcome) : Except ConfiguredJsonError Process :=
  match renderJson selection.backend (mode selection.orientation) ci outcome with
  | .ok process => .ok (MatchConfig.attach configBytes process)
  | .error err => .error (.rendering err)

theorem emit_json_exact (selection : RegexConfig.Selection) (ci : CI) (headerBytes : ByteArray)
    (reply : Reply) :
    emitJson selection ci headerBytes (.result reply) =
      if elapsed (.result reply) < 2 ^ 128 then
        .ok ⟨exitCode ci (status reply),
          headerBytes ++ jsonBytes selection.backend (mode selection.orientation) reply, ByteArray.empty⟩
      else .error (.rendering .timingOverflow) := by
  rw [emitJson, selected_json_exact]
  by_cases fits : elapsed (.result reply) < 2 ^ 128
  · rw [ite_eq_left fits, ite_eq_left fits]
    rfl
  · rw [ite_eq_right fits, ite_eq_right fits]

def runConfiguredJson (ext : RegexConfig.Error → String) (j : Job)
    (selection : RegexConfig.Selection) (measurements : Run) : Except ConfiguredJsonError Process :=
  match startup ext j with
  | .error process => .ok process
  | .ok (c, bytes) =>
    let u := selectedRun selection measurements
    let emit := emitJson selection (MatchConfig.policy c j.rule) bytes
    match MatchArena.directAnalyze j.rs (request j c) u with
    | none => .error .analysisUnavailable
    | some (.inl outcome) => emit outcome
    | some (.inr x) =>
      match reportDocument u.t.renderingMs x.data with
      | none => .error .reportShape
      | some doc => emit (.result (.normal doc))

theorem configured_json_process {j : Job} {c : Checked} (size : Sized j.rs.wordMax c.val)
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
      let doc := normalized (parameters (request j c) g u.t) raw u.t.validationMs u.t.renderingMs d
      let reply := Reply.normal doc
      runConfiguredJson ext j selection measurements =
        if elapsed (.result reply) < 2 ^ 128 then
          .ok ⟨exitCode (MatchConfig.policy c j.rule) x.data.verdict,
            configBytes ++ jsonBytes selection.backend (mode selection.orientation) reply,
            ByteArray.empty⟩
        else .error (.rendering .timingOverflow) := by
  let u := selectedRun selection measurements
  obtain ⟨g, raw, d, source, decision, labels, verdict, _⟩ :=
    process_matches_report size parsed started selection measurements observed
  obtain ⟨canonical, unique, guarantee, _, _⟩ := MatchArena.raw_exact size parsed source.1 u
  have same : raw = canonical := (unique raw).mp source.2.1
  subst canonical
  have faithful := forward_faithful guarantee.1.1
  have record : x.data = afterCheck (parameters (request j c) g u.t) j.subject raw u.t.validationMs :=
    congrArg Observation.data source.2.2
  have doc : reportDocument u.t.renderingMs x.data =
      some (normalized (parameters (request j c) g u.t) raw u.t.validationMs u.t.renderingMs d) := by
    rw [record, report_document_exact _ _ _ _ _ faithful, decision]
    rfl
  refine ⟨g, raw, d, source, decision, labels, ?_⟩
  dsimp only
  rw [runConfiguredJson, started]
  dsimp only
  rw [observed]
  dsimp only
  rw [doc]
  dsimp only
  rw [emit_json_exact, verdict]

end RegexRel.MatchRelF3
