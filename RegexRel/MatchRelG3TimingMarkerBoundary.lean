module

public import RegexRel.MatchRelG3TimingMarkerRendering
public import RegexRel.MatchRelG3FixtureTiming
public import RegexRel.MatchRelG2Publication
public import RegexRel.MatchRelB2Dot
public import RegexRel.MatchRelF3Json

@[expose] public section
namespace RegexRel.MatchRelG3

open MatchCLI MatchJSON MatchReport MatchRelF3 MatchRelG2
open MatchConfig (Job Checked Typed request startup)
open MatchOrient (Run Observation parameters)
open RustAstAdapter (Expr)
open RustParserRecursive (Parsed)
open RustPublicParsedMatch (sourceWord)
open MatchRelG1Resources (flatSamples)

theorem marker_json_recovers_decision (doc : Document) :
    markerReadJson (MatchRelF3.jsonBytes .automata .forward (.normal doc)) = some doc.pre.d := by
  rw [markerReadJson, MatchRelF3.baseline_json]
  change (decode (encode doc)).map (fun d => d.pre.d) = some doc.pre.d
  rw [decode_encode]
  rfl

def markerError (_ : RegexConfig.Error) : String := ""

def markerSelection : RegexConfig.Selection := ⟨.automata, .automata, .forward⟩

def markerRun : Run := ⟨.automata, .forward, fun _ => 0, 0, ⟨0, 0, 0, 0⟩, false, false⟩

def markerJob (positive literal stats : Bool) : Job :=
  { frontendFixture .ascii with
    rs := ⟨32, 32, 2^64 - 1⟩
    pattern := if positive then ".*" else "^a{2}$"
    subject := markerSubject literal
    stats }

def markerTree (positive : Bool) : Parsed :=
  if positive then
    ⟨.repeat (RustParserRecursive.dotNode (request (markerJob true true false) (polarityConfig .ascii)).policy
      ⟨0, 1⟩) 0 none ⟨0, 2⟩, 2⟩
  else fixtureTree

private theorem markerSubject_fits (literal : Bool) :
    (markerSubject literal).length + 1 ≤ 100000 := by
  cases literal
  · rw [marker_subject_spellings.2]
    decide +kernel
  · rw [marker_subject_spellings.1]
    decide +kernel

private theorem markerTree_verdict (positive literal : Bool) :
    sourceWord (markerSubject literal) ∈ (markerTree positive).expr.denote ↔ positive = true := by
  cases positive with
  | false =>
    change sourceWord (markerSubject literal) ∈ fixtureTree.expr.denote ↔ _
    rw [fixture_language]
    cases literal
    · rw [marker_subject_spellings.2]
      decide +kernel
    · rw [marker_subject_spellings.1]
      decide +kernel
  | true =>
    refine ⟨fun _ => rfl, fun _ => ?_⟩
    let policy := (request (markerJob true true false) (polarityConfig .ascii)).policy
    let atom := RustParserRecursive.dotNode policy ⟨0, 1⟩
    change sourceWord (markerSubject literal) ∈ (Expr.repeat atom 0 none ⟨0, 2⟩).denote
    simp only [Expr.denote, pow_zero, one_mul]
    let word := sourceWord (markerSubject literal)
    have checked : word.all (fun scalar =>
        policy.alphabet.admits scalar && decide (scalar.val ≠ 0x0A)) = true := by
      dsimp only [word]
      cases literal
      · rw [marker_subject_spellings.2]
        decide +kernel
      · rw [marker_subject_spellings.1]
        decide +kernel
    have allowed (scalar : Scalar) (hm : scalar ∈ word) :
        policy.alphabet.admits scalar = true ∧ scalar.val ≠ 0x0A := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using List.all_eq_true.mp checked scalar hm
    have accepts : ∀ scalar ∈ word, [scalar] ∈ atom.denote := by
      intro scalar hm
      exact (MatchRelB2.dot_node_exact policy ⟨0, 1⟩ scalar).mpr
        ⟨(allowed scalar hm).1, .inr (allowed scalar hm).2⟩
    refine Language.mem_kstar.mpr ⟨word.map (fun scalar => [scalar]), ?_, ?_⟩
    · have flat (xs : List Scalar) : xs = (xs.map fun scalar => [scalar]).flatten := by
        induction xs with
        | nil => rfl
        | cons first rest ih =>
          simp only [List.map_cons, List.flatten_cons, List.singleton_append]
          exact congrArg (List.cons first) ih
      exact flat word
    · intro part hm
      obtain ⟨scalar, hs, rfl⟩ := List.mem_map.mp hm
      exact accepts scalar hs

/-- The typed startup and frontend succeed for each subject at both polarities. -/
theorem marker_job_admitted (positive literal stats : Bool) :
    let j := markerJob positive literal stats
    let c := polarityConfig .ascii
    100000 ≤ j.rs.wordMax ∧ Typed j.rs.wordMax j.flags ∧
    startup markerError j = .ok (c, ByteArray.empty) ∧
    ParserSites.parse (request j c).policy j.pattern = .ok (markerTree positive) ∧
    MatchRelB4.TextAdmitted j c ∧
    (sourceWord j.subject ∈ MatchArena.source j c ↔ positive = true) ∧
    j.subject.length + 1 ≤ (request j c).cap := by
  let j := markerJob positive literal stats
  let c := polarityConfig .ascii
  have platform : 100000 ≤ j.rs.wordMax := by
    change 100000 ≤ (2^64 - 1 : Nat)
    decide +kernel
  have typed : Typed j.rs.wordMax j.flags := by
    simp [j, markerJob, frontendFixture, Typed]
  have started : startup markerError j = .ok (c, ByteArray.empty) :=
    (MatchConfig.startup_ok ..).mpr ⟨(MatchConfig.check_ok ..).mpr rfl, rfl⟩
  have parsed : ParserSites.parse (request j c).policy j.pattern = .ok (markerTree positive) := by
    apply (ParserSites.parse_ok ..).mpr
    cases positive <;> cbv
  have room : MatchArena.Room j.rs (markerTree positive).expr := by cases positive <;> cbv
  have admitted := (MatchRelB4.text_admitted_iff j c).mpr ⟨markerTree positive, parsed, room⟩
  have size := MatchArena.startup_size platform typed started
  have meaning := (MatchArena.parsed_profile size parsed).2
  refine ⟨platform, typed, started, parsed, admitted, ?_, markerSubject_fits literal⟩
  change sourceWord j.subject ∈ RegexSourceLanguage.PatternLanguage _ j.pattern.toList ↔ _
  rw [← meaning]
  exact markerTree_verdict positive literal

structure MarkerPublication (positive literal : Bool) (doc : Document) : Prop where
  decision : doc.pre.d = markerDecision positive (markerSubject literal)
  phases : doc.pre.phases = markerPhases
  rendering : doc.renderingMs = 0
  observation : ∃ x : Observation,
    MatchArena.directAnalyze (markerJob positive literal false).rs
      (request (markerJob positive literal false) (polarityConfig .ascii))
      (selectedRun markerSelection markerRun) = some (.inr x) ∧
    x.data.verdict = markerVerdict positive ∧
    (if positive then x.data.witness = some ⟨markerSubject literal, "in_language", (markerSubject literal).length⟩ ∧
        x.data.input = none
      else x.data.witness = none ∧ x.data.input = some (markerSubject literal))
  text : ∀ stats, MatchArena.runDirect markerError (markerJob positive literal stats)
    (selectedRun markerSelection markerRun) =
      some ⟨0, MatchText.bytes stats (.normal doc), ByteArray.empty⟩
  json : runConfiguredJson markerError (markerJob positive literal false) markerSelection markerRun =
      .ok ⟨0, jsonBytes .automata .forward (.normal doc), ByteArray.empty⟩

set_option maxHeartbeats 1000000 in
theorem marker_job_publishes (positive literal : Bool) :
    ∃ doc, MarkerPublication positive literal doc := by
  let j := markerJob positive literal false
  let c := polarityConfig .ascii
  let u := selectedRun markerSelection markerRun
  let samples := flatSamples 0
  obtain ⟨platform, typed, started, _, admitted, member, enough⟩ :=
    marker_job_admitted positive literal false
  obtain ⟨z, parsed, g, ⟨compiled, p, tests, terminal, raw, x, cert⟩, _⟩ :=
    MatchRelG1.match_relative_complete platform typed started admitted u samples
  have fit := cert.flat_fit 0 compiled.1.2.1 enough
  have verdict : x.data.verdict = markerVerdict positive := by
    cases positive
    · exact cert.exactVerdicts.no.mpr ⟨fit, fun h => Bool.noConfusion (member.mp h)⟩
    · exact cert.exactVerdicts.yes.mpr ⟨fit, member.mpr rfl⟩
  have size := MatchArena.startup_size platform typed started
  obtain ⟨d, hd, publication⟩ := publication_of_certificate started size parsed compiled.1 cert
  let doc := normalized (parameters (request j c) g markerRun.t) raw
    markerRun.t.validationMs markerRun.t.renderingMs d
  have decision : d = markerDecision positive (markerSubject literal) := by
    have belongs := ((decode_decision ..).mp hd).2
    have status : statusOf d = markerVerdict positive := publication.verdict.trans verdict
    cases positive <;> cases d <;> simp only [statusOf, markerVerdict, markerDecision,
      Bool.false_eq_true, ↓reduceIte, MatchReport.belongs] at status belongs ⊢ <;>
      first | contradiction | exact congrArg Decision.no belongs | exact congrArg Decision.yes belongs
  have zeroRaw := cert.terminalElapsed.trans (flat_clock_zero 0 terminal)
  have zeroExtract := raw_match_extraction_zero cert.rawRun
  have zeroCharge : charge raw.code 0 = 0 := by simp [charge]
  have phases : doc.pre.phases = markerPhases := by
    simp only [doc, normalized, basePhases, markerRun]
    change Phases.mk 0 0 raw.analysis raw.extraction (charge raw.code 0) = _
    rw [zeroRaw, zeroExtract, zeroCharge]
    rfl
  have rendering : doc.renderingMs = 0 := rfl
  have fits : elapsed (.result (.normal doc)) < 2^128 := by
    change sum doc.pre.phases doc.renderingMs < _
    rw [phases, rendering]
    decide +kernel
  have sameTime : timedMeasurements markerRun samples terminal = markerRun := by
    unfold timedMeasurements
    rw [show MatchSource.clock samples = fun _ => 0 from funext (flat_clock_zero 0)]
    rfl
  have exit : exitCode (MatchConfig.policy c j.rule) x.data.verdict = 0 := by
    rw [verdict]
    cases positive <;> rfl
  refine ⟨doc, decision, phases, rendering, ?_, ?_, ?_⟩
  · have observed : MatchArena.directAnalyze j.rs (request j c)
        (selectedRun markerSelection (timedMeasurements markerRun samples terminal)) = some (.inr x) := by
      rw [MatchArena.analysis_eq]
      exact cert.analysis
    rw [sameTime] at observed
    refine ⟨x, observed, verdict, ?_⟩
    rw [cert.exactVerdicts.witness, cert.exactVerdicts.input, verdict]
    cases positive <;> simp [markerVerdict, markerJob]
  · intro stats
    let j' := markerJob positive literal stats
    have start' : startup markerError j' = .ok (c, ByteArray.empty) := started
    have size' : MatchConfig.Sized j'.rs.wordMax c.val := size
    have parsed' : ParserSites.parse (request j' c).policy j'.pattern = .ok z := parsed
    have cert' : MatchRelG1.RouteCertificate j' c u samples z g p tests terminal raw x :=
      ⟨cert.profile, cert.counterfactuals, cert.sampled, cert.rawRun, cert.analysis, cert.unique,
        cert.labels, cert.exactVerdicts, cert.earliest, cert.terminalIndex, cert.terminalElapsed,
        cert.metered⟩
    obtain ⟨e, he, publish⟩ :=
      publication_of_certificate start' size' parsed' compiled.1 cert'
    have e_eq : e = d := Option.some.inj (he.symm.trans hd)
    subst e
    have text := publish.text
    change MatchArena.runDirect markerError j' (selectedRun markerSelection
      (timedMeasurements markerRun samples terminal)) =
      (if elapsed (.result (.normal doc)) < 2^128 then
        some ⟨exitCode (MatchConfig.policy c j.rule) x.data.verdict,
          ByteArray.empty ++ MatchText.bytes stats (.normal doc), ByteArray.empty⟩ else none) at text
    rw [sameTime, ite_eq_left fits, exit, ByteArray.empty_append] at text
    exact text
  · have json := publication.json
    change runConfiguredJson markerError j markerSelection (timedMeasurements markerRun samples terminal) =
      (if elapsed (.result (.normal doc)) < 2^128 then
        .ok ⟨exitCode (MatchConfig.policy c j.rule) x.data.verdict,
          ByteArray.empty ++ jsonBytes .automata .forward (.normal doc), ByteArray.empty⟩
        else .error (.rendering .timingOverflow)) at json
    rw [sameTime, ite_eq_left fits, exit, ByteArray.empty_append] at json
    exact json

/-- Actual configured invocations collide in compact text at each definite
    polarity. Stats bytes determine the original decision uniquely, and
    configured JSON recovers it through the existing decoder. -/
theorem timing_marker_boundary (positive : Bool) :
    ∃ literal displayed : Document,
      MarkerPublication positive true literal ∧ MarkerPublication positive false displayed ∧
      MatchArena.runDirect markerError (markerJob positive true false) (selectedRun markerSelection markerRun) =
        MatchArena.runDirect markerError (markerJob positive false false) (selectedRun markerSelection markerRun) ∧
      MatchArena.runDirect markerError (markerJob positive true true) (selectedRun markerSelection markerRun) ≠
        MatchArena.runDirect markerError (markerJob positive false true) (selectedRun markerSelection markerRun) ∧
      runConfiguredJson markerError (markerJob positive true false) markerSelection markerRun ≠
        runConfiguredJson markerError (markerJob positive false false) markerSelection markerRun ∧
      markerReadStats literal displayed (MatchText.bytes true (.normal literal)) =
        some (markerDecision positive (markerSubject true)) ∧
      markerReadStats literal displayed (MatchText.bytes true (.normal displayed)) =
        some (markerDecision positive (markerSubject false)) ∧
      markerReadJson (jsonBytes .automata .forward (.normal literal)) =
        some (markerDecision positive (markerSubject true)) ∧
      markerReadJson (jsonBytes .automata .forward (.normal displayed)) =
        some (markerDecision positive (markerSubject false)) := by
  obtain ⟨a, ha⟩ := marker_job_publishes positive true
  obtain ⟨b, hb⟩ := marker_job_publishes positive false
  have distinct : a.pre.d ≠ b.pre.d := by
    rw [ha.decision, hb.decision]
    exact fun e => marker_subjects_ne (marker_decision_injective positive e)
  have stats := marker_stats_recovers_decisions a b distinct
  refine ⟨a, b, ha, hb, ?_, ?_, ?_, stats.1.trans (congrArg some ha.decision),
    stats.2.trans (congrArg some hb.decision), ?_, ?_⟩
  · rw [ha.text, hb.text,
      marker_compact_bytes ha.decision hb.decision ha.phases hb.phases ha.rendering hb.rendering]
  · rw [ha.text, hb.text]
    intro e
    exact distinct (marker_stats_injective (congrArg Process.out (Option.some.inj e)))
  · rw [ha.json, hb.json]
    intro e
    have out := congrArg (fun p : Process => markerReadJson p.out) (Except.ok.inj e)
    change markerReadJson (jsonBytes .automata .forward (.normal a)) =
      markerReadJson (jsonBytes .automata .forward (.normal b)) at out
    rw [marker_json_recovers_decision, marker_json_recovers_decision] at out
    exact distinct (Option.some.inj out)
  · rw [marker_json_recovers_decision, ha.decision]
  · rw [marker_json_recovers_decision, hb.decision]

end RegexRel.MatchRelG3
