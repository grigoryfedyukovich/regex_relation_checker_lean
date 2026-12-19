module

public import RegexRel.MatchRelG1Profile
public import RegexRel.MatchRelB4Coherence
public import RegexRel.MatchRelF3ConfiguredJson

@[expose] public section
namespace RegexRel.MatchRelG2

open MatchJSON MatchCLI MatchReport
open MatchConfig (Job Checked Sized request startup)
open MatchOrient (Run Observation mode metadata parameters)
open MatchSource (Samples clock)
open MatchRelF3

def timedMeasurements (measurements : Run) (samples : Samples) (terminal : Nat) : Run :=
  {measurements with clock := clock samples, ms := clock samples terminal}

structure Publication (ext : RegexConfig.Error → String) (j : Job) (c : Checked) (configBytes : ByteArray)
    (selection : RegexConfig.Selection) (measurements : Run) (samples : Samples) (terminal : Nat)
    (raw : RawResult) (x : Observation) (doc : Document) : Prop where
  verdict : status (.normal doc) = x.data.verdict
  counters : doc.pre.counters = x.data.counters
  phases : doc.pre.phases = x.data.phases
  settings : doc.pre.settings = x.data.cfg
  workerTime : doc.pre.phases.backend = clock samples terminal
  validationTime : doc.pre.phases.validate = charge raw.code measurements.t.validationMs
  renderingTime : doc.renderingMs = measurements.t.renderingMs
  exitCode : ((MatchCLI.exitCode (MatchConfig.policy c j.rule) x.data.verdict).toNat : Int) =
    if fails j.rule x.data.verdict then c.val.ciExitCode else 0
  text : MatchArena.runDirect ext j (selectedRun selection (timedMeasurements measurements samples terminal)) =
    if elapsed (.result (.normal doc)) < 2 ^ 128 then
      some ⟨MatchCLI.exitCode (MatchConfig.policy c j.rule) x.data.verdict,
        configBytes ++ MatchText.bytes j.stats (.normal doc), ByteArray.empty⟩
    else none
  json : runConfiguredJson ext j selection (timedMeasurements measurements samples terminal) =
    if elapsed (.result (.normal doc)) < 2 ^ 128 then
      .ok ⟨MatchCLI.exitCode (MatchConfig.policy c j.rule) x.data.verdict,
        configBytes ++ jsonBytes selection.backend (mode selection.orientation) (.normal doc),
        ByteArray.empty⟩
    else .error (.rendering .timingOverflow)

theorem publication_of_certificate {ext : RegexConfig.Error → String} {j : Job} {c : Checked}
    {configBytes} (started : startup ext j = .ok (c, configBytes)) (size : Sized j.rs.wordMax c.val)
    {z : RustParserRecursive.Parsed} (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z)
    {g : RustNfaArena.Nfa} (ready : MatchArena.Ready j.rs z.expr g)
    {selection : RegexConfig.Selection} {measurements : Run} {samples : Samples}
    {profile : MatchRelE3.Profile} {tests : List AnalysisFirstStop.Test} {terminal : Nat}
    {raw : RawResult} {x : Observation}
    (cert : MatchRelG1.RouteCertificate j c (selectedRun selection measurements)
      samples z g profile tests terminal raw x) :
    ∃ d, asDecision j.subject raw.code = some d ∧
      Publication ext j c configBytes selection measurements samples terminal raw x
        (normalized (parameters (request j c) g measurements.t) raw
          measurements.t.validationMs measurements.t.renderingMs d) := by
  let supplied := timedMeasurements measurements samples terminal
  let u := selectedRun selection supplied
  have analysis : MatchArena.directAnalyze j.rs (request j c) u = some (.inr x) := by
    rw [MatchArena.analysis_eq]
    exact cert.analysis
  obtain ⟨canonical, rawUnique, _, _, evaluated⟩ := MatchArena.raw_exact size parsed ready u
  have same : raw = canonical := (rawUnique raw).mp cert.rawRun
  subst canonical
  have source : MatchArena.Origin j c z u x (g, raw) :=
    ⟨ready, cert.rawRun, Sum.inr.inj (Option.some.inj (analysis.symm.trans evaluated))⟩
  have unique (pair) (origin : MatchArena.Origin j c z u x pair) : pair = (g, raw) := by
    obtain ⟨canonical, _, identifies⟩ := MatchArena.direct_origin size parsed analysis
    exact (identifies pair origin).trans (identifies (g, raw) source).symm
  obtain ⟨textGraph, textRaw, decision, textOrigin, hd, _, verdict, counters, phases, settings,
    rendering, textBytes⟩ :=
    process_matches_report size parsed started selection supplied analysis
  obtain ⟨jsonGraph, jsonRaw, jsonDecision, jsonOrigin, jhd, _, jsonBytesExact⟩ :=
    configured_json_process size parsed started selection supplied analysis
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (unique _ textOrigin)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (unique _ jsonOrigin)
  have decisionEq : jsonDecision = decision := Option.some.inj (jhd.symm.trans hd)
  subst jsonDecision
  refine ⟨decision, hd, ⟨verdict, counters, phases, settings, ?_, rfl, rendering,
    (MatchConfig.policy_exit c j.rule x.data.verdict).1, textBytes, jsonBytesExact⟩⟩
  exact (congrArg Phases.backend phases).trans (cert.exactVerdicts.elapsed.trans cert.terminalElapsed)

end RegexRel.MatchRelG2
