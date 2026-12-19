module

public import RegexRel.MatchRelG3FrontendBoundary
public import RegexRel.MatchRelG2JsonFrontend
public import RegexRel.MatchRelG2Complete

@[expose] public section
namespace RegexRel.MatchRelG3

open MatchConfig (Job Checked Typed Sized Early request startup policy attach)
open MatchArena (Room directAnalyze runDirect)
open MatchOrient (Run parameters)
open MatchRelF3 (selectedRun runConfiguredJson emitJson)
open MatchRelG2 (Publication)
open MatchCLI (rejectedBy)
open MatchReport (asDecision normalized)
open MatchSource (Samples)
open RustNfaCompile (stateCost edgeCost)

/-- On typed inputs, partition the actual entry point into startup, frontend,
    graph capacity, or admitted analysis. The final case derives its certified
    execution and publication from the same startup and text. -/
theorem typed_exclusion_classifier (job : Job) (formatError : RegexConfig.Error → String)
    (selection : RegexConfig.Selection) (measurements : Run) (samples : Samples)
    (platform : 100000 ≤ job.rs.wordMax) (typed : Typed job.rs.wordMax job.flags) :
    let u := selectedRun selection measurements
    match startup formatError job with
    | .error failure =>
      Early formatError job failure ∧ runDirect formatError job u = some failure ∧
        runConfiguredJson formatError job selection measurements = .ok failure
    | .ok (config, header) =>
      let q := request job config
      Sized job.rs.wordMax config.val ∧
      match ParserSites.parse q.policy q.pattern with
      | .error fault =>
        RustParserAnchors.checkedWhole q.policy q.pattern = .error fault.raw ∧
        ParserSites.Origin fault.report ∧
        ¬ RegexSourceLanguage.TextAdmission q.policy q.pattern.toList ∧
        directAnalyze job.rs q u = some (.inl (rejectedBy q u.t fault.report)) ∧
        runDirect formatError job u =
          (MatchLines.runLines u.guardT job.stats (policy config job.rule)
            (rejectedBy q u.t fault.report)).map (attach header) ∧
        runConfiguredJson formatError job selection measurements =
          emitJson selection (policy config job.rule) header (rejectedBy q u.t fault.report)
      | .ok tree =>
        ((job.rs.stateSlots < stateCost job.rs.wordMax tree.expr ∨
          job.rs.wordMax < stateCost job.rs.wordMax tree.expr ∨
          job.rs.edgeSlots < edgeCost job.rs.wordMax tree.expr) ∧
          directAnalyze job.rs q u = none ∧
          runDirect formatError job u = none ∧
          runConfiguredJson formatError job selection measurements = .error .analysisUnavailable) ∨
        (MatchRelB4.TextAdmitted job config ∧
          ∃! graph, MatchRelB4.CompiledGraph job config tree graph ∧
            ∃ profile tests terminal raw report,
              MatchRelG1.RouteCertificate job config u samples tree graph profile tests terminal raw report ∧
              ∃ decision, asDecision job.subject raw.code = some decision ∧
                Publication formatError job config header selection measurements samples terminal raw report
                  (normalized (parameters q graph measurements.t) raw
                    measurements.t.validationMs measurements.t.renderingMs decision)) := by
  let u := selectedRun selection measurements
  dsimp only
  cases started : startup formatError job with
  | error failure =>
    obtain ⟨json, text, _⟩ := MatchRelG2.json_startup_failure selection measurements started
    exact ⟨(MatchConfig.startup_error ..).mp started, text, json⟩
  | ok pair =>
    obtain ⟨config, header⟩ := pair
    dsimp only
    have size := MatchArena.startup_size platform typed started
    refine ⟨size, ?_⟩
    cases parsed : ParserSites.parse (request job config).policy (request job config).pattern with
    | error fault =>
      have exactRaw := (ParserSites.parse_eq (request job config).policy job.pattern).symm.trans
        (congrArg ParserSites.forget parsed)
      obtain ⟨origin, stopped⟩ := MatchRelB2.rejected_never_runs_worker _ fault parsed
      have text := (MatchArena.execution_eq ..).trans (MatchOrient.rejected_process started parsed u)
      have json := (MatchRelG2.json_frontend_rejection selection measurements started fault parsed).2
      exact ⟨exactRaw, origin, (ParserSites.refused ..).mpr ⟨fault, parsed⟩, stopped _ u, text, json⟩
    | ok tree =>
      by_cases ample : Room job.rs tree.expr
      · have admitted := (MatchRelB4.text_admitted_iff job config).mpr ⟨tree, parsed, ample⟩
        obtain ⟨found, read, complete⟩ :=
          MatchRelG2.match_process_complete platform typed started admitted selection measurements samples
        obtain rfl := Except.ok.inj (read.symm.trans parsed)
        exact .inr ⟨admitted, complete⟩
      · unfold Room at ample
        have deficiency : job.rs.stateSlots < stateCost job.rs.wordMax tree.expr ∨
            job.rs.wordMax < stateCost job.rs.wordMax tree.expr ∨
            job.rs.edgeSlots < edgeCost job.rs.wordMax tree.expr := by omega
        have absent := (MatchArena.direct_none (q := request job config) parsed job.rs u)
        rw [MatchArena.fit_erased, MatchArena.parsed_fit size parsed] at absent
        have analyzeNone := absent.mpr ample
        have json := (MatchRelG2.json_plan_unavailable selection measurements started size parsed).mpr ample
        have text : runDirect formatError job u = none := by
          rw [runDirect, started]
          dsimp only
          rw [analyzeNone]
          rfl
        exact .inl ⟨deficiency, analyzeNone, text, json⟩

end RegexRel.MatchRelG3
