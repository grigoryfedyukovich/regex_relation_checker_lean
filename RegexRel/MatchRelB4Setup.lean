module

public import RegexRel.MatchRelB4Coherence
public import RegexRel.MatchArena
public import RegexRel.MatchRelB1ExitOverride

@[expose] public section
namespace RegexRel.MatchRelB4

open MatchConfig (Job Typed request startup)
open MatchArena (Room directAnalyze runDirect)
open MatchOrient (Run Delivered)
open MatchCLI (rejectedBy)
open RegexConfig (Config Error loadRaw)

/-- The actual configured execution dispatches a rejected explicit exit-code
    override directly to the startup process. -/
theorem invalid_override_before_parse (job : Job) (render : Error → String) (run : Run)
    (raw : Config) (code : Int)
    (loaded : loadRaw job.rs.wordMax (MatchConfig.input job.files) = .ok raw)
    (supplied : job.flags.ciExitCode = some code)
    (invalid : code < 1 ∨ 255 < code) :
    runDirect render job run = some (MatchConfig.refusedProcess render .exitCode) := by
  rw [runDirect,
    (MatchRelB1.invalid_exit_override_startup job render raw code loaded supplied invalid).1]

/-- Startup failure, parse failure and logical capacity shortage are handled
    before selection of the unique coherent compiled artifact. -/
theorem configured_setup_outcomes (job : Job) (render : Error → String) (run : Run)
    (platform : 100000 ≤ job.rs.wordMax) (typed : Typed job.rs.wordMax job.flags) :
    match startup render job with
    | .error failure => MatchConfig.Early render job failure ∧ runDirect render job run = some failure
    | .ok (config, bytes) =>
      let q := request job config
      match ParserSites.parse q.policy q.pattern with
      | .error fault =>
        ParserSites.Origin fault.report ∧
        directAnalyze job.rs q run = some (.inl (rejectedBy q run.t fault.report)) ∧
        runDirect render job run =
          (MatchLines.runLines run.guardT job.stats (MatchConfig.policy config job.rule)
            (rejectedBy q run.t fault.report)).map (MatchConfig.attach bytes)
      | .ok tree =>
        (directAnalyze job.rs q run = none ↔ ¬ Room job.rs tree.expr) ∧
          (Room job.rs tree.expr → ∃! graph,
            CompiledGraph job config tree graph ∧ Delivered render job config bytes run tree graph) := by
  cases started : startup render job with
  | error failure =>
    exact ⟨(MatchConfig.startup_error ..).mp started, by rw [runDirect, started]⟩
  | ok state =>
    obtain ⟨config, bytes⟩ := state
    dsimp only
    have all := (MatchArena.contract render job run platform typed).2.2.2 config bytes started
    cases parsed : ParserSites.parse (request job config).policy (request job config).pattern with
    | error fault =>
      obtain ⟨origin, stopped⟩ := MatchRelB2.rejected_never_runs_worker _ _ parsed
      exact ⟨origin, stopped job.rs run, all.2.1 fault parsed⟩
    | ok tree =>
      have actual := all.2.2 tree parsed
      refine ⟨actual.1, ?_⟩
      intro room
      obtain ⟨graph, complete, unique⟩ := compiled_graph_coherent all.1 parsed room
      have delivery : Delivered render job config bytes run tree graph := by
        obtain ⟨ready, built, _⟩ := complete
        exact MatchOrient.deliver started parsed built run
      exact ⟨graph, ⟨complete, delivery⟩, fun other related => unique other related.1⟩

end RegexRel.MatchRelB4
