module

public import RegexRel.MatchRelG2Startup
public import RegexRel.MatchLines

@[expose] public section
namespace RegexRel.MatchRelG2

open MatchConfig (Job Checked request startup attach policy)
open MatchOrient (Run)
open MatchArena (directAnalyze runDirect)
open MatchCLI (Process CI Outcome Issue SyntaxError FitsTime rejectedBy syntaxBytes earlyDoc)
open RegexConfig (Error)

theorem text_refusal_iff {guard stats : Bool} {ci : CI} {outcome : Outcome} :
    MatchLines.runLines guard stats ci outcome = none ↔ ¬ FitsTime outcome := by
  constructor
  · intro failed fits
    obtain ⟨process, explained⟩ := (MatchLines.lines_domain guard stats ci outcome).mpr fits
    have rendered := (MatchLines.explained_iff guard stats ci outcome process).mpr explained
    rw [failed] at rendered
    contradiction
  · intro overflow
    cases rendered : MatchLines.runLines guard stats ci outcome with
    | none => rfl
    | some process =>
      exact (overflow ((MatchLines.lines_domain ..).mp
        ⟨process, (MatchLines.explained_iff ..).mp rendered⟩)).elim

theorem frontend_syntax_process {job : Job} {config : Checked} {header : ByteArray}
    {formatError : Error → String} (run : Run)
    (started : startup formatError job = .ok (config, header))
    (fault : ParserSites.Fault) (issue : SyntaxError)
    (failed : ParserSites.parse (request job config).policy job.pattern = .error fault)
    (category : fault.report = .invalid issue) :
    let q := request job config
    ParserSites.Origin fault.report ∧ MatchCLI.severity fault.report = .syntax ∧
    RustParserAnchors.checkedWhole q.policy q.pattern = .error fault.raw ∧
    directAnalyze job.rs q run = some (.inl (.invalid issue)) ∧
    runDirect formatError job run = some ⟨2, header, syntaxBytes issue⟩ := by
  have raw := (ParserSites.parse_eq (request job config).policy job.pattern).symm.trans
    (congrArg ParserSites.forget failed)
  have refusal := MatchRelB2.rejected_never_runs_worker (request job config) fault failed
  have dispatch := refusal.2 job.rs run
  rw [category] at dispatch
  refine ⟨refusal.1, by rw [category]; rfl, raw, dispatch, ?_⟩
  rw [runDirect, started]
  dsimp only
  rw [dispatch]
  simp [rejectedBy, MatchOrient.render, MatchLines.runLines, attach, MatchCLI.syntaxProcess, MatchCLI.inputError]

theorem frontend_unsupported_process {job : Job} {config : Checked} {header : ByteArray}
    {formatError : Error → String} (run : Run)
    (started : startup formatError job = .ok (config, header))
    (fault : ParserSites.Fault) (issue : Issue)
    (failed : ParserSites.parse (request job config).policy job.pattern = .error fault)
    (category : fault.report = .declined issue) :
    let q := request job config
    let ci := policy config job.rule
    let outcome : Outcome := .result (.declined (earlyDoc q run.t issue))
    ParserSites.Origin fault.report ∧ MatchCLI.severity fault.report = .unsupported ∧
    directAnalyze job.rs q run = some (.inl outcome) ∧
    (runDirect formatError job run = none ↔ 2^128 ≤ run.t.parsingMs + run.t.renderingMs) ∧
    ∀ process : Process, runDirect formatError job run = some process →
      ∃ body, MatchLines.Explained run.guardT job.stats ci outcome body ∧
        process = attach header body ∧ process.err = ByteArray.empty ∧
        (process.code.toNat : Int) = (if job.rule = .unknown ∨ job.rule = .nonYes
          then config.val.ciExitCode else 0) ∧
        MatchText.observeText ci body = some (.answer .unsupported) := by
  dsimp only
  let q := request job config
  let ci := policy config job.rule
  let outcome : Outcome := .result (.declined (earlyDoc q run.t issue))
  have refusal := MatchRelB2.rejected_never_runs_worker q fault failed
  have analyzed := refusal.2 job.rs run
  rw [category] at analyzed
  change directAnalyze job.rs q run = some (.inl outcome) at analyzed
  have published : runDirect formatError job run =
      (MatchLines.runLines run.guardT job.stats ci outcome).map (attach header) := by
    rw [runDirect, started]
    dsimp only
    rw [analyzed]
    rfl
  refine ⟨refusal.1, by rw [category]; rfl, analyzed, ?_, ?_⟩
  · rw [published, Option.map_eq_none_iff, text_refusal_iff]
    have timing := MatchCLI.rejection_fits q run.t (.declined issue)
    change FitsTime outcome ↔ _ at timing
    simp only [MatchCLI.severity, true_implies] at timing
    rw [timing]
    omega
  · intro process delivered
    rw [published] at delivered
    obtain ⟨body, found, framed⟩ := Option.map_eq_some_iff.mp delivered
    have explained := (MatchLines.explained_iff ..).mp found
    obtain ⟨code, stderr, view⟩ := MatchLines.explained_view explained
    subst process
    refine ⟨body, explained, rfl, stderr, ?_, view⟩
    change (body.code.toNat : Int) = _
    rw [code]
    change ((MatchCLI.exitCode ci .unsupported).toNat : Int) = _
    rw [(MatchConfig.policy_exit config job.rule .unsupported).1]
    cases job.rule <;> simp [MatchCLI.fails]

end RegexRel.MatchRelG2
