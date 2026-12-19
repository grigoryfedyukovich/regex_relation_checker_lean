module

public import RegexRel.MatchRelB4Setup
public import RegexRel.MatchRelB1Request

@[expose] public section
namespace RegexRel.MatchRelG2

open MatchConfig (Job Checked Typed Sized startup input attach)
open MatchOrient (Run render)
open MatchArena (directAnalyze runDirect)
open MatchCLI (Process)
open RegexConfig (Error Selection Invocation ValidConfig invocation)

/-- Any process result after typed startup is a rendering of the actual
    direct analysis, framed with the bytes of the same checked config. -/
theorem typed_startup_publication {job : Job} {config : Checked} {header : ByteArray}
    {formatError : Error → String} (selected : Selection) (run : Run)
    (route : run.backend = selected.backend ∧ run.orientation = MatchOrient.mode selected.orientation)
    (platform : 100000 ≤ job.rs.wordMax) (typed : Typed job.rs.wordMax job.flags)
    (started : startup formatError job = .ok (config, header)) :
    let invocationUsed : Invocation := ⟨config.val, selected, job.rs.wordMax⟩
    let q := MatchConfig.request job config
    invocation job.rs.wordMax (input job.files) job.flags selected = .ok invocationUsed ∧
    MatchRelB1.bindRequest invocationUsed job.pattern job.subject = (q, selected) ∧
    MatchOrient.worker run.backend =
      RustPublicMembership.implementation (MatchOrient.select selected.backend selected.inner) ∧
    run.orientation = MatchOrient.mode selected.orientation ∧
    ValidConfig config.val ∧ Sized job.rs.wordMax config.val ∧
    (job.showConfig = false → header = ByteArray.empty) ∧
    (job.showConfig = true → MatchConfig.Printable config.val ∧
      MatchConfig.decodeDisplay header = some config.val) ∧
    ∀ process : Process, runDirect formatError job run = some process ↔
      ∃ result body, directAnalyze job.rs q run = some result ∧
        render job config run.t run.guardT result = some body ∧
        process = attach header body := by
  have bound := MatchRelB1.request_bound job selected formatError config header platform typed started
  have hdr := ((MatchConfig.startup_ok ..).mp started).2
  have worker := (congrArg MatchOrient.worker route.1).trans (MatchOrient.selection selected.backend selected.inner).symm
  refine ⟨bound.1, bound.2.1, worker, route.2, config.property, MatchArena.startup_size platform typed started,
    ?_, ?_, ?_⟩
  · intro off
    rw [off] at hdr
    exact (Except.ok.inj hdr).symm
  · intro on
    rw [on] at hdr
    exact (MatchConfig.display_roundtrip _ config.property _).mp hdr
  · intro process
    rw [runDirect, started]
    constructor
    · intro published
      obtain ⟨body, output, framing⟩ := Option.map_eq_some_iff.mp published
      obtain ⟨result, analyzed, rendered⟩ := Option.bind_eq_some_iff.mp output
      exact ⟨result, body, analyzed, rendered, framing.symm⟩
    · rintro ⟨result, body, analyzed, rendered, rfl⟩
      simp [analyzed, rendered]

theorem startup_failure_channels {job : Job} {failure : Process} {formatError : Error → String}
    (failed : startup formatError job = .error failure) :
    (∀ run, runDirect formatError job run = some failure) ∧
      failure.out = ByteArray.empty ∧ failure.err ≠ ByteArray.empty ∧
      ((∃ reason, MatchConfig.Refused job.rs.wordMax job.files job.flags reason ∧
        failure = MatchConfig.refusedProcess formatError reason ∧ failure.code = 2) ∨
      (∃ config : Checked, MatchConfig.resolveJob job = .ok config ∧
        job.showConfig = true ∧ ¬ MatchConfig.Printable config.val ∧
        failure = MatchConfig.renderFailure ∧ failure.code = 3)) := by
  have early := (MatchConfig.startup_error ..).mp failed
  obtain ⟨out, err, _⟩ := MatchConfig.early_channels formatError job failure early
  refine ⟨fun run => by rw [runDirect, failed], out, err, ?_⟩
  rcases early with ⟨reason, diagnosed, rfl⟩ | ⟨config, checked, showing, overLimit, rfl⟩
  · exact .inl ⟨reason, diagnosed, rfl, rfl⟩
  · exact .inr ⟨config, checked, showing, overLimit, rfl, rfl⟩

end RegexRel.MatchRelG2
