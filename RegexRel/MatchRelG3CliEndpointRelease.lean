module

public import RegexRel.MatchRelG3CliEndpointStartup
public import RegexRel.MatchRelG3DiagnosticRefine
public import RegexRel.MatchRelG3Total

@[expose] public section
namespace RegexRel.MatchRelG3CliEndpoint

open MatchRelG3ConfigFile (Services)
open MatchRelG3CliControl (captured textOutput jsonOutput)
open MatchRelG3Measured (Hashes)
open MatchRelG3Total (Explains emit)
open MatchOrient (Run mode)
open MatchSource (Samples)

/-- Single configured path from observed file operations and decoded Match
flags. Native-width flags, selection, and validation are built into the entry. -/
def Input.process (input : Input) (services : Services I S) (format : Format I S)
    (stateSlots edgeSlots : Nat) (hashes : Hashes) (u : Run) (samples : Samples)
    (old : Nat) (rawArgs : List String) : Option MatchCLI.Process :=
  let selection := input.options.selection
  let job := input.job services stateSlots edgeSlots
  captured.run
    ⟨input.startup services format stateSlots edgeSlots,
      fun config => MatchRelG3Integrated.analyze hashes job config selection u samples,
      fun stats reply => textOutput stats reply old,
      fun reply => jsonOutput MatchRelA4PrettyJson.prettyCall selection.backend (mode selection.orientation) reply old,
      MatchCLI.status, MatchCLI.fails, MatchRelG3Diagnostic.debugArgs rawArgs⟩
    ⟨input.options.json, job.stats, job.rule⟩

theorem Input.process_exact (input : Input) (services : Services I S) (format : Format I S)
    (stateSlots edgeSlots : Nat) (hashes : Hashes) (u : Run) (samples : Samples) (old : Nat)
    (rawArgs : List String) :
    input.process services format stateSlots edgeSlots hashes u samples old rawArgs =
      MatchRelG3Integrated.process hashes (input.errorText services format)
        (input.job services stateSlots edgeSlots) input.options.selection u samples
        input.options.json old (MatchRelG3Diagnostic.debugArgs rawArgs) := by
  unfold Input.process MatchRelG3Integrated.process
    MatchRelG3CliControl.executableMatchReply MatchRelG3CliControl.executableMatch
  rw [input.startup_exact, MatchRelG3Config.executable_startup_eq]

/-- This statement has no caller-provided startup, parse, graph, flags-width,
platform-width, subject-addressability, worker-selection or verdict premise. -/
theorem match_from_typed_cli (input : Input) (services : Services I S) (format : Format I S)
    (stateSlots edgeSlots : Nat) (u : Run) (samples : Samples) :
    let job := input.job services stateSlots edgeSlots
    let selection := input.options.selection
    ∃! outcome, Explains (input.errorText services format) job selection u samples outcome ∧
      ∀ hashes old rawArgs,
        input.process services format stateSlots edgeSlots hashes u samples old rawArgs =
          emit job selection u input.options.json outcome := by
  obtain ⟨outcome, ok, only⟩ := MatchRelG3Total.match_release_verified_model
    (j := input.job services stateSlots edgeSlots)
    (platform stateSlots edgeSlots) (input.job_typed ..)
    (target stateSlots edgeSlots) input.subjectFits (input.errorText services format)
    input.options.selection u samples
  refine ⟨outcome, ⟨ok.1, fun hashes old argv => ?_⟩, ?_⟩
  · rw [input.process_exact]
    exact ok.2 hashes input.options.json old (MatchRelG3Diagnostic.debugArgs argv)
  · intro other alternative
    exact only other ⟨alternative.1, MatchRelG3Total.all_processes
      (platform stateSlots edgeSlots) (input.job_typed ..)
      (target stateSlots edgeSlots) input.subjectFits alternative.1⟩

theorem Input.rejected_before_analysis (input : Input) (services : Services I S) (format : Format I S)
    (stateSlots edgeSlots : Nat) (hashes : Hashes) (u : Run) (samples : Samples)
    (old : Nat) (rawArgs : List String) {failure : MatchCLI.Process}
    (failed : input.startup services format stateSlots edgeSlots = .error failure) :
    input.process services format stateSlots edgeSlots hashes u samples old rawArgs = some failure := by
  unfold Input.process
  exact MatchRelG3CliControl.early_startup_returns captured _ _ failure failed

/-- A guard around the already-decoded input. None from the guard marks
nonrepresentable strings; a successful guard delegates every worker choice. -/
def processDecoded (opts : Options) (pattern subject : String)
    (services : Services I S) (format : Format I S) (stateSlots edgeSlots : Nat)
    (hashes : Hashes) (u : Run) (samples : Samples) (old : Nat) (rawArgs : List String) :
    Option MatchCLI.Process :=
  (ofDecoded opts pattern subject).bind fun input =>
    input.process services format stateSlots edgeSlots hashes u samples old rawArgs

theorem process_decoded_exact (input : Input) (services : Services I S) (format : Format I S)
    (stateSlots edgeSlots : Nat) (hashes : Hashes) (u : Run) (samples : Samples)
    (old : Nat) (args : List String) :
    processDecoded input.options input.pattern input.subject services format stateSlots edgeSlots hashes u samples old args =
      input.process services format stateSlots edgeSlots hashes u samples old args := by
  unfold processDecoded ofDecoded
  rw [dite_eq_left input.patternFits, dite_eq_left input.subjectFits]
  cases input
  rfl

end RegexRel.MatchRelG3CliEndpoint
