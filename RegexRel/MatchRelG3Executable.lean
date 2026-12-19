module
public import RegexRel.MatchRelG3TwoMaps
public import RegexRel.MatchRelG3CliEndpointRelease
@[expose] public section
namespace RegexRel.MatchRelG3Executable

open MatchRelG3NativeModel (Address exampleAddress)
open MatchRelG3Total (Explains emit)
open MatchRelG3ConfigFile (Services)
open MatchRelG3CliEndpoint (Input Format platform target)
open MatchRelG3LiveMaps (bucketSeed)
open MatchRelG3CliControl (captured textOutput jsonOutput)
open MatchRelG3Diagnostic (debugArgs)
open MatchRelA4PrettyFormatter (capturedContainerPretty)
open MatchConfig (Job Checked)
open MatchOrient (Run mode)
open MatchSource (Samples)
open RegexConfig (Selection)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalForm)
open MatchRelD1MirInit (EdgeKey)

/-- Distinct collision choices for the two private derivative caches,
structural state interners and transition table. -/
structure Layout where
  address : Address
  privateHashes : MatchRelG3Measured.Hashes
  residual : Reg → UInt64
  frontier : NormalForm → UInt64
  transition : EdgeKey → UInt64

def collide : Layout :=
  ⟨exampleAddress,⟨fun _ => 0,fun _ => 0⟩,fun _ => 0,fun _ => 0,fun _ => 0⟩

def analyze (l : Layout) (j : Job) (c : Checked) (sel : Selection) (u : Run) (samples : Samples) :=
  MatchRelG3TwoMaps.analyze (bucketSeed l.residual) (bucketSeed l.frontier)
    (bucketSeed l.transition) l.address l.privateHashes j c sel u samples

theorem analyze_exact (l : Layout) (j : Job) (c : Checked) (sel : Selection) (u : Run)
    (samples : Samples) :
    analyze l j c sel u samples =
      MatchRelG3NativeModel.analyze l.address l.privateHashes j c sel u samples :=
  MatchRelG3TwoMaps.analyze_eq ..

/-- Start with decoded finite-width fields and run the typed configuration
visitor, single-call parser, compilation, chosen worker, validation and
the requested renderer. Successful default-file discovery is not assumed. -/
def process (input : Input) (services : Services I S) (format : Format I S)
    (states edges : Nat) (u : Run) (samples : Samples) (layout : Layout)
    (old : Nat) (argv : List String) :=
  let j := input.job services states edges
  let sel := input.options.selection
  captured.run
    ⟨input.startup services format states edges,
      fun c => analyze layout j c sel u samples,
      fun stats reply => textOutput stats reply old,
      fun reply => jsonOutput capturedContainerPretty sel.backend (mode sel.orientation) reply old,
      MatchCLI.status, MatchCLI.fails, debugArgs argv⟩
    ⟨input.options.json, j.stats, j.rule⟩

theorem process_exact (input : Input) (services : Services I S) (format : Format I S)
    (states edges : Nat) (u : Run) (samples : Samples) (l : Layout) (old : Nat) (argv : List String) :
    process input services format states edges u samples l old argv =
      MatchRelG3NativeModel.process l.address l.privateHashes
        (input.errorText services format) (input.job services states edges)
        input.options.selection u samples input.options.json old argv := by
  have callable : (fun c => analyze l (input.job services states edges) c input.options.selection u samples) =
      (fun c => MatchRelG3NativeModel.analyze l.address l.privateHashes
        (input.job services states edges) c input.options.selection u samples) :=
    funext fun _ => analyze_exact ..
  unfold process MatchRelG3NativeModel.process MatchRelG3CliControl.executableMatchReply
    MatchRelG3CliControl.executableMatch
  dsimp only
  rw [callable,input.startup_exact,MatchRelG3Config.executable_startup_eq]

theorem typed_release (input : Input) (services : Services I S) (format : Format I S)
    (states edges : Nat) (u : Run) (samples : Samples) :
    let j := input.job services states edges
    let sel := input.options.selection
    ∃! x, Explains (input.errorText services format) j sel u samples x ∧
      ∀ layout old argv, process input services format states edges u samples layout old argv =
        emit j sel u input.options.json x := by
  obtain ⟨outcome,ok,one⟩ :=
    MatchRelG3NativeModel.release_all_inputs (j := input.job services states edges)
      (platform states edges) (input.job_typed ..) (target states edges)
      input.subjectFits (input.errorText services format) input.options.selection u samples
  dsimp only
  refine ⟨outcome,⟨ok.1,?_⟩,fun x hx => ?_⟩
  · intro layout old argv
    rw [process_exact,ok.2]
  · exact (MatchRelG3Total.unique_outcome (j := input.job services states edges)
      (platform states edges) (input.job_typed ..) (input.errorText services format)
      input.options.selection u samples).unique hx.1 ok.1

theorem insensitive (input : Input) (services : Services I S) (format : Format I S)
    (states edges : Nat) (u : Run) (samples : Samples) (l : Layout) (old : Nat) (argv : List String) :
    process input services format states edges u samples l old argv =
      process input services format states edges u samples collide 0 [] := by
  obtain ⟨_,⟨_,same⟩,_⟩ := typed_release input services format states edges u samples
  exact (same l old argv).trans (same collide 0 []).symm

end RegexRel.MatchRelG3Executable
