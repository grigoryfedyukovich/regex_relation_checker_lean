module
public import RegexRel.MatchRelG3Executable
public import RegexRel.MatchRelG3NfaArrays
public import RegexRel.MatchRelA4NumericPublish
@[expose] public section
namespace RegexRel.MatchRelG3Concrete

open MatchRelG3Total (Explains emit)
open MatchRelG3ConfigFile (Services)
open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3LiveMaps (bucketSeed)
open MatchRelG3CliControl (captured textOutput jsonOutput)
open MatchRelG3Diagnostic (debugArgs)
open MatchRelA4Numeric (capturedNumericPretty)
open MatchConfig (Job Checked)
open MatchOrient (Run mode)
open MatchSource (Samples)
open RegexConfig (Selection)
open MatchRelC3Seen (bucketCalls bucketLaws)

structure Layout extends MatchRelG3Executable.Layout where
  subset : RustNfaMatch.Key → UInt64

def collide : Layout := ⟨MatchRelG3Executable.collide,fun _ => 0⟩

def analyze (l : Layout) (j : Job) (c : Checked) (sel : Selection) (u : Run) (samples : Samples) :=
  MatchRelG3NfaArrays.analyze (bucketSeed l.residual) (bucketSeed l.frontier)
    (bucketSeed l.transition) (bucketCalls l.subset) l.address l.privateHashes j c sel u samples

theorem analyze_exact (l : Layout) (j : Job) (c : Checked) (sel : Selection) (u : Run)
    (samples : Samples) :
    analyze l j c sel u samples =
      MatchRelG3Executable.analyze l.toLayout j c sel u samples := by
  rw [MatchRelG3Executable.analyze_exact]
  exact MatchRelG3NfaArrays.analyze_eq _ _ _ _ (bucketLaws l.subset) _ _ _ _ _ _ _

/-- The worker and independent check both run the array-backed epsilon closure.
The subset table and both residual stores use explicit collision buckets.
JSON includes the captured decimal pair table and fixed-width writer. -/
def process (input : Input) (services : Services I S) (format : Format I S)
    (states edges : Nat) (u : Run) (samples : Samples) (layout : Layout)
    (old : Nat) (argv : List String) :=
  let j := input.job services states edges
  let sel := input.options.selection
  captured.run
    ⟨input.startup services format states edges,
      fun c => analyze layout j c sel u samples,
      fun stats reply => textOutput stats reply old,
      fun reply => jsonOutput capturedNumericPretty sel.backend (mode sel.orientation) reply old,
      MatchCLI.status, MatchCLI.fails, debugArgs argv⟩
    ⟨input.options.json, j.stats, j.rule⟩

theorem process_exact (input : Input) (services : Services I S) (format : Format I S)
    (states edges : Nat) (u : Run) (samples : Samples) (l : Layout) (old : Nat) (argv : List String) :
    process input services format states edges u samples l old argv =
      MatchRelG3Executable.process input services format states edges u samples l.toLayout old argv := by
  simp only [process, MatchRelG3Executable.process, analyze_exact,
    MatchRelA4Numeric.captured_numeric_pretty_exact]

theorem typed_release (input : Input) (services : Services I S) (format : Format I S)
    (states edges : Nat) (u : Run) (samples : Samples) :
    let j := input.job services states edges
    let sel := input.options.selection
    ∃! x, Explains (input.errorText services format) j sel u samples x ∧
      ∀ layout old argv, process input services format states edges u samples layout old argv =
        emit j sel u input.options.json x := by
  obtain ⟨outcome,⟨ok,same⟩,one⟩ :=
    MatchRelG3Executable.typed_release input services format states edges u samples
  refine ⟨outcome,⟨ok,fun layout old argv => ?_⟩,fun x hx => one x ⟨hx.1,?_⟩⟩
  · rw [process_exact,same]
  · intro l old argv
    have obs := hx.2 ⟨l,fun _ => 0⟩ old argv
    rw [process_exact] at obs
    exact obs

end RegexRel.MatchRelG3Concrete
