module
public import RegexRel.MatchRelG3Admitted
public import RegexRel.MatchRelG3LookupArrays
public import RegexRel.MatchRelG3ParserSpanContract
public import RegexRel.MatchRelC2InputPatternSlots

@[expose] public section
namespace RegexRel.MatchRelG3Endpoint

open MatchRelG3CliEndpoint (Input Format platform target)
open MatchRelG3ConfigFile (Services)
open MatchRelG3LiveMaps (bucketSeed)
open MatchRelG3Concrete (Layout)
open MatchRelG3CliControl (captured textOutput jsonOutput executableMatchReply)
open MatchRelG3Diagnostic (debugArgs)
open MatchRelA4Numeric (capturedNumericPretty)
open MatchRelC3Seen (bucketCalls bucketLaws)
open MatchRelG3PublicationWidths (outcome_report_widths reportOf)
open MatchRelG3Total (Outcome Explains emit)
open MatchConfig (Job Checked)
open MatchOrient (Run mode)
open MatchSource (Samples)
open RegexConfig (Selection)
open MatchRelA4NumericWidths (Fits treeScalars typedLeaf forgetWidth)
open MatchRelA4PrettyJson (report)
open MatchRelA4CliJson (capturedSerde)

def analyze (l : Layout) (j : Job) (c : Checked) (sel : Selection) (u : Run) (samples : Samples) :=
  MatchRelG3LookupArrays.analyze (bucketSeed l.residual) (bucketSeed l.frontier)
    (bucketSeed l.transition) (bucketCalls l.subset) l.address l.privateHashes j c sel u samples

theorem analyze_exact (l : Layout) (j : Job) (c : Checked) (sel : Selection) (u : Run)
    (samples : Samples) :
    analyze l j c sel u samples = MatchRelG3Concrete.analyze l j c sel u samples := by
  rw [MatchRelG3Concrete.analyze_exact,MatchRelG3Executable.analyze_exact]
  exact MatchRelG3LookupArrays.analyze_eq _ _ _ _ (bucketLaws l.subset) _ _ _ _ _ _ _

/-- Resolved file inputs. Both timed and validation paths run bisection
on label intervals and on acceptance keys. -/
def resolved (l : Layout) (ext : RegexConfig.Error → String) (j : Job) (sel : Selection)
    (u : Run) (samples : Samples) (json : Bool) (old : Nat) (argv : List String) :=
  executableMatchReply ext j json sel old capturedNumericPretty
    (fun c => analyze l j c sel u samples) (debugArgs argv)

/-- Start before file selection, with fully decoded options. -/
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

theorem process_eq (input : Input) (services : Services I S) (format : Format I S)
    (states edges : Nat) (u : Run) (samples : Samples) (l : Layout) (old : Nat) (argv : List String) :
    process input services format states edges u samples l old argv =
      MatchRelG3Concrete.process input services format states edges u samples l old argv ∧
    process input services format states edges u samples l old argv =
      resolved l (input.errorText services format) (input.job services states edges)
        input.options.selection u samples input.options.json old argv := by
  constructor
  · simp only [process, MatchRelG3Concrete.process, analyze_exact]
  · unfold process resolved executableMatchReply MatchRelG3CliControl.executableMatch
    dsimp only
    rw [input.startup_exact,MatchRelG3Config.executable_startup_eq]

/-- The actual draft starts at zero. Test drivers may exercise arbitrary
retained rendering values separately for observational independence. -/
def Lossless (j : Job) (sel : Selection) (u : Run) (x : Outcome) : Prop :=
  ∀ reply, reportOf j u x = some reply → MatchCLI.FitsTime (.result reply) →
    let call := capturedSerde sel.backend (mode sel.orientation) reply 0
      (MatchJSON.sum (MatchText.metrics reply).2.1 0)
    let scalars := treeScalars 8 false (report call)
    (∀ leaf ∈ scalars, Fits leaf) ∧ (scalars.map typedLeaf).map forgetWidth = scalars

theorem match_release_all (input : Input) (services : Services I S) (format : Format I S)
    (states edges : Nat) (u : Run) (samples : Samples) :
    let j := input.job services states edges
    let sel := input.options.selection
    ∃! x, Explains (input.errorText services format) j sel u samples x ∧ Lossless j sel u x ∧
      ∀ layout old argv, process input services format states edges u samples layout old argv =
        emit j sel u input.options.json x := by
  obtain ⟨x,⟨ok,same⟩,one⟩ :=
    MatchRelG3Concrete.typed_release input services format states edges u samples
  refine ⟨x,⟨ok,?_,fun l old argv => (process_eq ..).1.trans (same l old argv)⟩,fun y hy => ?_⟩
  · intro reply reached final
    have typed := outcome_report_widths
      (platform states edges) (input.job_typed services states edges) (target states edges)
      input.subjectFits ok (MatchRelG3ParserSpanContract.addressable_pattern (input.job services states edges) input.patternFits)
      reached
    have bounded := MatchRelA4NumericWidths.captured_draft_fits input.options.selection.backend
      (mode input.options.selection.orientation) reply typed 0 (Nat.zero_le _) final
    refine ⟨bounded,?_⟩
    rw [List.map_map]
    exact (List.map_congr_left (g := id) (fun leaf member =>
      (MatchRelA4NumericWidths.fits_iff_lossless leaf).mp (bounded leaf member))).trans (List.map_id _)
  · exact one y ⟨hy.1,fun l old argv => (process_eq ..).1.symm.trans (hy.2.2 l old argv)⟩

end RegexRel.MatchRelG3Endpoint
