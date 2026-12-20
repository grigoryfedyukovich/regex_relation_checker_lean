module

public import RegexRel.SourceMatch.PublishProjection
public import RegexRel.SourceMatch.Public
public import RegexRel.SourceMatch.ProcessPin
public import RegexRel.SourceMatch.Argv

/-! The default branch shares the entire M8 return, not just a verdict.
This includes the drop list and early parser exits. -/

@[expose] public section
namespace RegexRel.SourceMatch
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Lift (Wire)
open MatchRelG3Domain (Receipt Certified)
open MatchRelG3CliControl (AnalysisError RunError)
open MatchCLI (Reply)
open MatchConfig (Job Checked request)
open RegexConfig (Selection)
open Public (Time Domain Member Answer)

variable {files : BuiltinPin.Files} {p : MatchRelA1MirDecode.Lookup}
  {cfg : NativeConfig} {header : ByteArray} {t : Time} {states edges ns : Nat}
  {input : Input} {fs : Services I S} {fmt : Format I S}
  {j : Job} {r : Receipt} {sel : Selection} {ext : RegexConfig.Error → String}

namespace Publish

open MatchRelG3CliEndpoint (defaultSelection)

theorem direct (w : MatchRelG3Dispatch.WorkerCalls MatchCLI.Request)
    (tree : RustParserRecursive.Parsed) (g : RustNfaArena.Nfa) (s : String) (q : MatchCLI.Request) :
    Orient.dispatch w defaultSelection tree g s q = w.nfa g s q := by
  change ((w.nfa g s q).bind (fun raw => some (none, raw, [])) :
    Option (Option Unit × MatchReport.RawResult × List MatchRelG3Orientation.Cleanup)).map (·.2.1) = _
  cases w.nfa g s q <;> rfl

theorem first_wire (pin : BuiltinPin.load files = some p) (rs : RustNfaArena.Resources)
    (t : Time) (cfg : NativeConfig) (pattern subject : String) :
    Builtin.analyze files rs t cfg defaultSelection pattern subject =
      Public.analyze files.publicFiles rs t cfg pattern subject := by
  rw [Builtin.program pin,Builtin.run,Public.analyze,Public.program_exact (BuiltinPin.public_bound pin),
    Option.bind_some,MatchRelG3Analyze.captured_analyzer_refines,
    MatchRelG3Analyze.captured_analyzer_refines]
  simp only [MatchRelG3Analyze.contract,Builtin.services,Public.native,direct,
    MatchRelA4BaseReport.captured_report_with_base_refines, Builtin.workers,Public.workers,Builtin.nfa]
  rfl

theorem first_configured (pin : BuiltinPin.load files = some p)
    (start : Config.startup input fs fmt = .ok (cfg,header))
    (first : Public.Canonical input cfg) (states edges : Nat) (t : Time) :
    Public.configured files.publicFiles (input.job fs states edges).rs t input fs fmt =
      (Builtin.configured files states edges t input fs fmt).map (fun pair => (pair.1,some pair.2)) := by
  rw [Public.selected _ _ _ _ _ _ start first,Builtin.selected _ _ _ _ start,first.1,first_wire pin]
  rfl

end Publish
end RegexRel.SourceMatch
