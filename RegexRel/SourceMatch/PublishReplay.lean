module
public import RegexRel.SourceMatch.PublishR01

/-! Differential replay executes the same process body with the
successfully admitted artifact shared across all inputs. -/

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
variable {pinFiles : ProcessPin.Files} {svc : Argv.Services} {args : List String}
  {io : Emit.Service} {ans : Reply}
open MatchRelG3MeterWidths (DurationReading)

def replay (states edges : Nat) (t : Time) (ns : Nat) (input : Input) (fs : Services I S)
    (fmt : Format I S) (args : List String) : Option MatchCLI.Process :=
  Emit.observe (Emit.run Emit.good input fs fmt
    (fun cfg => attach ns (Builtin.run (input.job fs states edges).rs t cfg input.options.selection
      input.pattern input.subject)) (render input) (MatchRelG3Diagnostic.debugArgs args))

theorem replay_exact (pin : ProcessPin.load pinFiles = some p) (ordinary : Argv.Ordinary svc args input)
    (states edges : Nat) (t : Time) (ns : Nat) (fs : Services I S) (fmt : Format I S) :
    process pinFiles states edges t ns svc args fs fmt = replay states edges t ns input fs fmt args := by
  rw [returned pin ordinary,execute]
  have call : analysis pinFiles.builtin input fs states edges t ns = fun cfg =>
      attach ns (Builtin.run (input.job fs states edges).rs t cfg input.options.selection
        input.pattern input.subject) := by
    funext cfg
    rw [analysis,Builtin.program (ProcessPin.builtin_bound pin)]
  rw [call]
  rfl

theorem reference (pin : ProcessPin.load pinFiles = some p) (ordinary : Argv.Ordinary svc args input)
    (ready : Builtin.Ready states edges t input fs fmt) (ns old : Nat) :
    process pinFiles states edges t ns svc args fs fmt =
      input.process fs fmt states edges Builtin.hashes (session t input.options.selection ns)
        t.worker old args := by
  rw [returned pin ordinary,execute,input.process_exact]
  rw [Emit.run_executable _ _ _ _ _ _ states edges _ old
    (analysis_exact (ProcessPin.builtin_bound pin) ready ns) (render_reference input old)]
  unfold MatchRelG3Integrated.process MatchRelG3CliControl.executableMatchReply
  rw [MatchRelG3CliControl.executable_match_process, MatchRelG3CliControl.executable_match_process]
  simp only [MatchRelG3CliControl.json_output_exact,MatchRelG3Process.json_printed]

end Publish
end RegexRel.SourceMatch
