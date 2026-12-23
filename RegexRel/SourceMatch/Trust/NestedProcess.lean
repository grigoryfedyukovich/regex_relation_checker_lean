module

public import RegexRel.SourceMatch.Trust.NestedBuiltin
public import RegexRel.SourceMatch.EmitProcess

/-! Supply the nested analysis result to the checked process emitter. The
emitter retains startup and output ordering and invokes analysis once. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestedProcess

open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open MatchRelG3RawNfa (NativeConfig)

def analyze (files : BuiltinPin.Files) (states edges : Nat) (time : Public.Time)
    (input : Input) (fs : Services I S) : Emit.Analyze :=
  fun cfg => MatchRelG3Lift.observe time.measured.renderingMs
    (NestedBuiltin.execute files (input.job fs states edges).rs time cfg input.options.selection
      input.pattern input.subject)

def run (files : BuiltinPin.Files) (states edges : Nat) (time : Public.Time)
    (input : Input) (fs : Services I S) (fmt : Format I S)
    (render : Emit.Render) (args : List String) :=
  Emit.run Emit.good input fs fmt (analyze files states edges time input fs) render args

theorem startup_failure (files : BuiltinPin.Files) (states edges : Nat) (time : Public.Time)
    (input : Input) (fs : Services I S) (fmt : Format I S) (render : Emit.Render) (args : List String)
    {err : MatchCLI.Process} (failed : Config.startup input fs fmt = .error err) :
    Emit.observe (run files states edges time input fs fmt render args) = some err :=
  Emit.run_startup_error input fs fmt _ render args failed

theorem forward_analysis (files : BuiltinPin.Files) (states edges : Nat) (time : Public.Time)
    (input : Input) (fs : Services I S) (cfg : NativeConfig)
    {p : MatchRelA1MirDecode.Lookup} {c : FrameMatch.Certificate files.publicFiles}
    (forward : NestedBuiltin.selected input.options.selection)
    (pin : Fix04.BuiltinPin.load files = some p)
    (certified : FrameMatch.certify files.publicFiles = some c)
    (domain : Public.Domain (input.job fs states edges).rs time cfg input.pattern input.subject) :
    analyze files states edges time input fs cfg =
      MatchRelG3Lift.observe time.measured.renderingMs
        (Public.analyze files.publicFiles (input.job fs states edges).rs time cfg input.pattern input.subject) := by
  unfold analyze
  rw [(NestedBuiltin.forward_return forward pin certified domain).1]

end RegexRel.SourceMatch.Trust.NestedProcess
