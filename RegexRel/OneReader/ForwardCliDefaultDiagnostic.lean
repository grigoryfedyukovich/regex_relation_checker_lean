import RegexRel.OneReader.ForwardCliDefaultAssembly
import RegexRel.OneReader.RelationCliDiagnosticWorld
import RegexRel.OneReader.MatchRouteCode

/-! The default Forward CLI from its original entry through a checked
input diagnostic and final return. The error rendering body executes on
the analysis result and retains its actual destructor receipts. -/
namespace RegexRel.OneReader.ForwardCli.DefaultStartup.Diagnostic
open ClosedCli
open RelationCli (runnerCode)
open RelationCliDiagnostic (expected expectedLog errorText)
open MatchRelA4Unsupported (FrontendError)
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def diagnosticSlot : Nat := 984
def dropSlot : Nat := 998
def err (v : Val) : Val := .node "Err" [v]
def inputError (e : FrontendError) : Val := err (.node "Input" [FrontendErrors.encoded e])
def childSeed (s : Store) : Store :=
  initial.set RelationCliDiagnostic.journal (s diagnosticSlot)

def suffix (cli : Array String) : World where
  tagNumber := tags
  const n := if n == "render_analysis_error" then some (function n) else none
  call name args s := match name,args with
    | "Result::<regexrel::Report, AnalyzeError>::map_err::<(u8, std::string::String), fn(AnalyzeError) -> (u8, std::string::String) {render_analysis_error}>",
      [.node "Err" [error],.node "Function" [.str "render_analysis_error"]] => do
        let (value,log) ← RelationCliDiagnostic.invoke cli (childSeed s) error
        return (err value,s.set diagnosticSlot log)
    | "<Result<regexrel::Report, (u8, std::string::String)> as Try>::branch",[.node "Err" [v]] =>
      some (.node "Break" [err v],s)
    | "<Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual",
      [.node "Err" [v]] => some (err v,s)
    | "@drop",[.ref k [],value] =>
      some (unit,s.set dropSlot (MatchRoute.record (s dropSlot) k value))
    | _,_ => none

def afterMap (s : Store) (e : FrontendError) : Store :=
  (s.set diagnosticSlot (expectedLog (childSeed s) e)).set 101 (err (expected e))
def retire (s : Store) (k : Nat) : Store :=
  (s.set dropSlot (MatchRoute.record (s dropSlot) k (s k))).set k .released
def finalError (s : Store) (e : FrontendError) : Store :=
  let t := afterMap s e |>.set 100 (.node "Break" [err (expected e)]) |>.set 131 (.nat 1)
    |>.set 132 (err (expected e)) |>.set 0 (err (expected e))
  retire (retire t 94) 1

theorem suffix_exact {cli img : Array String} (analysis : Dispatch.Service)
    (diagnostic : RelationCliDiagnostic.check cli = true) (s : Store) (e : FrontendError)
    (input : s 102 = inputError e) :
    run (combined cli img analysis (suffix cli)) runnerCode 7 83 s = some (finalError s e) := by
  let w := combined cli img analysis (suffix cli)
  have moved : advance w runnerCode[83] s = some (84,afterMap s e) := by
    have assigned : assignAll w s runnerCode[83].body = some s := rfl
    unfold advance
    rw [assigned,Option.bind_some]
    have called : w.call mapReportName [inputError e,function "render_analysis_error"] s =
        some (err (expected e),s.set diagnosticSlot (expectedLog (childSeed s) e)) := by
      change ((RelationCliDiagnostic.invoke cli (childSeed s) (.node "Input" [FrontendErrors.encoded e])).bind
        (fun (value,log) => some (err value,s.set diagnosticSlot log))) = _
      rw [RelationCliDiagnostic.input_exact diagnostic]
      rfl
    have read : [Arg.at ⟨102,[]⟩,Arg.named "render_analysis_error"].mapM (Arg.eval w s) =
        some [inputError e,function "render_analysis_error"] := by
      change ((some (s 102)).bind fun v => some [v,function "render_analysis_error"]) = _
      rw [input]
      rfl
    change (do
      let xs ← [Arg.at ⟨102,[]⟩,Arg.named "render_analysis_error"].mapM (Arg.eval w s)
      let (value,next) ← w.call mapReportName xs s
      let stored ← store next ⟨101,[]⟩ value
      return (84,stored)) = _
    simp only [Bind.bind,read,Option.bind_some,called]
    rfl
  rw [ClosedCli.run_step (code:=runnerCode) (p:=83) (fuel:=6) rfl moved]
  rfl

theorem run_exact {cli img} (g : Gates cli img) (diagnostic : RelationCliDiagnostic.check cli = true)
    (analysis : Dispatch.Service) (seed : Store) (cmd : Dispatch.Command) (json verbose : Bool) (rule : Val)
    (e : FrontendError) {after : Store}
    (reply : analysis (Dispatch.name cmd) (Dispatch.operands cmd)
      (Dispatch.beforeCall (finalStartup seed cmd json verbose rule) cmd) = some (inputError e,after)) :
    runDefault cli img analysis (fun _ => suffix cli) seed cmd json verbose rule =
      some (finalError (after.set 102 (inputError e)) e) := by
  obtain ⟨fuel,bound,joined⟩ := runDefault_suffix g analysis (fun _ => suffix cli) seed cmd json verbose rule reply
  rw [joined,show fuel = 7+(fuel-7) by omega]
  exact run_more (suffix_exact analysis diagnostic (after.set 102 (inputError e)) e rfl) (fuel-7)

theorem outcome (s : Store) (e : FrontendError) :
    let out := finalError s e
    out 0 = .node "Err" [.node "" [.nat 2,.str (String.ofList
      (SourceMatch.TextOut.diagnosticError [] (SourceRelation.Diagnostics.diagnosticError e)).message)]] ∧
    out 94 = .released ∧ out 1 = .released ∧
    out diagnosticSlot = expectedLog (childSeed s) e ∧
    out dropSlot = MatchRoute.record (MatchRoute.record (s dropSlot) 94 (s 94)) 1 (s 1) ∧
    out 990 = s 990 ∧ out 991 = s 991 ∧ out 992 = s 992 ∧ out 993 = s 993 := by
  dsimp only
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  change err (.node "" [.nat 2,.str (errorText e)]) = _
  rw [RelationCliDiagnostic.errorText_model]
  rfl

end RegexRel.OneReader.ForwardCli.DefaultStartup.Diagnostic
