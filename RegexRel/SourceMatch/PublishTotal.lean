module

public import RegexRel.SourceMatch.PublishQualified

/-! Exhaustive process outcomes. The ordinary command assumption stops at
the external argument decoder. The domain is conditional only on the
effective configuration and successful parsing for graph space. -/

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

open MatchRelA4Unsupported (ofSyntax ofIssue)

theorem startup_error (pin : ProcessPin.load pinFiles = some p) (ordinary : Argv.Ordinary svc args input)
    {err : MatchCLI.Process} (bad : Config.startup input fs fmt = .error err)
    (states edges : Nat) (t : Time) (ns : Nat) :
    process pinFiles states edges t ns svc args fs fmt = some err ∧
      err.out = ByteArray.empty ∧ (err.code = 2 ∨ err.code = 3) := by
  rw [returned pin ordinary]
  exact ⟨Emit.run_startup_error _ _ _ _ _ _ bad, Emit.error_empty bad⟩

theorem malformed (pin : ProcessPin.load pinFiles = some p) (ordinary : Argv.Ordinary svc args input)
    (start : Config.startup input fs fmt = .ok (cfg,header))
    (parser : Parse.Ready input.pattern) {e : MatchCLI.SyntaxError}
    (bad : Parse.run cfg input.pattern = .error (ofSyntax e)) (states edges : Nat) (t : Time) (ns : Nat) :
    process pinFiles states edges t ns svc args fs fmt = some ⟨2,header,MatchCLI.syntaxBytes e⟩ := by
  have ha : analysis pinFiles.builtin input fs states edges t ns cfg =
      some (.error (MatchRelG3CliControl.syntaxInput e)) := by
    rw [analysis,Builtin.program (ProcessPin.builtin_bound pin),Builtin.invalid parser bad]
    rfl
  rw [returned pin ordinary,execute,Emit.run_analysis_error _ _ _ _ _ _ start ha,
    MatchRelG3CliControl.captured_syntax_stderr]

theorem unsupported (pin : ProcessPin.load pinFiles = some p) (ordinary : Argv.Ordinary svc args input)
    (start : Config.startup input fs fmt = .ok (cfg,header))
    (parser : Parse.Ready input.pattern) {e : MatchCLI.Issue}
    (bad : Parse.run cfg input.pattern = .error (ofIssue e)) (states edges : Nat)
    (valid : t.Valid input.subject.length) (rendered : DurationReading ns) :
    process pinFiles states edges t ns svc args fs fmt =
      some (output input cfg header (declined cfg t ns input.pattern input.subject e)) := by
  refine publish pin ordinary start ?_ (declined_width valid rendered e)
  rw [analysis,Builtin.program (ProcessPin.builtin_bound pin),Builtin.unsupported parser bad valid]
  rfl

inductive Outcome (f : ProcessPin.Files) (states edges : Nat) (t : Time) (ns : Nat)
    (svc : Argv.Services) (args : List String) (input : Input) (fs : Services I S) (fmt : Format I S) :
    MatchCLI.Process → Prop
  | startup (err : MatchCLI.Process) (bad : Config.startup input fs fmt = .error err)
      (fields : err.out = ByteArray.empty ∧ (err.code = 2 ∨ err.code = 3)) :
      Outcome f states edges t ns svc args input fs fmt err
  | malformed (cfg : NativeConfig) (header : ByteArray) (start : Config.startup input fs fmt = .ok (cfg,header))
      (e : MatchCLI.SyntaxError) (bad : Parse.run cfg input.pattern = .error (ofSyntax e))
      (fields : Parse.Rejected cfg input.pattern (ofSyntax e)) :
      Outcome f states edges t ns svc args input fs fmt ⟨2,header,MatchCLI.syntaxBytes e⟩
  | unsupported (cfg : NativeConfig) (header : ByteArray) (start : Config.startup input fs fmt = .ok (cfg,header))
      (e : MatchCLI.Issue) (bad : Parse.run cfg input.pattern = .error (ofIssue e))
      (fields : Parse.Rejected cfg input.pattern (ofIssue e)) :
      Outcome f states edges t ns svc args input fs fmt
        (output input cfg header (declined cfg t ns input.pattern input.subject e))
  | analyzed (cfg : NativeConfig) (header : ByteArray) (start : Config.startup input fs fmt = .ok (cfg,header)) (r : Receipt)
      (verified : Published f states edges t ns svc args input fs fmt cfg header r) :
      Outcome f states edges t ns svc args input fs fmt
        (output input cfg header (answer input fs states edges t ns r))

end Publish
variable {pinFiles : ProcessPin.Files} {svc : Argv.Services} {args : List String}
  {io : Emit.Service} {ans : Reply}
open MatchRelG3MeterWidths (DurationReading)

open Publish (process Outcome)

theorem match_process_source_complete (pin : ProcessPin.load pinFiles = some p)
    (ordinary : Argv.Ordinary svc args input)
    (ready : Builtin.Ready states edges t input fs fmt) (rendered : DurationReading ns) :
    ∃! out, process pinFiles states edges t ns svc args fs fmt = some out ∧
      Outcome pinFiles states edges t ns svc args input fs fmt out ∧
      ∀ old, input.process fs fmt states edges Builtin.hashes
        (Publish.session t input.options.selection ns) t.worker old args = some out := by
  suffices h : ∃ out, process pinFiles states edges t ns svc args fs fmt = some out ∧
      Outcome pinFiles states edges t ns svc args input fs fmt out by
    obtain ⟨out,eq,done⟩ := h
    exact ⟨out,⟨eq,done,fun old => (Publish.reference pin ordinary ready ns old).symm.trans eq⟩,
      fun _ other => Option.some.inj (other.1.symm.trans eq)⟩
  cases start : Config.startup input fs fmt with
  | error err =>
    obtain ⟨got,props⟩ := Publish.startup_error pin ordinary start states edges t ns
    exact ⟨_,got,.startup _ start props⟩
  | ok pair =>
    obtain ⟨c,header⟩ := pair
    have h := ready c header start
    cases parsed : Parse.run c input.pattern with
    | error e =>
      obtain ⟨f,_,rfl⟩ := (Parse.run_error ..).mp parsed
      cases k : f.report with
      | invalid issue =>
        rw [k] at parsed
        exact ⟨_,Publish.malformed pin ordinary start h.parser parsed states edges t ns,
          .malformed _ _ start issue parsed (Parse.on_failure _ _ _ parsed)⟩
      | declined issue =>
        rw [k] at parsed
        exact ⟨_,Publish.unsupported pin ordinary start h.parser parsed states edges h.time rendered,
          .unsupported _ _ start issue parsed (Parse.on_failure _ _ _ parsed)⟩
    | ok x =>
      obtain ⟨_,d,_⟩ := match_process_source_qualified pin ordinary start h
        ((Parse.admitted ..).mpr ⟨x,parsed⟩) rendered
      exact ⟨_,d.delivered,.analyzed _ _ start _ d⟩

end RegexRel.SourceMatch
