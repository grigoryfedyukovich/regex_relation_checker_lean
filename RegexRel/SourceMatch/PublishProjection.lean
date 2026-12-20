module
public import RegexRel.SourceMatch.PublishTimes

/-! Link each branch of the pinned analyzer to the typed process oracle.
The argument to the emitter is obtained from the unrendered wire. -/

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

open MatchRelG3Integrated (analyze)
open MatchRelA4Unsupported (ofIssue ofSyntax)

theorem projected (pin : BuiltinPin.load files = some p)
    {c : Checked} (args : request j c = cfg.request j.pattern j.subject)
    (domain : Domain j.rs t cfg j.pattern j.subject)
    (completed : Builtin.Result files ext j t cfg sel
      (Builtin.analyze files j.rs t cfg sel j.pattern j.subject)) (ns : Nat) :
    attach ns (Builtin.analyze files j.rs t cfg sel j.pattern j.subject) =
      analyze Builtin.hashes j c sel (session t sel ns) t.worker := by
  cases k : ParserSites.parse cfg.policy j.pattern with
  | error f =>
    have bad := (Parse.run_error cfg j.pattern _).mpr ⟨f,k,rfl⟩
    have fault : ParserSites.parse (request j c).policy j.pattern = .error f := by rw [args]; exact k
    rw [Builtin.program pin]
    cases code : f.report with
    | invalid issue =>
      rw [code] at bad
      rw [Builtin.invalid domain.parser bad,MatchRelG3Integrated.syntax_path _ _ _ _ fault code]
      rfl
    | declined issue =>
      rw [code] at bad
      have upper : (session t sel ns).t.parsingMs < 2^128 :=
        (Public.Time.width domain.time).1.trans (by decide : 2^64 * 1000 < 2^128)
      rw [Builtin.unsupported domain.parser bad domain.time,
        MatchRelG3Integrated.unsupported_path _ _ _ _ fault code,ite_eq_left upper,args]
      rfl
  | ok tree =>
    have good : ParserSites.parse (request j c).policy j.pattern = .ok tree := by rw [args]; exact k
    rw [completed.reference_eq, Builtin.reference, ← args]
    refine (congrArg (attach ns) (Builtin.project j c (Builtin.session t sel) sel t.worker good)).trans ?_
    rw [MatchRelG3Integrated.regular _ _ _ _ _ _ good]
    have unobserved :
        MatchRelG3Reply.projected Builtin.hashes j c sel (session t sel ns) t.worker =
        MatchRelG3Reply.projected Builtin.hashes j c sel (Builtin.session t sel) t.worker := by rfl
    rw [unobserved]
    cases MatchRelG3Reply.projected _ _ _ _ _ _ with
    | none => rfl
    | some pair =>
      rcases pair with ⟨out, drops⟩
      cases out <;> rfl

def analysis (files : BuiltinPin.Files) (input : Input) (fs : Services I S)
    (states edges : Nat) (t : Time) (ns : Nat) (cfg : NativeConfig) :=
  attach ns (Builtin.analyze files (input.job fs states edges).rs t cfg input.options.selection
    input.pattern input.subject)

theorem analysis_exact (pin : BuiltinPin.load files = some p)
    (ready : Builtin.Ready states edges t input fs fmt) (ns : Nat) (cfg : NativeConfig)
    (c : Checked) (header : ByteArray)
    (start : Config.startup input fs fmt = .ok (cfg,header))
    (start' : input.startup fs fmt states edges = .ok (c,header)) :
    analysis files input fs states edges t ns cfg =
      analyze Builtin.hashes (input.job fs states edges) c input.options.selection
        (session t input.options.selection ns) t.worker := by
  obtain ⟨_,_,_,_,_,ok,_,args⟩ := effective_request_refines input fs fmt states edges start
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Except.ok.inj (start'.symm.trans ok))
  exact projected pin args (ready _ _ start) (Builtin.selected_result pin start (ready _ _ start)) ns

end Publish
end RegexRel.SourceMatch
