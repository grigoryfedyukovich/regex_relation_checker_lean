module

public import RegexRel.SourceMatch.BuiltinDetail
public import RegexRel.SourceMatch.OrientBuiltin

/-! # All configured Match analysis calls, after typed option decoding

The configuration file operations and error messages are inputs. The
effective request, worker, graph, terminal index, verdict, validation and
cleanup are computed. The result ends before rendering and publication. -/

@[expose] public section
namespace RegexRel.SourceMatch

open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Lift (Wire)
open RegexConfig (Selection)
open Public (Time Domain)

variable {files : BuiltinPin.Files} {p : MatchRelA1MirDecode.Lookup}
  {cfg : NativeConfig} {header : ByteArray} {t : Time} {states edges : Nat}
  {input : Input} {fs : Services I S} {fmt : Format I S}

namespace Builtin

abbrev Selected := Except MatchCLI.Process (ByteArray × Wire)

def configured (files : BuiltinPin.Files) (states edges : Nat) (t : Time)
    (input : Input) (fs : Services I S) (fmt : Format I S) : Selected := do
  let (c,bytes) ← Config.startup input fs fmt
  return (bytes, analyze files (input.job fs states edges).rs t c input.options.selection
    input.pattern input.subject)

def Ready (states edges : Nat) (t : Time) (input : Input) (fs : Services I S)
    (fmt : Format I S) : Prop :=
  ∀ c bytes, Config.startup input fs fmt = .ok (c,bytes) →
    Domain (input.job fs states edges).rs t c input.pattern input.subject

theorem selected (files : BuiltinPin.Files) (states edges : Nat) (t : Time)
    (start : Config.startup input fs fmt = .ok (cfg,header)) :
    configured files states edges t input fs fmt =
      .ok (header, analyze files (input.job fs states edges).rs t cfg input.options.selection
        input.pattern input.subject) := by
  rw [configured,start]
  rfl

theorem failure (files : BuiltinPin.Files) (states edges : Nat) (t : Time)
    (input : Input) (fs : Services I S) (fmt : Format I S) (err : MatchCLI.Process) :
    configured files states edges t input fs fmt = .error err ↔
      Config.startup input fs fmt = .error err := by
  rw [configured]
  cases Config.startup input fs fmt <;> simp

theorem selected_result (pin : BuiltinPin.load files = some p)
    (start : Config.startup input fs fmt = .ok (cfg,header))
    (h : Domain (input.job fs states edges).rs t cfg input.pattern input.subject) :
    Result files (input.errorText fs fmt) (input.job fs states edges) t cfg input.options.selection
      (analyze files (input.job fs states edges).rs t cfg input.options.selection
        input.pattern input.subject) := by
  obtain ⟨_,c,_,_,_,ok,_,args⟩ := effective_request_refines input fs fmt states edges start
  rw [input.startup_exact] at ok
  exact complete pin (MatchRelG3CliEndpoint.platform states edges)
    (input.job_typed fs states edges) ok args h

inductive Outcome (files : BuiltinPin.Files) (states edges : Nat) (t : Time)
    (input : Input) (fs : Services I S) (fmt : Format I S) : Selected → Prop
  | failure (err) (why : Config.startup input fs fmt = .error err) :
      Outcome files states edges t input fs fmt (.error err)
  | analysis (cfg : NativeConfig) (header : ByteArray) (started : Config.startup input fs fmt = .ok (cfg,header))
      (limits : 1 ≤ cfg.ciExit.toInt ∧ cfg.ciExit.toInt ≤ 255 ∧
        0 < cfg.cap.toNat ∧ 0 < cfg.repeatLimit.toNat ∧ 0 < cfg.deadline.toNat)
      (origin : ∃ raw checked, MatchRelG3ConfigFile.loadConfig fs MatchRelG3CliEndpoint.wordMax
          input.options.explicit = .ok raw ∧
        cfg.values = RegexConfig.applyOverrides raw input.options.flags.overrides ∧
        MatchConfig.Sized MatchRelG3CliEndpoint.wordMax cfg.values ∧
        input.startup fs fmt states edges = .ok (checked,header) ∧
        checked.val = cfg.values ∧
        MatchConfig.request (input.job fs states edges) checked = cfg.request input.pattern input.subject)
      (analysis : Result files (input.errorText fs fmt) (input.job fs states edges) t cfg
        input.options.selection (analyze files (input.job fs states edges).rs t cfg
          input.options.selection input.pattern input.subject)) :
      Outcome files states edges t input fs fmt
        (.ok (header,analyze files (input.job fs states edges).rs t cfg
          input.options.selection input.pattern input.subject))

end Builtin

theorem builtin_analysis_source_complete (pin : BuiltinPin.load files = some p)
    (input : Input) (fs : Services I S) (fmt : Format I S)
    (ready : Builtin.Ready states edges t input fs fmt) :
    Builtin.Outcome files states edges t input fs fmt (Builtin.configured files states edges t input fs fmt) := by
  cases start : Config.startup input fs fmt with
  | error err =>
    rw [(Builtin.failure ..).mpr start]
    exact .failure _ start
  | ok pair =>
    obtain ⟨c,bytes⟩ := pair
    rw [Builtin.selected files states edges t start]
    exact .analysis _ _ start (Config.successful_limits _ _ _ start)
      (effective_request_refines _ _ _ _ _ start) (Builtin.selected_result pin start (ready _ _ start))

theorem builtin_analysis_source_iff (pin : BuiltinPin.load files = some p)
    (start : Config.startup input fs fmt = .ok (cfg,header))
    (domain : Domain (input.job fs states edges).rs t cfg input.pattern input.subject)
    (admitted : RegexSourceLanguage.TextAdmission cfg.policy input.pattern.toList) :
    let fit := Builtin.Fit (input.job fs states edges).rs t cfg input.options.selection
      input.pattern input.subject
    let member := Public.Member cfg input.pattern input.subject
    ∃ y : MatchReport.Record, Builtin.configured files states edges t input fs fmt =
      .ok (header,some (.ok (.inl y), [.graph,.expression])) ∧
      ((y.verdict = .yes ∨ y.verdict = .no) ↔ fit) ∧
      (y.verdict = .yes ↔ fit ∧ member) ∧
      (y.verdict = .no ↔ fit ∧ ¬member) ∧
      (y.verdict = .unknown ↔ ¬fit) := by
  obtain ⟨y,got,v⟩ := (Builtin.selected_result pin start domain).verdict admitted
  exact ⟨y,by rw [Builtin.selected files states edges t start,got],
    v.definite,v.yes,v.no,v.unknown⟩

end RegexRel.SourceMatch
