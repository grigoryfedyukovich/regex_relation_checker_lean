module
public import RegexRel.SourceMatch.PublishRun
public import RegexRel.SourceMatch.EmitProcess

/-! Publication of the M8 configured answer on the forward ASCII route.
The two theorems specialize to the actual framed bytes of each format. -/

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

namespace Public

open MatchRelG3Analyze (contract)
open MatchRelG3ApiEntry (defaultBackend)

/-- The M8 comparison uses the earlier built-in image. Keep its pin
separate from the guarded public entry and share the execution model. -/
private theorem reference_eq {files : PublicPin.Files} {p} (pin : PublicPin.load files = some p)
    (rs : RustNfaArena.Resources) (t : Time) (cfg : NativeConfig) (pattern subject : String)
    (ready : Parse.Ready pattern) :
    analyze files rs t cfg pattern subject = run rs t.worker t.measured cfg pattern subject := by
  rw [analyze, program_exact pin, Option.bind_some, Config.direct_metadata,
    MatchRelG3Analyze.captured_analyzer_refines, run, MatchRelG3ApiEntry.default_api_contract]
  simp only [contract, native, calls, Parse.entry_exact _ _ _ ready, defaultBackend, ite_true,
    workers, Option.bind_eq_bind, Option.bind_some, Option.bind_map, Function.comp_def]
  rfl

end Public

namespace Publish
variable {pinFiles : ProcessPin.Files} {svc : Argv.Services} {args : List String}
  {io : Emit.Service} {ans : Reply}
open MatchRelG3MeterWidths (DurationReading)

theorem publish (pin : ProcessPin.load pinFiles = some p) (ordinary : Argv.Ordinary svc args input)
    (start : Config.startup input fs fmt = .ok (cfg,header))
    (ha : analysis pinFiles.builtin input fs states edges t ns cfg = some (.ok ans))
    (width : MatchCLI.FitsTime (.result ans)) :
    process pinFiles states edges t ns svc args fs fmt = some (output input cfg header ans) := by
  rw [returned pin ordinary]
  exact Emit.run_ok _ _ _ _ _ _ start ha (render_ok _ width)

def First (f : ProcessPin.Files) (rs : RustNfaArena.Resources) (t : Time) (input : Input)
    (fs : Services I S) (fmt : Format I S) (cfg : NativeConfig) (header : ByteArray) (ans : Reply) :=
  ∃ y, Public.configured f.builtin.publicFiles rs t input fs fmt =
    .ok (header,some (some (.ok (.inl y), [.graph,.expression]))) ∧
    Answer (Public.ConfigFit rs t cfg input.pattern input.subject)
      (Public.Member cfg input.pattern input.subject) y ∧ MatchCLI.status ans = y.verdict

theorem first (pin : ProcessPin.load pinFiles = some p) (ordinary : Argv.Ordinary svc args input)
    (start : Config.startup input fs fmt = .ok (cfg,header)) (route : Public.Canonical input cfg)
    (domain : Domain (input.job fs states edges).rs t cfg input.pattern input.subject)
    (admitted : RegexSourceLanguage.TextAdmission cfg.policy input.pattern.toList)
    (rendered : DurationReading ns) :
    ∃ ans, First pinFiles (input.job fs states edges).rs t input fs fmt cfg header ans ∧
      process pinFiles states edges t ns svc args fs fmt = some (output input cfg header ans) := by
  have b := ProcessPin.builtin_bound pin
  have platform := MatchRelG3CliEndpoint.platform states edges
  have typed := input.job_typed fs states edges
  have pub := BuiltinPin.public_bound b
  obtain ⟨y,run,answer⟩ := (Public.classify (PublicPin.nfa_bound pub) domain).verdict admitted
  have got : Public.configured pinFiles.builtin.publicFiles (input.job fs states edges).rs t input fs fmt =
      .ok (header,some (some (.ok (.inl y), [.graph,.expression]))) := by
    rw [Public.selected _ _ _ _ _ _ start route, Public.reference_eq pub _ _ _ _ _ domain.parser, run]
  rw [Public.positive_fit (Config.successful_limits _ _ _ start).2.2.1] at answer
  obtain ⟨r,d,w⟩ := (Builtin.selected_result b start domain).accepted.mp admitted
  have same := got
  rw [first_configured b start route states edges t,Builtin.selected _ _ _ _ start,w] at same
  have eq : r.analysis.observation.data = y := by
    unfold Builtin.result at same
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq,
      Sum.inl.injEq, and_true, true_and] at same
    exact same
  refine ⟨_,⟨y,got,answer,(status platform typed d.model ns).trans (congrArg MatchReport.Record.verdict eq)⟩,
    publish pin ordinary start ?_ (width d.model domain.time rendered)⟩
  rw [analysis,w]
  exact document platform typed d.model ns

theorem r01_text (pin : ProcessPin.load pinFiles = some p) (ordinary : Argv.Ordinary svc args input)
    (start : Config.startup input fs fmt = .ok (cfg,header)) (route : Public.Canonical input cfg)
    (domain : Domain (input.job fs states edges).rs t cfg input.pattern input.subject)
    (admitted : RegexSourceLanguage.TextAdmission cfg.policy input.pattern.toList)
    (rendered : DurationReading ns) (format : input.options.json = false) :
    ∃ ans, First pinFiles (input.job fs states edges).rs t input fs fmt cfg header ans ∧
      process pinFiles states edges t ns svc args fs fmt =
        some ⟨Emit.status cfg input.options.rule (MatchCLI.status ans),
          header ++ MatchText.bytes input.options.stats ans, ByteArray.empty⟩ := by
  obtain ⟨a,h,done⟩ := first pin ordinary start route domain admitted rendered
  refine ⟨a,h,?_⟩
  rw [done,output,bytes,format]
  rfl

theorem r01_pretty_json (pin : ProcessPin.load pinFiles = some p) (ordinary : Argv.Ordinary svc args input)
    (start : Config.startup input fs fmt = .ok (cfg,header)) (route : Public.Canonical input cfg)
    (domain : Domain (input.job fs states edges).rs t cfg input.pattern input.subject)
    (admitted : RegexSourceLanguage.TextAdmission cfg.policy input.pattern.toList)
    (rendered : DurationReading ns) (format : input.options.json = true) :
    ∃ ans, First pinFiles (input.job fs states edges).rs t input fs fmt cfg header ans ∧
      process pinFiles states edges t ns svc args fs fmt =
        some ⟨Emit.status cfg input.options.rule (MatchCLI.status ans),
          header ++ MatchRelF3.jsonBytes .automata .forward ans, ByteArray.empty⟩ := by
  obtain ⟨a,h,done⟩ := first pin ordinary start route domain admitted rendered
  refine ⟨a,h,?_⟩
  rw [done,output,bytes,format,route.1]
  rfl

end Publish
end RegexRel.SourceMatch
