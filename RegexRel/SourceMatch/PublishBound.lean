module
public import RegexRel.SourceMatch.PublishSmall
public import RegexRel.SourceMatch.NfaReserve

/-! The charged cache history belongs to the very report whose process
is printed. It includes the seed, unsuccessful final step and validator. -/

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

namespace SmallNfa
variable {pinFiles : ProcessPin.Files} {svc : Argv.Services} {args : List String}
  {io : Emit.Service} {ans : Reply}
open MatchRelG3MeterWidths (DurationReading)

open MatchRelG3CliEndpoint (defaultSelection)
open MatchRelG3RawNfa.Controls (formatter)

theorem process_bound (pin : ProcessPin.load pinFiles = some p)
    (ordinary : Argv.Ordinary svc args input)
    (start : Config.startup input fs fmt = .ok (cfg,header))
    (selection : input.options.selection = defaultSelection)
    (frag : Fragment cfg input.pattern) (small : input.subject.utf8ByteSize ≤ 2^20)
    (valid : t.Valid input.subject.length)
    (admitted : RegexSourceLanguage.TextAdmission cfg.policy input.pattern.toList)
    (rendered : DurationReading ns) :
    ∃ r report out,
      Publish.Published pinFiles 102 204 t ns svc args input fs fmt cfg header r ∧
      Covered (input.job fs 102 204).rs input.pattern r ∧
      NfaReserve.Bound (worker input fs t cfg r) Public.collisions report out ∧
      out.live.report.raw = r.analysis.raw ∧
      Build.inputBytes cfg input.pattern + NfaReserve.peak (worker input fs t cfg r) ≤ 6 * 2^30 := by
  have gate := BuiltinPin.nfa_bound (ProcessPin.builtin_bound pin)
  obtain ⟨r,pub,cert,fired,env,_,peak⟩ :=
    qualified pin ordinary start selection frag small valid admitted rendered
  obtain ⟨report,out,_,e,bound,_⟩ := NfaReserve.source gate env Public.collisions false
  have executed := e.executed
  rw [NfaPin.sourceWorker,(NfaPin.methods_linked gate binary_valid
    (Edges.packed_valid env.wf false) (input.job fs 102 204).rs.stateSlots).1,Option.map_some] at executed
  change (Timed.run (Seen.calls Public.collisions) (Edges.methods binary (Edges.packed false))
    (worker input fs t cfg r)).toOption.map (·.live.report.raw) = some r.analysis.raw at fired
  rw [Option.some.inj executed] at fired
  exact ⟨_,_,_,pub,cert,bound,Option.some.inj fired,peak⟩

def literal : NativeConfig := {cap := 2,deadline := 1,repeatLimit := 1}

theorem example_fragment :
    Fragment literal "a" ∧ RegexSourceLanguage.TextAdmission literal.policy "a".toList ∧
    Config.startup (MatchRelG3RawNfa.Controls.input literal)
      MatchRelG3RawNfa.Controls.files formatter = .ok (literal,ByteArray.empty) := by
  have valid : RegexConfig.ValidConfig ⟨.ascii,2,1,1,false,10⟩ := by simp [RegexConfig.ValidConfig]
  have parsed : ParserSites.parse literal.policy "a" = .ok (MatchRelB4TypedLiteral.tree .ascii) :=
    MatchRelB4TypedLiteral.parse_exact .ascii 2 1 1 false 10 .never true valid
  exact ⟨⟨by decide,le_rfl⟩,(Parse.admitted ..).mpr ⟨_,(Parse.run_ok ..).mpr parsed⟩,rfl⟩

end SmallNfa
end RegexRel.SourceMatch
