module
public import RegexRel.SourceMatch.PublishRoutes
public import RegexRel.SourceMatch.PublishSinks
public import RegexRel.SourceMatch.ArgvPin
public import RegexRel.SourceMatch.ArgvSelections

/-! Derive a typed execution from a concrete accepted grammar. The external
contract describes the one library decoder call. The bound uses only
strings, effective configuration, time supplies and graph-slot budgets. -/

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

theorem from_tokens (pin : ProcessPin.load pinFiles = some p)
    (native : Argv.Native args) (plain : Argv.Plain args) (keep : Argv.Unexpanded svc args)
    (contract : Argv.Syntax.Clap svc args) {fields : Argv.Syntax.Fields}
    (decoded : Argv.Syntax.recognize args = some fields)
    (fs : Services I S) (fmt : Format I S) (states edges : Nat) (t : Time)
    (rendered : DurationReading ns)
    (resources : ∀ i, Argv.Ordinary svc args i → Builtin.Ready states edges t i fs fmt) :
    ∃ input, input.options = fields.options ∧ input.pattern = fields.pattern ∧
      input.subject = fields.subject ∧ Argv.Projection pinFiles ∧ Argv.SafeCopy args ∧
      Argv.decode svc args = some input ∧
      Argv.trace svc args fs fmt = Argv.entry svc args ++
        (Argv.configEvents input fs fmt ++ Argv.renderEvents input fs) ∧
      ∃ out, process pinFiles states edges t ns svc args fs fmt = some out ∧
        Outcome pinFiles states edges t ns svc args input fs fmt out := by
  obtain ⟨i,ok,o,pat,sub⟩ := Argv.Syntax.ordinary native plain keep contract decoded
  obtain ⟨bound,copied,_,_,got,events,_⟩ := Argv.pinned_entry pin ok fs fmt
  obtain ⟨out,⟨result,why,_⟩,_⟩ :=
    match_process_source_complete pin ok (resources i ok) rendered
  exact ⟨i,o,pat,sub,bound,copied,got,events,out,result,why⟩

theorem input_decides (pin : ProcessPin.load pinFiles = some p)
    (ordinary : Argv.Ordinary svc args input)
    (start : Config.startup input fs fmt = .ok (cfg,header))
    (parser : Parse.Ready input.pattern)
    (short : input.subject.utf8ByteSize + 1 < 2^57)
    (time : t.Valid input.subject.length)
    (bounds : Build.InputSpace (input.job fs states edges).rs cfg input.pattern)
    (admitted : RegexSourceLanguage.TextAdmission cfg.policy input.pattern.toList)
    (rendered : DurationReading ns)
    (room : input.subject.length + 1 ≤ cfg.cap.toNat)
    (early : ∀ i < input.subject.length, MatchSource.clock t.worker i < cfg.deadline.toNat) :
    ∃ a : Reply, process pinFiles states edges t ns svc args fs fmt = some (output input cfg header a) ∧
      (MatchCLI.status a = .yes ∨ MatchCLI.status a = .no) ∧
      (MatchCLI.status a = .yes ↔ Public.Member cfg input.pattern input.subject) ∧
      (MatchCLI.status a = .no ↔ ¬ Public.Member cfg input.pattern input.subject) :=
  match_source_decides pin ordinary start (Public.input_domain rfl parser short time bounds)
    admitted rendered room early

end Publish
end RegexRel.SourceMatch
