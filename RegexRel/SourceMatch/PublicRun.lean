module

public import RegexRel.SourceMatch.PublicTime
public import RegexRel.SourceMatch.ParseClassification
public import RegexRel.SourceMatch.BuildRun
public import RegexRel.SourceMatch.Report

/-!
# Executable instantiation of the public default analysis

Control, exceptional returns, argument order and release order come from
the captured analyzer. The backend uses the byte iterator, collision-safe
table, packed graph and independent replay. No parse tree, graph, raw
result, witness or validated report is supplied by the caller.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Public

open MatchRelG3ApiEntry (analyzeDefault defaultBackend default_api_contract)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError pinnedGate rejectResult)
open MatchRelG3Lift (Out Wire convert checked)
open MatchRelG3Analyze (Calls contract)
open MatchSource (Samples)
open MatchJSON (Measured)
open RustParserRecursive (Parsed)
open RustNfaArena (Resources Nfa)

def collisions : Seen.Hash := fun _ => 0
def methods := Edges.methods binary (Edges.packed false)

abbrev Service := Calls NativeConfig RustPublicRoutes.Backend Unit Nat FrontendError
  Parsed Nfa MatchRelC3Timed.BackendResult Out MatchRelG3CliControl.AnalysisError

def calls (rs : Resources) (samples : Samples) (timing : Measured)
    (pattern subject : String) : Service where
  now := fun _ => ()
  elapsed := fun phase _ => match phase with | .parse => timing.parsingMs | .build => timing.buildMs
  parse := fun pat cfg => some (Parse.run cfg pat)
  isUnsupported := fun error => decide (error.kind = .unsupported)
  convertError := convert
  unsupported := fun .matchQuery label error cfg ms backend =>
    if backend = defaultBackend then
      (rejectResult {pinnedGate with diagnosticInput := label} (cfg.request pattern subject)
        {timing with parsingMs := ms} error .automata .forward).toOption.map Sum.inr
    else none
  compile := Build.run rs
  dispatch := fun backend _ graph s cfg =>
    if backend = defaultBackend then
      (Timed.run (Seen.calls collisions) methods (invocation rs samples cfg graph s)).toOption.map
        (·.live.report)
    else none
  report := fun graph s raw cfg parse build backend =>
    if backend = defaultBackend then
      (Report.draft cfg {timing with parsingMs := parse, buildMs := build} graph s raw).map Sum.inl
    else none
  validate := fun report graph s => match report with
    | .inl draft => (Report.validate methods timing graph rs.stateSlots s draft).map checked
    | .inr _ => none

def run (rs : Resources) (samples : Samples) (timing : Measured)
    (cfg : NativeConfig) (pattern subject : String) : Wire :=
  analyzeDefault (calls rs samples timing pattern subject) pattern subject cfg

variable {rs : Resources} {samples : Samples} {timing : Measured} {cfg : NativeConfig}
  {pattern subject : String} {tree : Parsed} {g : Nfa} {out : Timed.Output Seen.Table}

theorem run_success (parsed : Parse.run cfg pattern = .ok tree) (built : Build.run rs tree = some g)
    (body : Timed.run (Seen.calls collisions) methods (invocation rs samples cfg g subject) = .ok out)
    {record : MatchReport.Record} (result : Report.run methods cfg timing g rs.stateSlots subject
      out.live.report = some (record,.ok ())) :
    run rs samples timing cfg pattern subject = some (.ok (.inl record), [.graph,.expression]) := by
  obtain ⟨draft, draftEq, ok⟩ := Option.bind_eq_some_iff.mp result
  rw [run, default_api_contract]
  simp only [contract, calls, parsed, built, body, defaultBackend, ite_true, Option.bind_eq_bind,
    Option.bind_some, Except.toOption, Option.map_some, draftEq, ok, checked]
  rfl

theorem run_early {e : FrontendError} (rejected : Parse.run cfg pattern = .error e) :
    run rs samples timing cfg pattern subject =
      MatchRelG3RawNfa.api rs samples timing cfg pattern subject := by
  rw [run, MatchRelG3RawNfa.api, default_api_contract, default_api_contract]
  simp only [contract, calls, MatchRelG3RawNfa.apiService, Parse.api_parse, rejected,
    Option.bind_eq_bind, Option.bind_some]

end RegexRel.SourceMatch.Public
