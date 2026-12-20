module

public import RegexRel.SourceMatch.PublicEntry
public import RegexRel.SourceMatch.ParseMachine
public import RegexRel.SourceMatch.ConfigMetadata

/-!
# Linking the checked program to both native entry points

The outer clock reads are indexed by their own origins. The typed
interpreter invokes the parser on its UTF-8 representation. The
configured version executes the factory, orientation and worker method
tables before projecting the raw backend result.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Public

open RustNfaArena (Resources Nfa)
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input defaultSelection)
open MatchRelG3Analyze (Step captured contract Calls)
open MatchRelG3Lift (Out Wire checked convert)
open MatchRelA4BaseReport (Runtime invocationRuntime executeWithBase)
open MatchRelA4Unsupported (FrontendError pinnedGate rejectResult)
open MatchRelG3ApiEntry (defaultBackend)
open MatchRelG3Dispatch (WorkerCalls)
open MatchReport (RawResult)
open MatchSource (millis)

def program (files : PublicPin.Files) : Option (Array Step) := do
  let _ ← PublicPin.load files
  let text ← String.fromUTF8? files.nfa.mir
  Entry.code (Artifact.rows text) captured

theorem program_exact {files : PublicPin.Files} {p}
    (pin : PublicPin.load files = some p) : program files = some captured := by
  obtain ⟨text,same,code,_⟩ := Entry.bound pin
  unfold program
  rw [pin, same]
  rw [String.fromUTF8?, dite_eq_left (show text.toUTF8.IsValidUTF8 from text.isValidUTF8)]
  exact code

theorem program_refuses {files : PublicPin.Files} (bad : PublicPin.load files = none) :
    program files = none := by simp [program,bad]

def workers (rs : Resources) (samples : MatchSource.Samples) : WorkerCalls NativeConfig where
  nfa := fun g s c =>
    (Timed.run (Seen.calls collisions) methods (invocation rs samples c g s)).toOption.map
      (·.live.report.raw)
  brzozowski := fun _ _ _ => none
  antimirov := fun _ _ _ => none

abbrev Native := Calls NativeConfig Runtime Nat Nat FrontendError
  Parsed Nfa RawResult Out MatchRelG3CliControl.AnalysisError

def native (rs : Resources) (t : Time) (pattern subject : String) : Native where
  now := fun phase => match phase with | .parse => t.parseStart | .build => t.buildStart
  elapsed := fun phase start => match phase with
    | .parse => millis (t.parseEnd - start)
    | .build => millis (t.buildEnd - start)
  parse := fun pat cfg => Parse.entry MatchRelB2MirEndpoint.defaultAddress cfg pat
  isUnsupported := fun error => decide (error.kind = .unsupported)
  convertError := convert
  unsupported := fun .matchQuery label error cfg ms _ =>
    (rejectResult {pinnedGate with diagnosticInput := label} (cfg.request pattern subject)
      {t.measured with parsingMs := ms} error .automata .forward).toOption.map Sum.inr
  compile := Build.run rs
  dispatch := fun _ _ g s c => (workers rs t.worker).nfa g s c
  report := fun graph s raw cfg parse build runtime =>
    (executeWithBase MatchRelA4MatchReport.capturedReport runtime graph s raw
      cfg.settings parse build defaultBackend).map Sum.inl
  validate := fun report graph s => match report with
    | .inl draft => (Report.validate methods t.measured graph rs.stateSlots s draft).map checked
    | .inr _ => none

def analyze (files : PublicPin.Files) (rs : Resources) (t : Time)
    (cfg : NativeConfig) (pattern subject : String) : Wire :=
  (program files).bind fun code =>
    MatchRelG3Analyze.run code (native rs t pattern subject)
      ⟨pattern, subject, cfg, Config.automataRuntime cfg⟩

def withBackend (files : PublicPin.Files) (rs : Resources) (t : Time)
    (input : Input) (cfg : NativeConfig) (pattern subject : String) : Wire :=
  (program files).bind fun code =>
    MatchRelG3Analyze.run code
      {native rs t pattern subject with
       dispatch := Config.configuredDispatch (workers rs t.worker) input Parsed.expr}
      ⟨pattern,subject,cfg,Config.orientedRuntime cfg (MatchOrient.mode input.options.selection.orientation) none⟩

theorem wrapper (files : PublicPin.Files) (rs : Resources) (t : Time) (input : Input)
    (cfg : NativeConfig) (sel : input.options.selection = defaultSelection) :
    withBackend files rs t input cfg input.pattern input.subject =
      analyze files rs t cfg input.pattern input.subject := by
  unfold withBackend analyze
  rw [Config.configured_dispatch_eq _ _ sel, Config.forward_metadata _ _ sel, Config.direct_metadata]
  rfl

theorem analyze_eq {files : PublicPin.Files} {p} (pin : PublicPin.load files = some p)
    (rs : Resources) (t : Time) (cfg : NativeConfig) (pattern subject : String)
    (ready : Parse.Ready pattern) :
    analyze files rs t cfg pattern subject = run rs t.worker t.measured cfg pattern subject := by
  rw [analyze, program_exact pin, Option.bind_some, Config.direct_metadata,
    MatchRelG3Analyze.captured_analyzer_refines, run, MatchRelG3ApiEntry.default_api_contract]
  simp only [contract, native, calls, Parse.entry_exact _ _ _ ready, defaultBackend, ite_true,
    workers, Option.bind_eq_bind, Option.bind_some, Option.bind_map, Function.comp_def]
  rfl

end RegexRel.SourceMatch.Public
