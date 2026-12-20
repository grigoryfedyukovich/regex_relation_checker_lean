module

public import RegexRel.SourceMatch.PublicLink
public import RegexRel.SourceMatch.BrzoRun
public import RegexRel.SourceMatch.AntiRun
public import RegexRel.SourceMatch.OrientDispatch
public import RegexRel.SourceMatch.OrientMetadata
public import RegexRel.MatchRelG3Integrated

/-! The configured analyzer at the typed Match boundary. The two calls to
the timed worker and the independent check use different services. A fixed
hash forces full key comparisons in every bucket. -/

@[expose] public section
namespace RegexRel.SourceMatch.Builtin

open RustNfaArena (Resources Nfa)
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Analyze (Step captured contract Calls)
open MatchRelG3Lift (Out Wire checked convert)
open MatchRelA4BaseReport (executeWithBase)
open MatchRelA4Unsupported (FrontendError pinnedGate rejectResult)
open MatchRelG3Dispatch (WorkerCalls)
open MatchRelG3Measured (Hashes metadata)
open MatchReport (RawResult)
open MatchCLI (Request)
open MatchSource (millis Samples)
open RegexConfig (Selection)
open Public (Time)

def hashes : Hashes := ⟨fun _ => 0, fun _ => 0⟩

def session (t : Time) (sel : Selection) : MatchOrient.Run :=
  ⟨sel.backend, MatchOrient.mode sel.orientation, MatchSource.clock t.worker,
    0, t.measured, false, false⟩

def reference (rs : Resources) (t : Time) (cfg : NativeConfig) (sel : Selection)
    (pattern subject : String) : Wire :=
  MatchRelG3Analyze.run captured
    (MatchRelG3Lift.lift (MatchRelG3Integrated.base hashes rs (session t sel) t.worker)
      MatchRelB2MirClassRefine.classAlt t.measured)
    ⟨pattern,subject,cfg.request pattern subject,sel⟩

def nfa (rs : Resources) (samples : Samples) (g : Nfa) (s : String) (q : Request) :
    Option RawResult :=
  (Timed.run (Seen.calls Public.collisions) Public.methods
    ⟨g,rs.stateSlots,q.cap,q.deadline,s,samples⟩).toOption.map (·.live.report.raw)

def workers (h : Hashes) (rs : Resources) (samples : Samples) : WorkerCalls Request where
  nfa := nfa rs samples
  brzozowski := Brzo.run h samples
  antimirov := Anti.run h samples

abbrev Native := Calls Request Selection Nat Nat FrontendError
  Parsed Nfa RawResult Out MatchRelG3CliControl.AnalysisError

def services (rs : Resources) (t : Time) (cfg : NativeConfig) : Native where
  now := fun phase => match phase with | .parse => t.parseStart | .build => t.buildStart
  elapsed := fun phase start => match phase with
    | .parse => millis (t.parseEnd - start)
    | .build => millis (t.buildEnd - start)
  parse := fun pat _ => Parse.entry MatchRelB2MirEndpoint.defaultAddress cfg pat
  isUnsupported := fun error => decide (error.kind = .unsupported)
  convertError := convert
  unsupported := fun .matchQuery label error q ms sel =>
    (rejectResult {pinnedGate with diagnosticInput := label} q
      {t.measured with parsingMs := ms} error sel.backend
      (MatchOrient.mode sel.orientation)).toOption.map Sum.inr
  compile := Build.run rs
  dispatch := Orient.dispatch (workers hashes rs t.worker)
  report := fun graph s raw q parse build sel =>
    (executeWithBase MatchRelA4MatchReport.capturedReport (Orient.runtime sel q) graph s raw
      (MatchJSON.settings q.policy q.cap q.deadline) parse build sel).map Sum.inl
  validate := fun report graph s => match report with
    | .inl draft => (Report.validate Public.methods t.measured graph rs.stateSlots s draft).map checked
    | .inr _ => none

def run (rs : Resources) (t : Time) (cfg : NativeConfig) (sel : Selection)
    (pattern subject : String) : Wire :=
  MatchRelG3Analyze.run captured (services rs t cfg)
    ⟨pattern,subject,cfg.request pattern subject,sel⟩

end RegexRel.SourceMatch.Builtin
