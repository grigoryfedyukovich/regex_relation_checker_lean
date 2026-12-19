module

public import RegexRel.MatchRelG3ApiEntry
public import RegexRel.MatchRelG3RawNfaProfile
public import RegexRel.MatchRelG3Diagnostics
public import RegexRel.MatchRelG3CliEndpointCaptured

@[expose] public section
namespace RegexRel.MatchRelG3RawNfa

open MatchRelG3ApiEntry (analyzeDefault defaultBackend)
open MatchRelG3Analyze (Calls Cleanup)
open MatchRelG3Lift (Out parser convert checked)
open MatchRelG3CliControl (AnalysisError)
open MatchRelA4Unsupported (FrontendError pinnedGate rejectResult)
open MatchRelA4BaseReport (executeWithBase invocationRuntime)
open MatchRelA4MatchReport (capturedReport)
open MatchRelA4ValidateRefine (checkRecordWithDebug)
open MatchRelA4Linked (bit)
open MatchRelG3Diagnostic (debugString)
open MatchSource (Samples)
open MatchJSON (Measured Settings)
open MatchReport (Parameters RawResult)
open MatchCLI (Request)
open RustParserRecursive (Parsed)
open RustNfaArena (Resources Nfa)
open RegexConfig (Config)

/-- The raw library inputs have machine-width field types and can contain
zero thresholds and invalid CI exit values, as the public Rust Config can. -/
structure NativeConfig where
  alphabet : Alphabet := .ascii
  cap : UInt64 := 100000
  deadline : UInt64 := 5000
  repeatLimit : UInt64 := 1000
  dot : Bool := false
  ciExit : Int32 := 10

def NativeConfig.values (cfg : NativeConfig) : Config :=
  ⟨cfg.alphabet, cfg.cap.toNat, cfg.deadline.toNat, cfg.repeatLimit.toNat, cfg.dot, cfg.ciExit.toInt⟩

def NativeConfig.policy (cfg : NativeConfig) : RegexSourceLanguage.Policy :=
  RegexConfig.sourceProfile MatchRelG3CliEndpoint.wordMax cfg.values

def NativeConfig.request (cfg : NativeConfig) (pattern subject : String) : Request :=
  ⟨cfg.policy, pattern, subject, cfg.cap.toNat, cfg.deadline.toNat⟩

def NativeConfig.settings (cfg : NativeConfig) : Settings :=
  MatchJSON.settings cfg.policy cfg.cap.toNat cfg.deadline.toNat

def parameters (cfg : NativeConfig) (timing : Measured) (graph : Nfa) : Parameters :=
  ⟨cfg.settings, graph.states.length, timing.parsingMs, timing.buildMs⟩

abbrev ApiService := Calls NativeConfig RustPublicRoutes.Backend Unit Nat FrontendError Parsed
  Nfa RawResult Out AnalysisError

/-- The fixed Automata slot uses the inherited timed scan and independent
replay. Other backend objects cannot occur in the convenience function. -/
def apiService (rs : Resources) (samples : Samples) (timing : Measured)
    (pattern subject : String) : ApiService where
  now := fun _ => ()
  elapsed := fun phase _ => match phase with | .parse => timing.parsingMs | .build => timing.buildMs
  parse := fun pattern cfg =>
    parser MatchRelB2MirClassRefine.classAlt pattern (cfg.request pattern subject)
  isUnsupported := fun error => decide (error.kind = .unsupported)
  convertError := convert
  unsupported := fun .matchQuery label error cfg ms backend =>
    if backend = defaultBackend then
      (rejectResult {pinnedGate with diagnosticInput := label} (cfg.request pattern subject)
        {timing with parsingMs := ms} error .automata .forward).toOption.map Sum.inr
    else none
  compile := MatchRelG3Execution.compile rs
  dispatch := fun backend _ graph subject cfg =>
    if backend = defaultBackend then
      MatchRelC3Timed.defaultRaw ⟨graph, rs.stateSlots, cfg.cap.toNat, cfg.deadline.toNat, subject, samples⟩
    else none
  report := fun graph subject raw cfg parse build backend =>
    if backend = defaultBackend then
      (executeWithBase capturedReport (invocationRuntime cfg.settings .automata .forward)
        graph subject raw cfg.settings parse build backend).map Sum.inl
    else none
  validate := fun report graph subject => match report with
    | .inl draft => (checkRecordWithDebug debugString (bit rs.stateSlots)
        timing.validationMs draft graph subject).map checked
    | .inr _ => none

/-- The library returns a report projection or typed analysis error, without
the CLI formatter, header, exit policy, or config validation. -/
def api (rs : Resources) (samples : Samples) (timing : Measured)
    (cfg : NativeConfig) (pattern subject : String) : Option (Except AnalysisError Out × List Cleanup) :=
  analyzeDefault (apiService rs samples timing pattern subject) pattern subject cfg

theorem api_ignores_ci (rs : Resources) (samples : Samples) (timing : Measured)
    (cfg : NativeConfig) (pattern subject : String) (value : Int32) :
    api rs samples timing {cfg with ciExit := value} pattern subject =
      api rs samples timing cfg pattern subject := by
  rw [api, api, MatchRelG3ApiEntry.default_api_contract, MatchRelG3ApiEntry.default_api_contract]
  simp only [MatchRelG3Analyze.contract, apiService, NativeConfig.request, NativeConfig.settings,
    NativeConfig.policy, RegexConfig.sourceProfile, NativeConfig.values]
  rfl

end RegexRel.MatchRelG3RawNfa
