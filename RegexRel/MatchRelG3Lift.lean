module
public import RegexRel.MatchRelG3Process
public import RegexRel.MatchRelA4UnsupportedPublish
public import RegexRel.MatchRelB2MirWire
@[expose] public section
namespace RegexRel.MatchRelG3Lift
open MatchRelG3Analyze (Calls Input Cleanup captured run captured_analyzer_refines contract)
open MatchRelG3Measured (Analyzer)
open MatchRelG3CliControl (AnalysisError)
open MatchRelA4Unsupported (FrontendError ErrorKind DeclinedResult rejectResult pinnedGate)
open MatchReport (Record RawResult)
open MatchCLI (Request Reply)
open MatchRelA4ValidateDecode (Error)
open RustParserRecursive (Parsed)
open RustNfaArena (Nfa)
open RegexConfig (Selection)
open MatchRelB2MirParse (Alt)

abbrev Out := Sum Record DeclinedResult
abbrev Service := Calls Request Selection Unit Nat FrontendError Parsed Nfa RawResult Out AnalysisError
abbrev Wire := Option (Except AnalysisError Out × List Cleanup)
abbrev Raw := Option (Except Error Record × List Cleanup)

def publicError (e : MatchRelB2MirParse.Error) : FrontendError :=
  ⟨match e.kind with | .syntax => .syntax | .unsupported => .unsupported,
    e.message,⟨e.span.start,e.span.stop⟩,e.hint⟩

def parser (alt : Alt) (s : String) (q : Request) : Option (Except FrontendError Parsed) :=
  match MatchRelB2MirCaptured.captured.inner alt q.policy s with
  | .ok x => some (.ok x)
  | .error f => some (.error (publicError (MatchRelB2MirCaptured.captured.withDefaultHint
      (MatchRelB2MirWire.nativeError f))))

def convert (e : FrontendError) : AnalysisError :=
  .frontend ⟨match e.kind with | .syntax => .syntax | .unsupported => .unsupported,
    e.location.start,e.location.stop,e.message,e.hint⟩

def internal : Error → AnalysisError
  | .internal msg => .internal msg

def checked (r : Record × Except Error Unit) : Out × Except AnalysisError Unit :=
  (.inl r.1,r.2.mapError internal)

def lift (m : Analyzer) (alt : Alt) (t : MatchJSON.Measured) : Service where
  now := m.now
  elapsed := m.elapsed
  parse := parser alt
  isUnsupported := fun e => decide (e.kind = .unsupported)
  convertError := convert
  unsupported := fun .matchQuery label e q ms sel =>
    (rejectResult {pinnedGate with diagnosticInput := label} q {t with parsingMs := ms}
      e sel.backend (MatchOrient.mode sel.orientation)).toOption.map Sum.inr
  compile := m.compile
  dispatch := m.dispatch
  report := fun g subject raw q parseTime buildTime sel =>
    (m.report g subject raw q parseTime buildTime sel).map Sum.inl
  validate := fun r g subject => match r with
    | .inl record => (m.validate record g subject).map checked
    | .inr _ => none

def embed (x : Raw) : Wire :=
  x.map fun (out,drops) => (match out with
    | .ok r => Except.ok (.inl r)
    | .error err => Except.error (internal err), drops)

/-- The extended service has the same post-parse calls as the admitted
service. This covers resource failure, callee absence and rejected validation,
including the order of owned values dropped on each branch. -/
theorem regular (m : Analyzer) (alt : Alt) (t : MatchJSON.Measured)
    (input : Input Request Selection) (x : Parsed)
    (old : m.parse input.pattern input.config = some (.ok x))
    (parsed : parser alt input.pattern input.config = some (.ok x)) :
    run captured (lift m alt t) input = embed (run captured m input) := by
  rw [captured_analyzer_refines,captured_analyzer_refines]
  simp only [contract,lift,parsed,old,Option.bind_eq_bind,Option.bind_some]
  cases m.compile x with
  | none => rfl
  | some g =>
    simp only [Option.bind_some]
    cases m.dispatch input.backend x g input.subject input.config with
    | none => rfl
    | some data =>
      simp only [Option.bind_some]
      cases m.report g input.subject data input.config (m.elapsed .parse (m.now .parse))
        (m.elapsed .build (m.now .build)) input.backend with
      | none => rfl
      | some r =>
        simp only [Option.map_some,Option.bind_some]
        cases m.validate r g input.subject with
        | none => rfl
        | some pair =>
          rcases pair with ⟨result,error⟩
          cases error <;> rfl

def observe (render : Nat) : Wire → Option (Except AnalysisError Reply)
  | some (.error err,_) => some (.error err)
  | some (.ok (.inr early),[]) => some (.ok (.declined early.document))
  | some (.ok (.inl data),[.graph,.expression]) =>
    (MatchRelF3.reportDocument render data).map (fun doc => .ok (.normal doc))
  | _ => none

theorem validated (render : Nat) (data : Record) :
    observe render (embed (some (.ok data,[.graph,.expression]))) =
      (MatchRelG3Reply.fromProjection render (some (.ok data,[.graph,.expression]))).map Except.ok := by
  change (MatchRelF3.reportDocument render data).map _ = ((MatchRelF3.reportDocument render data).map _).map _
  cases MatchRelF3.reportDocument render data <;> rfl

end RegexRel.MatchRelG3Lift
