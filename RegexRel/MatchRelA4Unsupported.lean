module

public import RegexRel.MatchRelA4UnsupportedImage
public import RegexRel.MatchRelA4Assumptions

@[expose] public section
namespace RegexRel.MatchRelA4Unsupported

open MatchCLI (Issue Location Request Unsupported)
open MatchJSON (Measured Settings)
open MatchRelA4BaseReport (Value Runtime run eval baseCalls configValue invocationRuntime expectedSemantics)
open MatchRelA4ReportLeaves (Regs runTiming pinnedTiming refresh_total_fields_exact)

inductive ErrorKind where
  | syntax
  | unsupported
  deriving DecidableEq

def ErrorKind.label : ErrorKind → String
  | .syntax => "syntax"
  | .unsupported => "unsupported"

structure FrontendError where
  kind : ErrorKind
  message : String
  location : Location
  hint : Option String

def errorNew (image : FrontendImage) (kind : ErrorKind) (convert : String → String)
    (message : String) (span : Location) : FrontendError :=
  let endpoints := [span.start, span.stop]
  ⟨kind, convert message,
    ⟨endpoints[image.startField]?.getD 0, endpoints[image.endField]?.getD 0⟩, none⟩

def withHint (convert : String → String) (failure : FrontendError) (message : String) : FrontendError :=
  {failure with hint := some (convert message)}

def withDefault (image : FrontendImage) (failure : FrontendError) : FrontendError :=
  {failure with hint := some (failure.hint.getD image.fallback)}

theorem captured_frontend_new (kind : ErrorKind) (supplied : String) (convert : String → String)
    (span : Location) :
    errorNew pinnedFrontend kind convert supplied span = ⟨kind, convert supplied, span, none⟩ := by
  cases span
  rfl

theorem captured_frontend_hint (error : FrontendError) (text : String) (convert : String → String) :
    (withHint convert error text).hint = some (convert text) ∧
    (withHint convert error text).kind = error.kind ∧
    (withHint convert error text).message = error.message ∧
    (withHint convert error text).location = error.location ∧
    (withDefault pinnedFrontend error).hint = MatchCLI.ensure error.hint :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

def ofIssue (issue : Issue) : FrontendError :=
  withHint id (errorNew pinnedFrontend .unsupported id issue.message issue.loc) (MatchCLI.hint issue.tip)

def FrontendError.toValue (error : FrontendError) : Value :=
  .row [.text error.kind.label, .text error.message, .number error.location.start, .number error.location.stop,
    (error.hint.map fun hint => Value.row [.text hint]).getD .absent]

def unsupportedInputs (input : String) (error : FrontendError) (cfg : Settings)
    (parsing : Nat) : Regs Value :=
  [(1, .query .match), (2, .text input), (3, error.toValue), (4, configValue cfg),
    (5, .number parsing), (6, .backend)]

def sourceTimes (parsing : Nat) : List Nat := [parsing, 0, 0, 0, 0, 0, 0]

def earlyTimes (parsing total : Nat) : List Nat := [parsing, 0, 0, 0, 0, 0, total]

def expectedDiagnostic (runtime : Runtime) (input : String) (failure : FrontendError) : Value :=
  .row [.text "RR_UNSUPPORTED", .text failure.message, .row [.text input], .row [failure.toValue],
    runtime.assumptions]

def expectedUnsupported (runtime : Runtime) (input : String) (failure : FrontendError)
    (cfg : Settings) (parsing total : Nat) : Value :=
  .row [.text "1", .text "0.1.2", .row [.text runtime.name, .text runtime.version,
      .text runtime.orientation, .absent], .query .match, .status .unsupported, .absent,
    expectedDiagnostic runtime input failure,
    .row [.number 0, .absent, .number 0, .number 0, .number cfg.cap, .number cfg.timeout,
      .flag cfg.ascii, .row ((earlyTimes parsing total).map Value.number)],
    expectedSemantics runtime cfg]

private def initialRegisters (r : Runtime) (input : String) (failure : FrontendError)
    (cfg : Settings) (parsing : Nat) : Regs Value :=
  List.append [
    (37, .reference 32), (32, .row ((sourceTimes parsing).map Value.number)),
    (35, .row (List.replicate 7 (.number 0))), (33, .number parsing), (34, .reference 5),
    (30, .flag cfg.ascii), (29, .number cfg.timeout), (28, .number cfg.cap), (27, .absent),
    (17, expectedDiagnostic r input failure), (25, r.assumptions), (24, .row [failure.toValue]),
    (22, .row [.text input]), (23, .text input), (20, .text failure.message), (21, .text failure.message),
    (18, .text "RR_UNSUPPORTED"), (19, .text "RR_UNSUPPORTED"), (16, .absent), (15, .status .unsupported),
    (7, .row [.text r.name, .text r.version, .text r.orientation, .absent]), (14, .absent),
    (12, .text r.orientation), (13, .text r.orientation), (10, .text r.version), (11, .text r.version),
    (8, .text r.name), (9, .text r.name)] (unsupportedInputs input failure cfg parsing)

private def refreshResult (r : Runtime) (input : String) (failure : FrontendError)
    (cfg : Settings) (parsing : Nat) : Option (Value × Regs Value) := do
  let updated ← runTiming pinnedTiming (sourceTimes parsing)
  return (.absent, (32, .row (updated.map Value.number)) :: initialRegisters r input failure cfg parsing)

def runUnsupported (image : List MatchRelA4BaseReport.Block) (r : Runtime) (input : String)
    (failure : FrontendError) (cfg : Settings) (parsing : Nat) : Option Value :=
  let runtime := MatchRelA4BaseReport.standardRuntime r
  run image runtime (baseCalls runtime) (unsupportedInputs input failure cfg parsing)

private theorem at_refresh (r : Runtime) (input : String) (failure : FrontendError)
    (cfg : Settings) (parsing : Nat) :
    runUnsupported pinnedUnsupported r input failure cfg parsing = (do
      let (v, regs) ← refreshResult r input failure cfg parsing
      let runtime := MatchRelA4BaseReport.standardRuntime r
      eval pinnedUnsupported runtime (baseCalls runtime) 2 13 ((36, v) :: regs)) := by
  rfl

/-- A complete interpreted report preserves the incoming error including
    its span and hint, supplies zero analysis counters and the parse-only
    timing snapshot, and omits witness, right graph and probe selection. -/
theorem unsupported_report_exact (r : Runtime) (input : String) (failure : FrontendError)
    (cfg : Settings) (parsing : Nat) :
    runUnsupported pinnedUnsupported r input failure cfg parsing =
      if parsing < 2^128 then some (expectedUnsupported r input failure cfg parsing parsing) else none := by
  have timing := refresh_total_fields_exact (MatchCLI.early parsing) 0 0
  change runTiming pinnedTiming (sourceTimes parsing) =
    (if parsing + 0 + 0 + 0 + 0 + 0 < 2^128 then
      some (earlyTimes parsing (parsing + 0 + 0 + 0 + 0 + 0)) else none) at timing
  simp only [Nat.add_zero] at timing
  rw [at_refresh, refreshResult, timing]
  split <;> rfl

/-- Recover a typed unsupported reply from the emitted report row. The
    captured Match caller passes the literal diagnostic label "regex". -/
def projectDoc (settings : Settings) (rendering : Nat) : Value → Option Unsupported
  | .row [_, _, _, .query .match, .status .unsupported, .absent,
      .row [.text _, .text _, .row [.text "regex"],
        .row [.row [.text "unsupported", .text message, .number first, .number last,
          .row [.text hint]]], _],
      .row [.number 0, .absent, .number 0, .number 0,
        .number cap, .number timeout, .flag ascii,
        .row [.number parsing, .number 0, .number 0, .number 0, .number 0, .number 0, .number _]],
      .row [_, _, _, .flag dotNewline, _]] =>
    some ⟨⟨message, ⟨first, last⟩, MatchCLI.hintTag hint⟩,
      ⟨ascii, cap, timeout, settings.repeatBound, dotNewline⟩, parsing, rendering⟩
  | _ => none

def requestSettings (q : Request) : Settings :=
  MatchJSON.settings q.policy q.cap q.deadline

theorem projected_unsupported_earlyDoc (q : Request) (m : Measured) (e : Issue)
    (backend : RegexConfig.Backend) (mode : MatchOrient.Mode) :
    let cfg := requestSettings q
    let runtime := invocationRuntime cfg backend mode
    (runUnsupported pinnedUnsupported runtime pinnedGate.diagnosticInput (ofIssue e) cfg m.parsingMs).bind
        (projectDoc cfg m.renderingMs) =
      if m.parsingMs < 2^128 then some (MatchCLI.earlyDoc q m e) else none := by
  dsimp only
  rw [unsupported_report_exact]
  split
  · change some (⟨⟨e.message, ⟨e.loc.start, e.loc.stop⟩, MatchCLI.hintTag (MatchCLI.hint e.tip)⟩,
      requestSettings q, m.parsingMs, m.renderingMs⟩ : Unsupported) = _
    rw [MatchCLI.tip_round]
    rfl
  · rfl

structure DeclinedResult where
  pattern : String
  subject : String
  report : Value
  document : Unsupported

inductive Failure where
  | input (error : FrontendError)
  | timingOverflow
  | wrongReportProjection

def rejectResult (gate : RejectGate) (q : Request) (m : Measured) (error : FrontendError)
    (backend : RegexConfig.Backend) (mode : MatchOrient.Mode) : Except Failure DeclinedResult :=
  if decide (error.kind = .unsupported) = gate.reportUnsupported then
    let cfg := requestSettings q
    let runtime := invocationRuntime cfg backend mode
    match runUnsupported pinnedUnsupported runtime gate.diagnosticInput error cfg m.parsingMs with
    | none => .error .timingOverflow
    | some row =>
      match projectDoc cfg m.renderingMs row with
      | none => .error .wrongReportProjection
      | some document => .ok ⟨q.pattern, q.subject, row, document⟩
  else .error (.input error)

def ofSyntax (e : MatchCLI.SyntaxError) : FrontendError :=
  withHint id (errorNew pinnedFrontend .syntax id e.message e.loc) (MatchCLI.help e.advice)

theorem syntax_remains_input_failure (q : Request) (m : Measured) (s : MatchCLI.SyntaxError)
    (backend : RegexConfig.Backend) (mode : MatchOrient.Mode) :
    rejectResult pinnedGate q m (ofSyntax s) backend mode = .error (.input (ofSyntax s)) ∧
    (ofSyntax s).location = s.loc ∧ (ofSyntax s).message = s.message ∧
    (ofSyntax s).hint = some (MatchCLI.help s.advice) := by
  rcases s with ⟨⟨first, last⟩, message, advice⟩
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem captured_match_unsupported (q : Request) (m : Measured) (e : Issue)
    (backend : RegexConfig.Backend) (mode : MatchOrient.Mode) :
    let cfg := requestSettings q
    let runtime := invocationRuntime cfg backend mode
    rejectResult pinnedGate q m (ofIssue e) backend mode =
      if m.parsingMs < 2^128 then
        .ok ⟨q.pattern, q.subject, expectedUnsupported runtime "regex" (ofIssue e) cfg m.parsingMs m.parsingMs,
          MatchCLI.earlyDoc q m e⟩
      else .error .timingOverflow := by
  dsimp only
  unfold rejectResult
  rw [show decide ((ofIssue e).kind = .unsupported) = pinnedGate.reportUnsupported from rfl]
  rw [ite_eq_left rfl]
  dsimp only
  rw [unsupported_report_exact]
  by_cases fits : m.parsingMs < 2^128
  · have projected := projected_unsupported_earlyDoc q m e backend mode
    dsimp only at projected
    rw [unsupported_report_exact, ite_eq_left fits, ite_eq_left fits] at projected
    rw [ite_eq_left fits, ite_eq_left fits]
    rw [Option.bind_some] at projected
    dsimp only
    rw [projected]
    rfl
  · simp only [fits, ite_false]

theorem captured_unsupported_is_result (q : Request) (m : Measured) (e : Issue)
    (backend : RegexConfig.Backend) (mode : MatchOrient.Mode) (fits : m.parsingMs < 2^128) :
    ∃ result, rejectResult pinnedGate q m (ofIssue e) backend mode = .ok result ∧
      result.pattern = q.pattern ∧ result.subject = q.subject ∧ result.document = MatchCLI.earlyDoc q m e := by
  rw [captured_match_unsupported, ite_eq_left fits]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem captured_unsupported_publication_width (q : Request) (m : Measured) (e : Issue) :
    MatchCLI.elapsed (.result (.declined (MatchCLI.earlyDoc q m e))) = m.parsingMs + m.renderingMs ∧
      (MatchCLI.FitsTime (.result (.declined (MatchCLI.earlyDoc q m e))) ↔ m.parsingMs + m.renderingMs < 2^128) :=
  ⟨rfl, Iff.rfl⟩

theorem wrong_span_control :
    (errorNew pinnedFrontend .unsupported id "message" ⟨2, 6⟩).location = ⟨2, 6⟩ ∧
    (errorNew collapsedSpan .unsupported id "message" ⟨2, 6⟩).location = ⟨2, 2⟩ :=
  ⟨rfl, rfl⟩

theorem flipped_gate_control (q : Request) (m : Measured) (issue : Issue)
    (backend : RegexConfig.Backend) (mode : MatchOrient.Mode) (fits : m.parsingMs < 2^128) :
    (∃ result, rejectResult pinnedGate q m (ofIssue issue) backend mode = .ok result) ∧
    rejectResult flippedGate q m (ofIssue issue) backend mode = .error (.input (ofIssue issue)) := by
  exact ⟨⟨_, (captured_match_unsupported q m issue backend mode).trans (ite_eq_left fits)⟩, rfl⟩

def observedInput (value : Value) : Option String := do
  let diagnostics ← value.field 6
  let input ← diagnostics.field 2
  let .text name ← input.field 0 | none
  return name

theorem wrong_diagnostic_input_control (r : Runtime) (e : FrontendError) (cfg : Settings) :
    (runUnsupported pinnedUnsupported r "regex" e cfg 0).bind observedInput = some "regex" ∧
    (runUnsupported wrongDiagnosticInput r "regex" e cfg 0).bind observedInput = some "RR_UNSUPPORTED" :=
  ⟨rfl, rfl⟩

end RegexRel.MatchRelA4Unsupported
