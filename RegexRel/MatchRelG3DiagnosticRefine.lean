module

public import RegexRel.MatchRelG3DiagnosticCaptured
public import RegexRel.MatchRelB2MirWire
public import RegexRel.MatchRelA4ValidateRecord
public import RegexRel.MatchRelF3Failures
public import RegexRel.RustDebugDecimal

@[expose] public section
namespace RegexRel.MatchRelG3Diagnostic

open MatchRelG3CliControl (AnalysisError Frontend FrontendKind captured)
open MatchCLI (Process)
open MatchRelA4ValidateRefine (checkRecordWithDebug ofRecord recordServices)
open MatchRelA4ValidateDecode (Error Matches)

/-- This table is tied to the pinned native std. Runtime inputs supply the
    subject and argv as strings, without a quoting or classification callback. -/
def searchEscapes (scalar low high : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if low < high then
      let mid := (low + high) / 2
      match unicodeEscapes[mid]? with
      | none => false
      | some (first, last) =>
        if scalar < first then searchEscapes scalar low mid fuel
        else if last < scalar then searchEscapes scalar (mid + 1) high fuel
        else true
    else false

set_option maxRecDepth 5000 in
theorem escape_table_fits : unicodeEscapes.size ≤ 2^10 := by decide

def hasUnicodeEscape (scalar : Nat) : Bool :=
  searchEscapes scalar 0 unicodeEscapes.size 10

def debugChar (c : Char) : List Char :=
  match c with
  | '\x00' => ['\\', '0']
  | '\t' => ['\\', 't']
  | '\n' => ['\\', 'n']
  | '\r' => ['\\', 'r']
  | '"' => ['\\', '"']
  | '\\' => ['\\', '\\']
  | c => if hasUnicodeEscape c.toNat then
      ['\\', 'u', '{'] ++ RustDebugRadix.encodeHex c.toNat ++ ['}']
    else [c]

def debugString (value : String) : String :=
  String.ofList ('"' :: (value.toList.flatMap debugChar ++ ['"']))

def debugArgs (args : List String) : List String := args.map debugString

def parserFrontend (error : MatchRelB2MirParse.Error) : Frontend :=
  let kind := match error.kind with
    | .syntax => FrontendKind.syntax
    | .unsupported => FrontendKind.unsupported
  ⟨kind, error.span.start, error.span.stop, error.message, error.hint⟩

def validatorError : Error → AnalysisError
  | .internal message => fromInternal message

def emit (header : ByteArray) (rawArgs : List String) (error : AnalysisError) : Process :=
  captured.finish header (.error (captured.analysisError (debugArgs rawArgs) error))

def frontendBytes (kind : String) (start stop : List Char) (message : String)
    (hint : Option String) : ByteArray :=
  MatchCLI.utf ("input error [".toList ++ kind.toList ++ "] at bytes ".toList ++
    start ++ "..".toList ++ stop ++ ": ".toList ++ message.toList ++
    (match hint with | none => [] | some s => "\nhint: ".toList ++ s.toList) ++ ['\n'])

/-- Decode the Rust formatter's display fields, including both native usize
    arguments, the absent/present hint choice and the final stderr newline. -/
theorem frontend_usize_exact (header : ByteArray) (args : List String) (kind : FrontendKind)
    (start stop : USize) (msg : String) (hint : Option String) :
    emit header args (fromFrontend ⟨kind, start.toNat, stop.toNat, msg, hint⟩) =
      ⟨2, header, frontendBytes (captured.kindName kind) (RustDebugDecimal.formatUSize start)
        (RustDebugDecimal.formatUSize stop) msg hint⟩ := by
  rw [RustDebugDecimal.formatUSize_eq_encodeDecimal, RustDebugDecimal.formatUSize_eq_encodeDecimal]
  simp only [emit, fromFrontend, MatchRelG3CliControl.Image.finish,
    MatchRelG3CliControl.Image.analysisError, captured, frontendBytes, MatchJSON.lit,
    MatchJSON.dec, RustDebugRadix.encodeDecimal, List.append_assoc]
  cases hint <;> rfl

/-- The parser's reported byte span and hint flow through the input
    constructor and CLI display without any caller-selected public fields. -/
theorem parser_syntax_bytes (policy : RegexSourceLanguage.Policy) (pattern : String)
    (fault : ParserSites.Fault) (err : MatchCLI.SyntaxError)
    (parsed : ParserSites.parse policy pattern = .error fault)
    (reported : fault.report = .invalid err) (header : ByteArray) (args : List String) :
    (MatchRelB2MirWire.parse policy pattern).toOption = none ∧
    (match MatchRelB2MirWire.parse policy pattern with
      | .ok _ => none
      | .error error => some (emit header args (fromFrontend (parserFrontend error)))) =
        some ⟨2, header, MatchCLI.syntaxBytes err⟩ := by
  rw [MatchRelB2MirWire.public_parse_exact, parsed]
  simp only [reported, MatchCLI.locationOf, MatchCLI.severity, MatchCLI.messageOf, MatchCLI.guidance]
  exact ⟨rfl, congrArg some (MatchRelG3CliControl.captured_syntax_stderr header (debugArgs args) err)⟩

def checkRecord := checkRecordWithDebug debugString

theorem checked_record_mismatch (replay : Matches) (elapsed : Nat)
    (report : MatchReport.Record) (graph : RustNfaArena.Nfa) (subject : String)
    (claimed actual : Bool)
    (claim : MatchReportValidation.claim (ofRecord report).verdict = some claimed)
    (replayed : replay graph subject = some actual) (different : actual ≠ claimed) :
    checkRecord replay elapsed report graph subject =
      some (report, .error (.internal (MatchRelF3.validationMessage
        (debugString subject) claimed actual))) := by
  unfold checkRecord checkRecordWithDebug
  rw [MatchRelA4ValidateRefine.captured_mismatch replay (recordServices debugString elapsed)
    (ofRecord report) graph subject 0 claimed actual claim rfl replayed different]
  exact congrArg (fun updated => some (updated, Except.error (Error.internal
    (MatchRelF3.validationMessage (debugString subject) claimed actual))))
    (MatchRelA4ValidateRefine.record_round_trip report)

/-- Validation replays the original subject and graph. A differing claim
    carries the native-format subject into the internal CLI branch. -/
theorem validation_mismatch_bytes (replay : Matches) (elapsed : Nat)
    (report : MatchReport.Record) (graph : RustNfaArena.Nfa) (subject : String)
    (claimed actual : Bool)
    (claim : MatchReportValidation.claim (ofRecord report).verdict = some claimed)
    (replayed : replay graph subject = some actual) (different : actual ≠ claimed)
    (header : ByteArray) (args : List String) :
    ((checkRecord replay elapsed report graph subject).bind fun (_, result) =>
      match result with
      | .ok _ => none
      | .error err => some (emit header args (validatorError err))) =
      some (MatchConfig.attach header (MatchText.internal
        (MatchRelF3.validationMessage (debugString subject) claimed actual) (debugArgs args))) := by
  rw [checked_record_mismatch replay elapsed report graph subject claimed actual claim replayed different]
  exact congrArg some (MatchRelG3CliControl.captured_internal_stderr header (debugArgs args)
    (MatchRelF3.validationMessage (debugString subject) claimed actual))

end RegexRel.MatchRelG3Diagnostic
