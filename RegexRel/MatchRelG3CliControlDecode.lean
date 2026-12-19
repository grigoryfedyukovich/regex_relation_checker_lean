module

public import RegexRel.MatchRelG3ConfigStartup
public import RegexRel.MatchText

@[expose] public section
namespace RegexRel.MatchRelG3CliControl

open MatchJSON (Text lit dec)
open MatchCLI (Process Rule Status utf)

inductive FrontendKind where
  | syntax | unsupported
  deriving DecidableEq, Repr

structure Frontend where
  kind : FrontendKind
  start : Nat
  stop : Nat
  message : String
  hint : Option String

inductive AnalysisError where
  | frontend (error : Frontend)
  | internal (message : String)

structure RunError where
  code : UInt8
  message : Text

inductive OutputChannel where
  | stdout | stderr
  deriving DecidableEq, Repr

inductive Flag where
  | json | stats
  deriving DecidableEq, Repr

structure Options where
  json : Bool
  stats : Bool
  rule : Rule

def Options.flag (options : Options) : Flag → Bool
  | .json => options.json
  | .stats => options.stats

/-- The decoded choices from the typed Match continuation and main's result
handling. Renderer callbacks already provide the respective print-frame bytes. -/
structure Image where
  jsonWhenSet : Bool
  statsField : Flag
  diagnosticChannel : OutputChannel
  ordinaryExit : UInt8
  inputExit : UInt8
  internalExit : UInt8
  errorNewline : String
  syntaxName : String
  unsupportedName : String
  inputLead : String
  inputLocation : String
  rangeSeparator : String
  messageSeparator : String
  hintLead : String
  internalLead : String
  reproduceLead : String
  argumentSeparator : String
  internalTrailer : String

structure Calls (Report : Type) where
  startup : Except Process (MatchConfig.Checked × ByteArray)
  analyze : MatchConfig.Checked → Option (Except AnalysisError Report)
  renderText : Bool → Report → Option ByteArray
  renderJson : Report → Option (Except RunError ByteArray)
  verdict : Report → Status
  fails : Rule → Status → Bool
  debugArgs : List String

def Image.kindName (image : Image) : FrontendKind → String
  | .syntax => image.syntaxName
  | .unsupported => image.unsupportedName

def Image.analysisError (image : Image) (debugArgs : List String) : AnalysisError → RunError
  | .frontend error =>
    ⟨image.inputExit,
      lit image.inputLead ++ lit (image.kindName error.kind) ++ lit image.inputLocation ++
        dec error.start ++ lit image.rangeSeparator ++ dec error.stop ++ lit image.messageSeparator ++
        lit error.message ++ (match error.hint with | some hint => lit image.hintLead ++ lit hint | none => [])⟩
  | .internal message =>
    ⟨image.internalExit,
      lit image.internalLead ++ lit message ++ lit image.reproduceLead ++
        lit (String.intercalate image.argumentSeparator debugArgs) ++ lit image.internalTrailer⟩

/-- Decoded part of main after a typed CLI invocation returns. Previously
printed configuration output remains present on every ordinary failure. -/
def Image.finish (image : Image) (printed : ByteArray) : Except RunError UInt8 → Process
  | .ok code => ⟨code, printed, ByteArray.empty⟩
  | .error err =>
    let diagnostic := utf (err.message ++ lit image.errorNewline)
    match image.diagnosticChannel with
    | .stderr => ⟨err.code, printed, diagnostic⟩
    | .stdout => ⟨err.code, printed ++ diagnostic, ByteArray.empty⟩

def Image.complete (image : Image) (calls : Calls Report) (options : Options)
    (config : MatchConfig.Checked) (header : ByteArray) (report : Report) : Option Process := do
  let rendered ←
    if options.json == image.jsonWhenSet then calls.renderJson report
    else (calls.renderText (options.flag image.statsField) report).map Except.ok
  match rendered with
  | .error err => return image.finish header (.error err)
  | .ok bytes =>
    let code :=
      if calls.fails options.rule (calls.verdict report) then UInt8.ofNat config.val.ciExitCode.toNat
      else image.ordinaryExit
    return image.finish (header ++ bytes) (.ok code)

def Image.run (image : Image) (calls : Calls Report) (options : Options) : Option Process := do
  match calls.startup with
  | .error error => return error
  | .ok (config, header) =>
    match ← calls.analyze config with
    | .error error => return image.finish header (.error (image.analysisError calls.debugArgs error))
    | .ok report => image.complete calls options config header report

theorem early_startup_returns (image : Image) (calls : Calls Report) (options : Options) (failure : Process)
    (failed : calls.startup = .error failure) : image.run calls options = some failure := by
  rw [Image.run, failed]
  rfl

end RegexRel.MatchRelG3CliControl
