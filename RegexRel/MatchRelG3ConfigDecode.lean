module

public import RegexRel.MatchConfig

@[expose] public section
namespace RegexRel.MatchRelG3Config

open RegexConfig (Config Overrides Error)

inductive Limit where
  | states | repetitions
  deriving DecidableEq, Repr

def Limit.read (field : Limit) (config : Config) : Nat :=
  match field with
  | .states => config.maxProductStates
  | .repetitions => config.maxRepeat

def Limit.assign (field : Limit) (config : Config) (value : Nat) : Config :=
  match field with
  | .states => {config with maxProductStates := value}
  | .repetitions => {config with maxRepeat := value}

def Limit.override (field : Limit) (flags : Overrides) : Option Nat :=
  match field with
  | .states => flags.maxProductStates
  | .repetitions => flags.maxRepeat

structure Validation where
  exitLow : Int
  exitHigh : Int
  firstLimit : Limit
  firstInvalid : Nat
  secondLimit : Limit
  secondInvalid : Nat
  invalidTimeout : Nat

def Validation.run (plan : Validation) (config : Config) : Except Error Config :=
  if ¬ (plan.exitLow ≤ config.ciExitCode ∧ config.ciExitCode ≤ plan.exitHigh) then .error .exitCode
  else if plan.firstLimit.read config = plan.firstInvalid then .error .stateLimit
  else if plan.secondLimit.read config = plan.secondInvalid then .error .repeatLimit
  else if config.timeoutMs = plan.invalidTimeout then .error .timeout
  else .ok config

inductive Update where
  | alphabet | limit (read write : Limit) | timeout | dot | exitCode
  deriving DecidableEq, Repr

structure Projection where
  ascii : Alphabet
  unicode : Alphabet
  updates : List Update

def Projection.alphabet (plan : Projection) : Alphabet → Alphabet
  | .ascii => plan.ascii
  | .unicode => plan.unicode

def Projection.step (plan : Projection) (flags : Overrides) (config : Config) : Update → Config
  | .alphabet => {config with alphabet := (flags.alphabet.map plan.alphabet).getD config.alphabet}
  | .limit read write => write.assign config ((read.override flags).getD (write.read config))
  | .timeout => {config with timeoutMs := flags.timeoutMs.getD config.timeoutMs}
  | .dot => {config with dotMatchesNewline := flags.dotMatchesNewline.getD config.dotMatchesNewline}
  | .exitCode => {config with ciExitCode := flags.ciExitCode.getD config.ciExitCode}

def Projection.run (plan : Projection) (flags : Overrides) (config : Config) : Config :=
  plan.updates.foldl (plan.step flags) config

/-- The failure retains the selected path and the original external error
until the captured CLI closure calls the supplied display operation. -/
inductive Failure (ReadError ParseError : Type) where
  | read (path : String) (source : ReadError)
  | parse (path : String) (source : ParseError)
  | invalid (cause : Error)

structure Files (ReadError ParseError : Type) where
  isFile : String → Bool
  read : String → Except ReadError String
  decode : String → Except ParseError Config
  displayPath : String → String

structure Display (ReadError ParseError RenderError : Type) where
  error : Failure ReadError ParseError → String
  render : Config → Except RenderError String
  renderError : RenderError → String

structure Image where
  validation : Validation
  projection : Projection
  defaults : Config
  localFile : String
  inputExit : UInt8
  renderingExit : UInt8
  inputPrefix : String
  renderingPrefix : String
  newline : String

def Files.loadRaw (fs : Files ReadError ParseError) (path : String) :
    Except (Failure ReadError ParseError) Config :=
  match fs.read path with
  | .error error => .error (.read (fs.displayPath path) error)
  | .ok contents => match fs.decode contents with
    | .error error => .error (.parse (fs.displayPath path) error)
    | .ok config => .ok config

def Image.load (image : Image) (fs : Files ReadError ParseError) (explicit : Option String) :
    Except (Failure ReadError ParseError) Config :=
  match explicit with
  | .some path => fs.loadRaw path
  | .none => if fs.isFile image.localFile then fs.loadRaw image.localFile else .ok image.defaults

def Image.prepare (image : Image) (fs : Files ReadError ParseError) (explicit : Option String)
    (flags : Overrides) : Except (Failure ReadError ParseError) Config :=
  match image.load fs explicit with
  | .error error => .error error
  | .ok raw => match image.validation.run (image.projection.run flags raw) with
    | .error err => .error (.invalid err)
    | .ok config => .ok config

def Image.startup (image : Image) (fs : Files ReadError ParseError)
    (display : Display ReadError ParseError RenderError) (explicit : Option String)
    (flags : Overrides) (showConfig : Bool) : Except (UInt8 × String) (Config × String) :=
  match image.prepare fs explicit flags with
  | .error err => .error (image.inputExit, image.inputPrefix ++ display.error err)
  | .ok config =>
    if showConfig then
      match display.render config with
      | .error error => .error (image.renderingExit, image.renderingPrefix ++ display.renderError error)
      | .ok header => .ok (config, header ++ image.newline)
    else .ok (config, "")

theorem load_read_error (fs : Files ReadError ParseError) (path : String) (err : ReadError)
    (failed : fs.read path = .error err) :
    fs.loadRaw path = .error (.read (fs.displayPath path) err) := by
  rw [Files.loadRaw, failed]

end RegexRel.MatchRelG3Config
