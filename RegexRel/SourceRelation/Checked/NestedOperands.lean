module

public import RegexRel.SourceMatch.Trust.NestedMatch
public import RegexRel.SourceRelation.Checked.SidedFrames
public import RegexRel.SourceRelation.Checked.SharedFrontend

/-! Evaluate the left (or unary) request before any right request. Every
attempted parse projects its own checked frame receipt into the decoded
call-site switch. An unavailable receipt cannot select a fallback parser. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.NestedOperands

open SourceMatch SourceMatch.Trust
open RelationModel (Request)
open RegexScalarCodec (QueryInput)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError)
open RustParserRecursive (Parsed)

set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

variable {pin : Canonical.Capture} {pg : CommandTrace.Program pin}

def parse {files : PublicPin.Files} (c : FrameMatch.Certificate files) (cfg : NativeConfig)
    (text : String) : Option (Except FrontendError Parsed) :=
  ((NestedMatch.entry c cfg text).map
    NestedFrames.Receipt.visible).map (ParserCleanup.Result.output ∘ RecursiveCleanup.ParsedRun.result)

theorem parse_exact {files : PublicPin.Files} (c : FrameMatch.Certificate files) (cfg : NativeConfig)
    (text : String) (width : text.utf8ByteSize < 2^64) :
    parse c cfg text = some (Parse.run cfg text) := by
  erw [parse,NestedMatch.parser_exact c cfg text,HintOwnership.parse_exact,
    PublicMatchExecution.parse_exact c.base.base.recursiveChecked c.base.base.parserChecked,
    CharsetMatch.parse_exact _ cfg text width]

theorem parse_outside {files : PublicPin.Files} (c : FrameMatch.Certificate files)
    (cfg : NativeConfig) (text : String) (tooWide : ¬text.utf8ByteSize < 2^64) :
    parse c cfg text = none := by
  unfold parse
  rw [NestedMatch.parser_exact c cfg text,HintOwnership.parse,dite_eq_right tooWide]
  rfl

def parseAt (c : FrameMatch.Certificate pin.files.builtin.publicFiles) (p : TextPreparation.Image pg) (cfg : NativeConfig) (side : Side) (text : String) :
    Option (Except FrontendError Parsed) := do
  let parsed ← parse c cfg text
  let (failed, unsupported, expected) := match parsed with
    | .ok _ => (false, false, match side with
      | .regex => 5 | .left => 14 | .right => 23)
    | .error error =>
      let unsupported := decide (error.kind = .unsupported)
      (true, unsupported, match side with
        | .regex => if unsupported then 7 else 8
        | .left => if unsupported then 16 else 17
        | .right => if unsupported then 25 else 26)
  guard (CallRoute.parsePC p.selection.calls side failed unsupported == some expected)
  return parsed

variable (c : FrameMatch.Certificate pin.files.builtin.publicFiles)

theorem reached_width (p : TextPreparation.Image pg) (cfg : NativeConfig) (side : Side)
    (text : String) {seen : Except FrontendError Parsed}
    (ran : parseAt c p cfg side text = some seen) : text.utf8ByteSize < 2^64 := by
  by_contra wide
  unfold parseAt at ran
  rw [parse_outside c cfg text wide] at ran
  contradiction

theorem parse_at_exact (p : TextPreparation.Image pg) (cfg : NativeConfig) (side : Side)
    (text : String) : parseAt c p cfg side text = TextPreparation.parseAt p cfg side text := by
  by_cases width : text.utf8ByteSize < 2^64
  · simp only [parseAt,TextPreparation.parseAt,parse_exact c cfg text width,
      ClassCompilation.parse_exact p.grammar cfg text width]
    rfl
  · unfold parseAt TextPreparation.parseAt
    rw [parse_outside c cfg text width,ClassCompilation.parse,dite_eq_right width]
    rfl

def read (c : FrameMatch.Certificate pin.files.builtin.publicFiles) (p : TextPreparation.Image pg) (cfg : NativeConfig) :
    Request → Option (Except FrontendFailure QueryInput)
  | .empty text => do
    match ← parseAt c p cfg .regex text with
    | .error error => return .error (frontendFailure .regex error)
    | .ok tree => return .ok (.single (.source text tree.expr))
  | .pair kind left right => do
    match ← parseAt c p cfg .left left with
    | .error error => return .error (frontendFailure .left error)
    | .ok first =>
      match ← parseAt c p cfg .right right with
      | .error error => return .error (frontendFailure .right error)
      | .ok second => return .ok (.paired kind (.source left first.expr) (.source right second.expr))

theorem read_exact (p : TextPreparation.Image pg) (cfg : NativeConfig)
    (x : Request) : read c p cfg x = TextPreparation.read p cfg x := by
  cases x with
  | empty s =>
    rw [read,TextPreparation.read,parse_at_exact c p cfg .regex s]
    rfl
  | pair kind left right =>
    simp only [read,TextPreparation.read,parse_at_exact c p cfg .left left,
      parse_at_exact c p cfg .right right]
    rfl


/-- The plan may select the decoded call-site switch before a graph exists.
Both switches give the same original-text query or the same sided failure. -/
theorem planning (p : TextPreparation.Image pg) (parser : ClassEscape.Image pin.mir)
    (cfg : NativeConfig) (x : Request) (width : Observed.InRange x) :
    read c p cfg x = ClassEscape.read parser cfg x := by
  rw [read_exact c p cfg x,TextPreparation.read_exact p cfg x width]
  cases x with
  | empty text =>
    rw [ClassEscape.read,ClassEscape.parse_exact parser cfg text width,
      TextPreparation.readSource]
    cases Parse.run cfg text <;> rfl
  | pair kind left right =>
    rw [ClassEscape.read,ClassEscape.parse_exact parser cfg left width.1,
      ClassEscape.parse_exact parser cfg right width.2,TextPreparation.readSource]
    unfold parsePair
    cases Parse.run cfg left <;> cases Parse.run cfg right <;> rfl

theorem left_failure (p : TextPreparation.Image pg) (cfg : NativeConfig) (kind)
    (left right : String) (width : left.utf8ByteSize < 2^64) {e : FrontendError}
    (bad : Parse.run cfg left = .error e) :
    read c p cfg (.pair kind left right) = some (.error (frontendFailure .left e)) := by
  rw [read,parse_at_exact c p cfg .left left,TextPreparation.parse_at_exact _ _ _ _ width,bad]
  rfl

theorem right_failure (p : TextPreparation.Image pg) (cfg : NativeConfig) (kind)
    (left right : String) (w : left.utf8ByteSize < 2^64) (v : right.utf8ByteSize < 2^64)
    {tree : Parsed} {e : FrontendError}
    (good : Parse.run cfg left = .ok tree) (bad : Parse.run cfg right = .error e) :
    read c p cfg (.pair kind left right) = some (.error (frontendFailure .right e)) := by
  rw [read,parse_at_exact c p cfg .left left,TextPreparation.parse_at_exact _ _ _ _ w,good,
    parse_at_exact c p cfg .right right,TextPreparation.parse_at_exact _ _ _ _ v,bad]
  rfl

end RegexRel.SourceRelation.Checked.NestedOperands
