module

public import RegexRel.SourceMatch.Trust.FrameMatch
public import RegexRel.SourceRelation.Checked.SharedFrontend

/-! Evaluate the left (or unary) request before any right request. Every
attempted parse projects its own checked frame receipt into the decoded
call-site switch. An unavailable receipt cannot select a fallback parser. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.SidedFrames

open SourceMatch SourceMatch.Trust
open RelationModel (Request)
open RegexScalarCodec (QueryInput)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError)
open RustParserRecursive (Parsed)
open RecursiveFrames (Family)

set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

variable {pin : Canonical.Capture} {pg : CommandTrace.Program pin}

def Admits : Request → Prop
  | .empty s => Family s
  | .pair _ a b => Family a ∧ Family b

theorem common_image (c : FrameMatch.Certificate pin.files.builtin.publicFiles) :
    PublicMatchExecution.ImageText c.base.base.charset = pin.mir := by
  have same := (ForwardMatch.route c.base).base.shared.outer.core.exec.base.report.captured
  rw [pin.same,String.fromUTF8?,dite_eq_left (show pin.mir.toUTF8.IsValidUTF8 from pin.mir.isValidUTF8)] at same
  exact (Option.some.inj same).symm

def parse {files : PublicPin.Files} (c : FrameMatch.Certificate files) (cfg : NativeConfig)
    (text : String) : Option (Except FrontendError Parsed) :=
  ((RecursiveFrames.entry c.exits (FrameMatch.image c) c.base.hint cfg text).map
    FrameMatch.project).map (ParserCleanup.Result.output ∘ RecursiveCleanup.ParsedRun.result)

theorem parse_exact {files : PublicPin.Files} (c : FrameMatch.Certificate files) (cfg : NativeConfig)
    (text : String) (width : text.utf8ByteSize < 2^64) (fam : Family text) :
    parse c cfg text = some (Parse.run cfg text) := by
  erw [parse,FrameMatch.parser_exact c cfg text width fam,HintOwnership.parse_exact,
    PublicMatchExecution.parse_exact c.base.base.recursiveChecked c.base.base.parserChecked,
    CharsetMatch.parse_exact _ cfg text width]

variable (c : FrameMatch.Certificate pin.files.builtin.publicFiles)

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


theorem parse_at_exact (p : TextPreparation.Image pg) (cfg : NativeConfig) (side : Side)
    (text : String) (width : text.utf8ByteSize < 2^64) (fam : Family text) :
    parseAt c p cfg side text = TextPreparation.parseAt p cfg side text := by
  simp only [parseAt,TextPreparation.parseAt,parse_exact c cfg text width fam,
    ClassCompilation.parse_exact p.grammar cfg text width]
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
    (x : Request) (width : Observed.InRange x) (fam : Admits x) :
    read c p cfg x = TextPreparation.read p cfg x := by
  cases x with
  | empty s =>
    rw [read,TextPreparation.read,parse_at_exact c p cfg .regex s width fam]
    rfl
  | pair kind left right =>
    simp only [read,TextPreparation.read,parse_at_exact c p cfg .left left width.1 fam.1,
      parse_at_exact c p cfg .right right width.2 fam.2]
    rfl

/-- An actual left syntax failure prevents even an out-of-scope right
operand from being evaluated. No bound on the latter is required. -/
theorem left_failure (p : TextPreparation.Image pg) (cfg : NativeConfig) (kind)
    (left right : String) (width : left.utf8ByteSize < 2^64)
    (cs : List Char) (text : left.toList = cs ++ ['{','2'])
    (live : cs ≠ []) (low : RecursiveFrames.Lower cs) :
    read c p cfg (.pair kind left right) =
      some (.error (frontendFailure .left (RecursiveFrames.diagnostic left))) := by
  have fam : Family left := ⟨cs,true,text,live,low⟩
  have bad := parse_exact c cfg left width fam
  rw [parse,RecursiveFrames.failure c.decoded (FrameMatch.image c) c.base.hint cfg left width
    cs text live low] at bad
  rw [read,parse_at_exact c p cfg .left left width fam,
    TextPreparation.parse_at_exact p cfg .left left width,← bad]
  rfl

end RegexRel.SourceRelation.Checked.SidedFrames
