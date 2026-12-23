module

public import RegexRel.SourceMatch.Trust.RecursiveFrames

/-! The outer trailing-input and anchor continuations invoke the checked
error constructor with the scalar or AST span selected by the caller.
The inner release program consumes that raw error before the separate
default-hint operation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.LeafRootDiagnostics

open MatchRelA4Unsupported (FrontendError)
open MatchRelB2MirCaptured (captured)
open MatchRelG3Lift (publicError)
open ParserFrames (Image)
open ParserReleases (Program)
open RegexSourceLanguage (ErrorCategory)
open RustAstAdapter (Span)
open RustParserRecursive (Parsed)
open RustParserStream (Entry)

variable {mir : String}

def construct (im : FaultReturn.Image mir) (kind : ErrorCategory) (message : String)
    (span : Span) : Option FrontendError :=
  (ErrorBlocks.run im.errors some kind message span).map (fun output => publicError output.error)

theorem construct_exact (im : FaultReturn.Image mir) (kind : ErrorCategory) (message : String)
    (span : Span) :
    construct im kind message span = some ⟨(match kind with
      | .syntax => .syntax | .unsupported => .unsupported), message, MatchCLI.place span, none⟩ := by
  rw [construct, ErrorBlocks.run_exact im.errorDecoded]
  cases kind <;> rfl

def trailing (im : FaultReturn.Image mir) (cur : CursorRoute.Image mir) (entry : Entry) :
    Option FrontendError := do
  let span ← CursorRoute.atomExtent cur.program entry
  construct im .syntax ("unexpected character " ++ MatchCLI.showChar entry.character) span

theorem trailing_exact (im : FaultReturn.Image mir) (cur : CursorRoute.Image mir) (entry : Entry) :
    trailing im cur entry = Parser.trailingError entry := by
  by_cases fits : entry.offset + entry.character.utf8Size < 18446744073709551616 <;>
    simp [trailing, cur.expected, CursorRoute.atomExtent, CursorRoute.canonical, CursorRoute.checked,
      guard, fits, Parser.trailingError, construct_exact, MatchCLI.place]

def anchors (im : FaultReturn.Image mir) (program : RecursiveParser.Anchors.Program) (tree : Parsed) :
    Option (Except FrontendError Unit) :=
  match RecursiveParser.Anchors.validate program tree.expr with
  | none => some (.ok ())
  | some err =>
    (construct im .unsupported (captured.anchorMessage err.kind) err.span).map Except.error

theorem anchors_exact (im : FaultReturn.Image mir) (program : RecursiveParser.Anchors.Program)
    (tree : Parsed) :
    anchors im program tree = some (RecursiveParser.Anchors.run program tree) := by
  unfold anchors RecursiveParser.Anchors.run
  cases RecursiveParser.Anchors.validate program tree.expr with
  | none => rfl
  | some err =>
    dsimp only
    rw [construct_exact]
    rfl

def finish (program : Program) (im : Image mir) (s : ClassRoute.Ready)
    (child : Except FrontendError Parsed) : Option (ParserCleanup.Result Parsed) := do
  let cur := im.base.charset.norm.classes.sh.esc.cls.cursor
  let parser := cur.lexical.parser.base
  match child with
  | .error e =>
    guard (Parser.branchTarget parser.parser.grammar "1" == some 6)
    RecursiveFrames.atExit program 6 [(3,.cursor s),(5,.broken e)]
  | .ok tree =>
    guard (Parser.branchTarget parser.parser.grammar "0" == some 5)
    let found ← CursorRoute.peek cur.program {s.state with pos := tree.next}
    match Parser.branchTarget parser.parser.trailing (if found.isSome then "1" else "0") with
    | some 8 =>
      let entry ← found
      let error ← trailing im.faults cur entry
      RecursiveFrames.atExit program 16 [(3,.cursor s),(4,.tree tree),(16,.error error)]
    | some 17 =>
      match ← anchors im.faults parser.boundary tree with
      | .ok () =>
        guard (Parser.branchTarget parser.parser.anchors "0" == some 20)
        RecursiveFrames.atExit program 20 [(3,.cursor s),(4,.tree tree)]
      | .error e =>
        guard (Parser.branchTarget parser.parser.anchors "1" == some 21)
        RecursiveFrames.atExit program 21 [(3,.cursor s),(4,.tree tree),(30,.broken e)]
    | _ => none

theorem finish_exact (program : Program) (im : Image mir) (s : ClassRoute.Ready)
    (child : Except FrontendError Parsed) :
    finish program im s child =
      RecursiveFrames.finish program im.base.charset.norm.classes.sh s child := by
  simp only [finish, RecursiveFrames.finish, trailing_exact, anchors_exact,
    Bind.bind, Option.bind_some]
  rfl

end RegexRel.SourceMatch.Trust.LeafRootDiagnostics
