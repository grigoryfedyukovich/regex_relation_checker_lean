module

public import RegexRel.SourceMatch.Trust.ErrorBlocks
public import RegexRel.SourceMatch.Trust.SyntaxHints
public import RegexRel.SourceMatch.Parse

/-! The grammar returns a diagnostic payload before the parser's public
default-hint callback. Decode the two error constructors, the six explicit
hint calls and that callback from the same MIR image. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.FaultReturn

open MatchRelA4Unsupported (FrontendError rejectionError)
open MatchRelB2MirCaptured (captured)
open MatchRelB2MirEndpoint (Address fullAlt)
open MatchRelB2MirParse (initialHint)
open MatchRelB2MirWire (nativeError)
open MatchRelG3Lift (publicError)
open ParserSites (Fault Result)
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed)

structure Image (mir : String) where
  errors : ErrorBlocks.Program
  errorDecoded : ErrorBlocks.decode mir = some errors
  hints : SyntaxHints.Image mir
  parser : Parser.Program
  parserDecoded : Parser.decode mir = some parser

def load (mir : String) : Option (Image mir) :=
  match errors : ErrorBlocks.decode mir, parser : Parser.decode mir with
  | some errorCode, some parserCode => do
    let hints ← SyntaxHints.decode mir
    return ⟨errorCode, errors, hints, parserCode, parser⟩
  | _, _ => none

/-- The advice variant is the source-level classification of the explicit
hint call site. General advice reaches the common callback without a hint. -/
def hintSite : MatchCLI.Rejection → Option SyntaxHints.Site
  | .invalid e =>
    match e.advice with
    | .general => none
    | .lower => some .lower
    | .overflow => some .overflow
  | .declined e =>
    match e.tip with
    | .general => none
    | .group => some .group
    | .suffix => some .suffix
    | .escape => some .escape
    | .unicode => some .unicode

theorem hint_site_exact (f : Fault) :
    (hintSite f.report).map SyntaxHints.Site.hint = initialHint f := by
  cases f with
  | mk _ report =>
    cases report with
    | invalid err =>
      cases err with
      | mk _ _ advice => cases advice <;> rfl
    | declined err =>
      cases err with
      | mk _ _ tip => cases tip <;> rfl

/-- Dispatch on the rejection variant to the appropriate constructor. Its
input location is the reported location, which can differ from the parser's
semantic cursor span. The constructor begins with an absent hint. -/
def construct {mir : String} (image : Image mir) : MatchCLI.Rejection → Option FrontendError
  | .invalid e =>
    (ErrorBlocks.run image.errors some .syntax e.message ⟨e.loc.start,e.loc.stop⟩).map
      (fun result => publicError result.error)
  | .declined e =>
    (ErrorBlocks.run image.errors some .unsupported e.message ⟨e.loc.start,e.loc.stop⟩).map
      (fun result => publicError result.error)

def attach {mir : String} (image : Image mir) (site : Option SyntaxHints.Site)
    (error : FrontendError) : Option FrontendError :=
  match site with
  | none => some error
  | some site => (SyntaxHints.run image.hints site error).map SyntaxHints.Trace.output

def beforeDefault {mir : String} (image : Image mir) (fault : Fault) : Option FrontendError := do
  let error ← construct image fault.report
  attach image (hintSite fault.report) error

def run {mir : String} (image : Image mir) (fault : Fault) : Option FrontendError := do
  let error ← beforeDefault image fault
  Parser.defaulted image.parser error

theorem construct_exact {mir : String} (image : Image mir) (f : Fault) :
    construct image f.report = some {publicError (nativeError f) with hint := none} := by
  cases report : f.report <;>
    simp [construct, report, ErrorBlocks.run_exact image.errorDecoded, nativeError,
      MatchRelB2MirParse.Error.ofFault, MatchCLI.locationOf, MatchCLI.severity, MatchCLI.messageOf,
      publicError]

theorem attach_exact {mir : String} (image : Image mir) (site : Option SyntaxHints.Site)
    (error : FrontendError) (absent : error.hint = none) :
    attach image site error = some {error with hint := site.map SyntaxHints.Site.hint} := by
  cases site with
  | none => cases error; cases absent; rfl
  | some site => rw [attach, SyntaxHints.run_exact]; rfl

theorem before_default_exact {mir : String} (image : Image mir) (f : Fault) :
    beforeDefault image f = some (publicError (nativeError f)) := by
  rw [beforeDefault, construct_exact]
  change attach image (hintSite f.report) {publicError (nativeError f) with hint := none} = _
  rw [attach_exact image _ _ rfl, hint_site_exact]
  rfl

theorem run_exact {mir : String} (image : Image mir) (f : Fault) :
    run image f = some (publicError (captured.withDefaultHint (nativeError f))) := by
  rw [run, before_default_exact]
  change Parser.defaulted image.parser (publicError (nativeError f)) = _
  rw [Parser.decode_exact image.parserDecoded, Parser.default_error_exact]

theorem public_exact {mir : String} (image : Image mir) (f : Fault) :
    run image f = some (rejectionError f.report) :=
  (run_exact image f).trans (congrArg some (Parse.diagnostic_exact f))

/-- Feed the diagnostic constructed from the recursive result back into the
decoded outer parser. The cursor, complete-input check and anchor traversal
remain the same as in the existing parser entry. -/
def parse {mir : String} (image : Image mir) (address : Address) (policy : Policy)
    (input : String) : Option (Except FrontendError Parsed) := do
  let state := Parser.Cursor.init image.parser.cursor input
  let fuel := 6 * (state.input.toList.length + 1)
  let result : Option (Except FrontendError (Parsed × Nat)) :=
    match (Parser.Alternation.layer image.parser.alternation address policy
        state.input fuel).alt state.pos with
    | .ok tree => some (.ok (tree, tree.next))
    | .error fault => (beforeDefault image fault).map Except.error
  let outcome ← result
  Parser.run image.parser (fun _ => outcome) Parser.anchorsCall input

theorem parse_parser_exact {mir : String} (image : Image mir) (address : Address) (policy : Policy)
    (input : String) :
    parse image address policy input = Parser.runText mir address policy input := by
  let state := Parser.Cursor.init image.parser.cursor input
  let fuel := 6 * (state.input.toList.length + 1)
  have parseCall (outcome : Except FrontendError (Parsed × Nat))
      (h : Parser.recursiveWith image.parser.alternation address policy state = outcome) :
      Parser.run image.parser
        (Parser.recursiveWith image.parser.alternation address policy) Parser.anchorsCall input =
      Parser.run image.parser (fun _ => outcome) Parser.anchorsCall input := by
    change Parser.recursiveWith image.parser.alternation address policy
      (Parser.Cursor.init image.parser.cursor input) = outcome at h
    simp only [Parser.run, Parser.inner, h]
  unfold parse Parser.runText
  rw [image.parserDecoded]
  change ((match (Parser.Alternation.layer image.parser.alternation address policy
        state.input fuel).alt state.pos with
      | .ok tree => some (.ok (tree, tree.next))
      | .error fault => (beforeDefault image fault).map Except.error) >>= fun out =>
    Parser.run image.parser (fun _ => out) Parser.anchorsCall input) =
    Parser.run image.parser
      (Parser.recursiveWith image.parser.alternation address policy) Parser.anchorsCall input
  cases grammar : (Parser.Alternation.layer image.parser.alternation address policy
      state.input fuel).alt state.pos with
  | ok tree =>
    have result : Parser.recursiveWith image.parser.alternation address policy state =
        .ok (tree, tree.next) := by
      simp only [Parser.recursiveWith, fuel, grammar]
    rw [parseCall _ result]
    rfl
  | error fault =>
    have result : Parser.recursiveWith image.parser.alternation address policy state =
        .error (publicError (nativeError fault)) := by
      simp only [Parser.recursiveWith, fuel, grammar]
    rw [parseCall _ result]
    simp only [before_default_exact, Option.map_some]; rfl

theorem parse_exact {mir : String} (image : Image mir) (address : Address) (policy : Policy)
    (input : String) (size : input.utf8ByteSize < 2 ^ 64) :
    parse image address policy input = some ((ParserSites.parse policy input).mapError
      (fun fault => rejectionError fault.report)) :=
  (parse_parser_exact image address policy input).trans
    (Parser.run_public_exact image.parserDecoded address policy input size)

end RegexRel.SourceMatch.Trust.FaultReturn
