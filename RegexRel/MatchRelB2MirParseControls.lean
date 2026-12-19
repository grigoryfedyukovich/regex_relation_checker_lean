module

public import RegexRel.MatchRelB2MirParseRefine

@[expose] public section
namespace RegexRel.MatchRelB2MirParseRefine

open MatchRelB2MirParse MatchRelB2MirCaptured
open RustAstAdapter (Expr Span)

def ascii : RegexSourceLanguage.Policy := ⟨.ascii, false, 16, 2^64 - 1⟩
def unicode : RegexSourceLanguage.Policy := { ascii with alphabet := .unicode }

def errorHint : Except Error Expr → Option String
  | .ok _ => none
  | .error error => error.hint

def errorKind : Except Error Expr → Option RegexSourceLanguage.ErrorCategory
  | .ok _ => none
  | .error error => some error.kind

def errorSpan : Except Error Expr → Option Span
  | .ok _ => none
  | .error error => some error.span

def rootEmpty : Except Error Expr → Bool
  | .ok (.empty _) => true
  | _ => false

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem parser_image_controls :
    (captured.run parserSitesAlt ascii "^a$").isOk = true ∧
    errorKind (startShifted.run parserSitesAlt ascii "^a$") = some .unsupported ∧
    errorKind (finishShifted.run parserSitesAlt ascii "^a$") = some .unsupported ∧
    errorKind (captured.run parserSitesAlt unicode "é)") = some .syntax ∧
    errorSpan (captured.run parserSitesAlt unicode "é)") = some ⟨2, 3⟩ ∧
    errorKind (captured.run parserSitesAlt ascii "é") = some .unsupported ∧
    (captured.run parserSitesAlt unicode "é").isOk = true ∧
    rootEmpty (captured.run parserSitesAlt ascii "a") = false ∧
    rootEmpty (cursorShifted.run parserSitesAlt ascii "a") = true ∧
    errorHint (hintChanged.run parserSitesAlt ascii "*") = some "different source hint" ∧
    errorHint (hintChanged.run parserSitesAlt ascii "a*?") =
      some "remove the suffix; language relations ignore backtracking preference" := by
  cbv


end RegexRel.MatchRelB2MirParseRefine
