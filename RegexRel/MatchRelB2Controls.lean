module

public import RegexRel.MatchRelB2Language

@[expose] public section
namespace RegexRel.MatchRelB2.Controls

open RegexSourceLanguage (Policy PatternLanguage Diagnostic ErrorCategory)
open RustAstAdapter (Expr Span)
open RustParserAnchors (eraseAnchors)

def ascii : Policy := ⟨.ascii, false, 2, 255⟩
def unicode : Policy := ⟨.unicode, false, 2, 255⟩

def literalAt (c : Char) (start stop : Nat) : Expr :=
  .literal (RustDebugChar.ofChar c) ⟨start, stop⟩

def emptyText : Expr := .empty ⟨0, 0⟩

def emptyBranches : Expr :=
  .alt [.empty ⟨0, 0⟩, literalAt 'a' 1 2, .empty ⟨3, 3⟩] ⟨0, 3⟩

def anchors : Expr :=
  .concat [.anchorStart ⟨0, 1⟩, literalAt 'a' 1 2, .anchorEnd ⟨2, 3⟩] ⟨0, 3⟩

def counted : Expr := .repeat (literalAt 'a' 0 1) 2 (some 2) ⟨0, 4⟩

def multibyte : Expr := .concat [literalAt 'é' 0 2, literalAt '\n' 2 4] ⟨0, 4⟩

def observedShape (policy : Policy) (pattern : String) (shape : Expr) : Bool :=
  match ParserSites.parse policy pattern with
  | .error _ => false
  | .ok parsed => parsed.expr.eqExpr shape && decide (parsed.next = pattern.length)

private theorem observed_denote (policy : Policy) (pattern : String) (shape : Expr)
    (positive : 1 ≤ policy.wordMax) (fits : policy.maxRepeat ≤ policy.wordMax)
    (observed : observedShape policy pattern shape = true) :
    PatternLanguage policy pattern.toList = (eraseAnchors shape).denote := by
  unfold observedShape at observed
  cases decision : ParserSites.parse policy pattern with
  | error error => simp [decision] at observed
  | ok tree =>
    obtain ⟨exactShape, _⟩ := by simpa only [decision, Bool.and_eq_true, decide_eq_true_eq] using observed
    obtain rfl := (Expr.eqExpr_eq_true_iff tree.expr shape).mp exactShape
    have language := MatchRelB2.parsed_language ⟨policy, pattern, "", 1, 1⟩ positive fits
    change (match ParserSites.parse policy pattern with
      | .error fault => _
      | .ok result => _) at language
    rw [decision] at language
    exact language.2.2.2.2.2.symm

theorem t04_accepted_denotations :
    PatternLanguage ascii "".toList = (eraseAnchors emptyText).denote ∧
      PatternLanguage ascii "|a|".toList = (eraseAnchors emptyBranches).denote ∧
      PatternLanguage ascii "^a$".toList = (eraseAnchors anchors).denote ∧
      PatternLanguage ascii "a{2}".toList = (eraseAnchors counted).denote ∧
      PatternLanguage unicode "é\\n".toList = (eraseAnchors multibyte).denote := by
  refine ⟨observed_denote _ _ _ ?_ ?_ ?_, observed_denote _ _ _ ?_ ?_ ?_,
    observed_denote _ _ _ ?_ ?_ ?_, observed_denote _ _ _ ?_ ?_ ?_, observed_denote _ _ _ ?_ ?_ ?_⟩ <;>
    (first | decide +kernel | cbv)

def diagnosticOf (policy : Policy) (pattern : String) :
    Option (Diagnostic × Span × ErrorCategory) :=
  match ParserSites.parse policy pattern with
  | .error fault => some (fault.raw.reason, fault.raw.span, MatchCLI.severity fault.report)
  | .ok _ => none

set_option maxRecDepth 4096 in
theorem t04_rejected_spans :
    diagnosticOf ascii "a{3}" = some (.repeatLimit, ⟨1, 4⟩, .unsupported) ∧
      diagnosticOf unicode "\\é" = some (.unknownEscape, ⟨0, 3⟩, .unsupported) ∧
      diagnosticOf ascii "[z-a]" = some (.reversedRange, ⟨1, 4⟩, .syntax) ∧
      diagnosticOf unicode "[é" = some (.unterminatedClass, ⟨0, 3⟩, .syntax) ∧
      diagnosticOf ascii "a(^b)" = some (.anchorPosition, ⟨2, 3⟩, .unsupported) := by
  cbv

end RegexRel.MatchRelB2.Controls
