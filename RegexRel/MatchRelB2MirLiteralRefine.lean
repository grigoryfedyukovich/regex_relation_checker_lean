module

public import RegexRel.MatchRelB2MirLiteralCaptured
public import RegexRel.MatchRelB2MirParseControls

@[expose] public section
namespace RegexRel.MatchRelB2MirLiteralRefine

open MatchRelB2MirLiteral MatchRelB2MirLiteralCaptured
open RegexSourceLanguage (Policy)
open RustAstAdapter (Expr Span)
open MatchRelB2MirParse (Error)

/-- The successful leaf retains its scalar and receives the very same source
    span. An ASCII exclusion uses the exact rendered diagnostic and hint. -/
theorem captured_policy_literal (p : Policy) (c : Char) (span : Span) :
    captured.run p c span =
      if RegexSourceLanguage.acceptsChar p c then .ok (.literal (RustDebugChar.ofChar c) span)
      else .error (MatchRelB2MirParseRefine.detailedError
        ⟨⟨.nonAlphabetLiteral, span⟩, ParserSites.lexical .nonAlphabetLiteral span c⟩) := by
  rw [captured_literal, LiteralPlan.run, ← standard_accepts]
  cases h : standard.rejects p c <;> rfl

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem literal_mutations :
    (captured.run MatchRelB2MirParseRefine.ascii (Char.ofNat 127) ⟨0, 1⟩).isOk = true ∧
    (cutoffChanged.run MatchRelB2MirParseRefine.ascii (Char.ofNat 127) ⟨0, 1⟩).isOk = false ∧
    (captured.run MatchRelB2MirParseRefine.unicode 'é' ⟨0, 2⟩).isOk = true ∧
    (alphabetChanged.run MatchRelB2MirParseRefine.unicode 'é' ⟨0, 2⟩).isOk = false ∧
    MatchRelB2MirParseRefine.errorHint (hintChanged.run MatchRelB2MirParseRefine.ascii 'é' ⟨2, 4⟩) =
      some "use unicode mode" := by
  cbv


end RegexRel.MatchRelB2MirLiteralRefine
