module

public import RegexRel.ParserSites

@[expose] public section
namespace RegexRel.MatchRelB2

open MatchCLI (Request)
open RustParserRecursive (Parsed)
open RegexSourceLanguage (PatternLanguage)

/-- The configured parser consumes the complete original pattern in scalar
    units while every recorded AST span is bounded in UTF-8 bytes. -/
theorem full_parse (request : Request) (parsed : Parsed)
    (wordPositive : 1 ≤ request.policy.wordMax)
    (repeatFits : request.policy.maxRepeat ≤ request.policy.wordMax)
    (accepted : ParserSites.parse request.policy request.pattern = .ok parsed) :
    parsed.next = request.pattern.length ∧
      RustParserSound.AllSpans request.pattern parsed.expr ∧
      RustNfaCompile.SourceAdmissible request.policy.wordMax parsed.expr ∧
      parsed.expr.denote = PatternLanguage request.policy request.pattern.toList := by
  simpa only [String.length_toList] using
    ParserSites.sound request.policy request.pattern parsed wordPositive repeatFits accepted

end RegexRel.MatchRelB2
