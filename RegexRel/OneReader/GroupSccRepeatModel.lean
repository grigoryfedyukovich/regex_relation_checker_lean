import RegexRel.OneReader.GroupSccRepeatSuccess
import RegexRel.OneReader.GroupSccRepeatSuffix
import RegexRel.OneReader.GroupSccRepeatBrace

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open RegexSourceLanguage (Policy)
open RustAstAdapter (Expr)
set_option maxRecDepth 14000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

/-- Span joining in the real compiled tail agrees with the model's direct
body-start/quantifier-end span whenever the consumed ranges are ordered. -/
theorem repeatOut_ordered (kind : Val) (lo hi low off stop : Nat) (high : Option Nat)
    (before : lo ≤ off) (ends : hi ≤ stop) :
    repeatOut kind lo hi low high off stop =
      expr (.node "Repeat" [.node "Box" [expr kind lo hi],.nat low,option (high.map Val.nat)]) lo stop := by
  simp [repeatOut,Nat.min_eq_left before,Nat.max_eq_right ends]

theorem repeatSuffix_model (input : String) (pos off : Nat) (bad : BadRepeatSuffix)
    (read : peek input pos = some ⟨off,bad.character⟩) :
    (ParserSites.suffixAt input pos).map (fun f => Brace.rawError f.report) = some (bad.error off) := by
  obtain ⟨_,_,first,last,_⟩ := bump_success input pos ⟨off,bad.character⟩ read
  change off = currentOffset input pos at first
  change currentOffset input (pos+1) = off+bad.character.utf8Size at last
  cases bad <;> simp [ParserSites.suffixAt,RustParserRecursive.nextChar,read,BadRepeatSuffix.character,
    BadRepeatSuffix.error,Brace.rawError,ParserSites.bad,ParserSites.decline,MatchCLI.place,sourceSpan,
    suffixError,repeatedError,suffixMessage,repeatedMessage,suffixHint,MatchCLI.hint,first.symm,last,
    show ('?' : Char).utf8Size = 1 from rfl,show ('+' : Char).utf8Size = 1 from rfl,
    show ('*' : Char).utf8Size = 1 from rfl,show ('{' : Char).utf8Size = 1 from rfl] <;> rfl

end RegexRel.OneReader.ParserGroup
