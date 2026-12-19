module

public import RegexRel.RustParserRecursive
public import RegexRel.RustPublicParsedMatch

@[expose] public section
namespace RegexRel.MatchRelB2

open RegexSourceLanguage (Policy acceptsChar)
open RustParserStream (Entry peek sourceSpan)
open RustPublicParsedMatch (sourceWord)

/-- Literal admission tests precisely the Unicode scalar decoded at the
    current pattern cursor. A rejection carries the whole character's byte span. -/
theorem literal_from_source (policy : Policy) (pattern : String) (cursor : Nat)
    (entry : Entry) (read : peek pattern cursor = some entry) :
    let value := RustDebugChar.ofChar entry.character
    let span := sourceSpan pattern cursor (cursor + 1)
    (sourceWord pattern)[cursor]? = some value ∧
      span.stop = span.start + entry.character.utf8Size ∧
      (policy.alphabet.admits value = true →
        RustParserLeaves.literal policy entry.character span (cursor + 1) =
          .ok ⟨.literal entry.character, span, cursor + 1⟩) ∧
      (policy.alphabet.admits value = false →
        RustParserLeaves.literal policy entry.character span (cursor + 1) = .error ⟨.nonAlphabetLiteral, span⟩) := by
  have width := RustParserStream.bump_success pattern cursor entry read
  have exactChar := congrArg (Option.map Entry.character) read
  rw [RustParserStream.peek_exact] at exactChar
  have nth : pattern.toList[cursor]? = some entry.character := by simpa using exactChar
  refine ⟨by simp [sourceWord, nth], ?_, (RustParserLeaves.literal_contract ..).1,
    (RustParserLeaves.literal_contract ..).2⟩
  change RustParserStream.currentOffset pattern (cursor + 1) =
    RustParserStream.currentOffset pattern cursor + entry.character.utf8Size
  rw [← width.2.2.1]
  exact width.2.2.2.1

end RegexRel.MatchRelB2
