import RegexRel.OneReader.GroupSccNextParserNative
import RegexRel.OneReader.ParserAtomNextPublicScope

namespace RegexRel.OneReader.ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open SourceMatch

/-- The exact existing certified request scope supplies every machine
bound for the full public parser; no extra length or AST-size premise. -/
theorem checkedRankedPublic_scoped {img : Array String} (gate : parserPublicGate img = true)
    (cfg : NativeConfig) (texts : List String) (scope : Scope.Canonical cfg texts)
    (input : String) (member : input ∈ texts) :
    ∃ budget, checkedRankedPublic img budget cfg input [] =
      some (publicParserValue (Guarded.parse cfg input)) := by
  obtain ⟨indices,scalar,bytes⟩ := ParserGroup.nativeParserScopeFits cfg texts scope input member
  exact checkedRankedPublic_match gate cfg input indices scalar bytes

end RegexRel.OneReader.ParserOuter
