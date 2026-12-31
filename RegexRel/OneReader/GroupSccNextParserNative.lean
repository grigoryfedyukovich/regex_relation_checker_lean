import RegexRel.OneReader.GroupSccNextParserRoute
import RegexRel.OneReader.ParserAtomNextPublicConfig

namespace RegexRel.OneReader.ParserOuter
open MatchRelG3RawNfa (NativeConfig)

theorem nativeParserCfg_public (cfg : NativeConfig) :
    nativeParserCfg cfg [] = BaseReport.configValue cfg.settings := by
  exact (ParserGroup.publicConfig_leafCfg cfg).symm

theorem nativeParserCfg_full (cfg : NativeConfig) :
    nativeParserCfg cfg [.int cfg.ciExit.toInt] = ParserGroup.fullParserConfig cfg := rfl

/-- A named Match-route interface with the same native config packet used
by the worker/report and with no free policy fields. -/
theorem checkedRankedPublic_match {img : Array String} (gate : parserPublicGate img = true)
    (cfg : NativeConfig) (input : String)
    (len : (RustParserStream.charIndices input).length < 2^64)
    (scalarFits : input.toList.length+2 < 2^64) (bytes : input.utf8ByteSize < 2^64) :
    ∃ budget, checkedRankedPublic img budget cfg input [] =
      some (publicParserValue (SourceMatch.Guarded.parse cfg input)) :=
  checkedRankedPublic_exact gate cfg input [] len scalarFits bytes

end RegexRel.OneReader.ParserOuter
