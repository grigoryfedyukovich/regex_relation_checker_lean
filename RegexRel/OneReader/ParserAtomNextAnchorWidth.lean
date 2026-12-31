import RegexRel.OneReader.ParserAtomNextAstWidth
import RegexRel.OneReader.AnchorOuterModel

namespace RegexRel.OneReader.ParserGroup
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed)

/-- The anchor validator's previously explicit machine-word vector-index
domain condition is a theorem for every successful source-parser ALT,
not an additional release assumption. -/
theorem layerAlt_topWidth (p : Policy) (input : String) (fuel pos : Nat)
    (inside : pos ≤ input.toList.length) (scalarFits : input.toList.length < 2^64)
    (x : Parsed) (parsed : (ParserSites.layer p input fuel).alt pos = .ok x) :
    AnchorReader.topWidth x.expr := by
  have width := layerAltRootWidth p input fuel pos inside x parsed
  cases x with
  | mk expression next =>
    cases expression <;> simp [AnchorReader.topWidth,rootConcatWidth,AnchorReader.word] at width ⊢
    omega

end RegexRel.OneReader.ParserGroup
