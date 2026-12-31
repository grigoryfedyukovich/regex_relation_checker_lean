import RegexRel.OneReader.GroupSccNextAnchorProject
import RegexRel.OneReader.AnchorOuterModel

namespace RegexRel.OneReader.ParserOuter
open RustAstAdapter (Expr)
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem runAnchorValue_exact {img : Array String} (outerOK : AnchorReader.validateCheck img = true)
    (innerOK : AnchorReader.nestedCheck img = true)
    (newOK : FrontendErrors.newCheck img = true)
    (unsupportedOK : FrontendErrors.unsupportedCheck img = true) (x : Expr)
    (width : AnchorReader.topWidth x) :
    runAnchorValue img (sizeOf x) (10*sizeOf x+11) (sizeOf x) (ParserGroup.modelValue x) =
      some (AnchorReader.readResult (RustParserAnchors.validateAnchors x)) := by
  have h := AnchorReader.outer_exact outerOK innerOK newOK unsupportedOK x (10*sizeOf x+11) (sizeOf x) le_rfl le_rfl width
  simpa [runAnchorValue,projectAnchor_model x (sizeOf x) le_rfl,AnchorReader.runOuter,outerOK] using h

end RegexRel.OneReader.ParserOuter
