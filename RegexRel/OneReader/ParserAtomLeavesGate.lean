import RegexRel.OneReader.ParserAtomLeavesCore

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
def readyCheck (img : Array String) : Bool :=
  leafCheck img && LinkedBodies.check img && Leaves.Id.spanNew.capture.check img &&
  Leaves.Id.exprNew.capture.check img && EscapeLiteralCode.atomEofCheck img &&
  Decimal.errorsCheck img && EscapeLiteral.literalGate img && EscapeLiteral.escapeGate img &&
  EscapeLiteral.Adjacent.anyGate img && fullCheck img && FrontendErrors.newCheck img &&
  FrontendErrors.syntaxCheck img

theorem ready_of_check {img : Array String} (g : readyCheck img = true) : LeafReady img := by
  simp only [readyCheck,Bool.and_eq_true] at g
  exact ⟨g.1.1.1.1.1.1.1.1.1.1.1,g.1.1.1.1.1.1.1.1.1.1.2,
    g.1.1.1.1.1.1.1.1.1.2,g.1.1.1.1.1.1.1.1.2,g.1.1.1.1.1.1.1.2,g.1.1.1.1.1.1.2,
    g.1.1.1.1.1.2,g.1.1.1.1.2,g.1.1.1.2,g.1.1.2,g.1.2,g.2⟩

end RegexRel.OneReader.ParserAtomLeaves
