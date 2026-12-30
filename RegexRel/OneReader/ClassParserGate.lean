import RegexRel.OneReader.ClassParserModelBase
import RegexRel.OneReader.ClassParserAtomExact

/-! A single executable conjunction binds every class/atom gate used in
the compositional proof. No oracle is introduced: the named hypotheses
are exactly the capture or lowering checks proved by this Boolean gate. -/
namespace RegexRel.OneReader.ClassParser

def classReadyCheck (img : Array String) : Bool :=
  classCheck img && LinkedBodies.check img && lookaheadCheck img &&
  Leaves.Id.spanNew.capture.check img && Leaves.Id.exprNew.capture.check img &&
  CharSets.checkEmpty img && Union.check img && FrontendErrors.newCheck img &&
  FrontendErrors.syntaxCheck img && FrontendErrors.unsupportedCheck img && spanJoinCheck img

theorem classReady_of_check {img} (gate : classReadyCheck img = true) : ClassReady img := by
  simp only [classReadyCheck,Bool.and_eq_true] at gate
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,h⟩,i⟩,j⟩,k⟩ := gate
  exact ⟨a,b,c,d,e,f,g,h,i,j,k⟩

def atomReadyCheck (img : Array String) : Bool :=
  atomCheck img && LinkedBodies.check img && Leaves.Id.spanNew.capture.check img &&
  EscapeLiteral.literalGate img && EscapeLiteral.classLiteralGate img

theorem atomReady_of_check {img} (gate : atomReadyCheck img = true) : AtomReadyGate img := by
  simp only [atomReadyCheck,Bool.and_eq_true] at gate
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := gate
  exact ⟨a,b,c,d,e⟩

def classModelCheck (img : Array String) : Bool :=
  classReadyCheck img && atomReadyCheck img && EscapeLiteralCode.fromIntervalCheck img &&
  EscapeLiteralCode.intervalNewCheck img && AlphabetUniverse.check img &&
  CharsetViews.check .complement img && CharsetViews.check .clipped img

theorem classModel_of_check {img} (gate : classModelCheck img = true) : ClassModelReady img := by
  simp only [classModelCheck,Bool.and_eq_true] at gate
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := gate
  exact ⟨classReady_of_check a,atomReady_of_check b,c,d,e,f,g⟩

def fullCheck (img : Array String) : Bool :=
  classModelCheck img && EscapeLiteral.escapeGate img && EscapeLiteralCode.classEofCheck img && Decimal.errorsCheck img

end RegexRel.OneReader.ClassParser
