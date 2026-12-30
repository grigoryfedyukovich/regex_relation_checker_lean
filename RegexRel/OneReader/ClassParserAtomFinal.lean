import RegexRel.OneReader.ClassParserAtomExact
import RegexRel.OneReader.EscapeLiteralEscapeModel

/-! The final gate theorems use only captured-body checks and finite
machine-word bounds. The escape child is proved by its independently
executed pinned body, never assumed as a first-party result. -/
namespace RegexRel.OneReader.ClassParser
open RustParserStream
open RegexSourceLanguage (Policy)
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

theorem escapeBridge_exact {img : Array String} (gate : EscapeLiteral.escapeGate img = true) :
    EscapeTotalBridge img := by
  intro mode fields input pos prior read len fits bytes
  have previous : peek input (pos+1-1) = some prior := by simpa using read
  have ran := EscapeLiteral.invokeEscape_exact gate mode input (pos+1) configRef fields true prior previous len fits bytes
  have outputEq : EscapeLiteral.escapeSpec mode true input (pos+1) = escapeAt mode input pos := by
    unfold EscapeLiteral.escapeSpec escapeAt
    rw [show pos+1-1=pos by omega,show pos+1+1=pos+2 by omega]
    cases peek input (pos+1) <;> rfl
  rw [outputEq] at ran
  exact ran


def atomOnlyCheck (img : Array String) : Bool :=
  atomCheck img && LinkedBodies.check img && Leaves.Id.spanNew.capture.check img &&
  EscapeLiteral.literalGate img && EscapeLiteral.classLiteralGate img &&
  EscapeLiteral.escapeGate img && EscapeLiteralCode.classEofCheck img && Decimal.errorsCheck img

theorem atomOnly_ready {img : Array String} (g : atomOnlyCheck img = true) :
    AtomReadyGate img ∧ EscapeLiteral.escapeGate img = true ∧
    EscapeLiteralCode.classEofCheck img = true ∧ Decimal.errorsCheck img = true := by
  simp only [atomOnlyCheck,Bool.and_eq_true] at g
  obtain ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,h⟩,i⟩ := g
  exact ⟨⟨a,b,c,d,e⟩,f,h,i⟩

/-- Complete checked body of parse_class_atom, including the exact cursor
and all diagnostic paths. No first-party execution premise. -/
theorem atom_body_exact {img : Array String} (gate : atomOnlyCheck img = true)
    (mode : Alphabet) (fields : List Val) (input : String) (pos start : Nat) (seen : Bool)
    (len : (charIndices input).length < 2^64) (fits : pos+1 < 2^64) (bytes : input.utf8ByteSize < 2^64) :
    checkedAtom img (ownerValue input pos) (cfgValue mode fields) start seen = some (atomSpec mode input pos start seen) := by
  obtain ⟨ready,esc,eof,errors⟩ := atomOnly_ready gate
  exact atomExact ready (escapeBridge_exact esc) eof errors mode fields input pos start seen len fits bytes

/-- Successful atom parsing uses exactly the inherited source-model result
with its independently computed span and scalar cursor. -/
theorem atom_model_linked {img : Array String} (gate : atomOnlyCheck img = true)
    (p : Policy) (fields : List Val) (input : String) (pos classStart : Nat) (seen : Bool)
    (len : (charIndices input).length < 2^64) (fits : pos+1 < 2^64) (bytes : input.utf8ByteSize < 2^64)
    (leaf : RustParserLeaves.ReadLeaf) (parsed : RustParserLeaves.parseClassAtom p (!seen) input classStart pos = .ok leaf) :
    checkedAtom img (ownerValue input pos) (cfgValue p.alphabet fields) (currentOffset input classStart) seen =
      some (encodedLeaf p leaf,ownerValue input leaf.next) := by
  obtain ⟨ready,esc,_,_⟩ := atomOnly_ready gate
  exact linkedLeaf ready (total_to_success (escapeBridge_exact esc))
    p fields input pos classStart seen len fits bytes leaf parsed

end RegexRel.OneReader.ClassParser
