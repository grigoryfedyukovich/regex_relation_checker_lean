import RegexRel.OneReader.ParserAtomLeavesGate
import RegexRel.OneReader.ParserAtomLeavesEOF

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open RustParserStream

/-- A whole checked atom invocation at EOF: actual diagnostic, unchanged
cursor, arbitrary scalar position within the pinned machine bounds. -/
theorem runLeafEofChecked {img : Array String} (gate : readyCheck img = true)
    (clipFuel classFuel : Nat) (input : String) (pos : Nat) (cfg : Val)
    (read : peek input pos = none) (len : (charIndices input).length < 2^64) (fit : pos < 2^64) :
    ∃ fuel, ∀ extra, runLeafAtom img clipFuel classFuel (fuel+extra) (ownerValue input pos) cfg =
      some (err (Decimal.syntaxValue "expected a regex atom" input.utf8ByteSize input.utf8ByteSize),ownerValue input pos) := by
  let g := ready_of_check gate
  obtain ⟨fuel,s,⟨out,owner⟩,ran⟩ := leafEof g clipFuel classFuel input pos cfg read len fit
  exact ⟨fuel,fun extra => by simp [runLeafAtom,g.body,ran extra,out,owner]⟩

end RegexRel.OneReader.ParserAtomLeaves
