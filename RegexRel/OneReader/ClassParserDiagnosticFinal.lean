import RegexRel.OneReader.ClassParserGate
import RegexRel.OneReader.ClassParserAtomFinal
import RegexRel.OneReader.ClassParserLoopModel

/-! Full route result beyond success-only model linkage: all diagnostics
and successful parse results are obtained by executing the pinned compiled
body with no first-party result premise. -/
namespace RegexRel.OneReader.ClassParser
open RustParserStream

theorem class_body_exact {img : Array String} (gate : fullCheck img = true)
    (mode : Alphabet) (fields : List Val) (input : String) (start pos : Nat)
    (len : (charIndices input).length < 2^64) (scalarFits : input.toList.length+2 < 2^64)
    (bytes : input.utf8ByteSize < 2^64) (bounded : pos ≤ input.toList.length) :
    ∃ out stop clip fuel, classSpec mode input pos start = some (out,stop) ∧
      ∀ extra, checkedClass img clip (fuel+extra) (ownerValue input pos) (cfgValue mode fields) start =
        some (out,ownerValue input stop) := by
  simp only [fullCheck,Bool.and_eq_true] at gate
  obtain ⟨⟨⟨cls,esc⟩,eof⟩,errors⟩ := gate
  exact classSpec_exact (classModel_of_check cls) (escapeBridge_exact esc) eof errors
    mode fields input start pos len scalarFits bytes bounded

end RegexRel.OneReader.ClassParser
