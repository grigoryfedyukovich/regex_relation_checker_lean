import RegexRel.OneReader.RelationAlphabetBoundaryLoop
import RegexRel.OneReader.RelationAlphabetScalarModel

namespace RegexRel.OneReader.RelationAlphabet
open RelationAlphabetCapture RustIntervals
open RustAstAdapter (CheckedSet)
open RustNfaRepresentatives (sortedBoundaries)
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

/-- The actual collection is the preexisting search expander's scalar list,
with exact Unicode conversion. No representative alphabet is a premise. -/
theorem representative_model {img : Array String} (gate : representativeGate img = true)
    (address : Nat) (addressOK : AddressOK address) (labels : List CheckedSet)
    (fit : ∀ xs ∈ labels, EndpointFits xs.val ∧ xs.val.length < 2^64) :
    invokeRepresentatives img address (labels.map Subtype.val) =
      some (charVector ((RustSearchExpand.representatives labels).map RustDebugChar.toChar)) := by
  have boundaryOk : boundaryGate img = true := by
    simp only [representativeGate,Bool.and_eq_true] at gate
    exact gate.1.2
  have bounds := boundaries_model boundaryOk address addressOK labels (fun xs member => (fit xs member).1)
  have len : ∀ xs ∈ labels.map Subtype.val, xs.length < 2^64 := by
    intro xs member
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp member
    exact (fit ys hy).2
  rw [representative_run gate address (labels.map Subtype.val) (sortedBoundaries labels) len bounds]
  rw [scalar_model]

end RegexRel.OneReader.RelationAlphabet
