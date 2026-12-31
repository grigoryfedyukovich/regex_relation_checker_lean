import RegexRel.OneReader.ClosedImage
import RegexRel.OneReader.Leaves

/-! Identify the default orientation-selection basic block by its
independently checked pin rows. -/
namespace RegexRel.OneReader.ClosedCli
open ClosedImage (Location readCapture)
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

def defaultSelectionLocation : Location := ⟨6499,6503,6507,1⟩

private def defaultSelectionRows : Array String :=
  #["    bb0: {","        _0 = std::option::Option::<OrientationSelection>::None;",
    "        return;","    }","}"]

private theorem default_span {pin : Array String}
    (gate : Leaves.Id.selection.capture.check pin = true) :
    pin.extract 6502 6506 = defaultSelectionRows.extract 0 4 := by
  have text := (Bool.and_eq_true_iff.mp gate).2
  change ((pin.extract 6502 6507).toList == defaultSelectionRows.toList) = true at text
  have rows := Array.toList_inj.mp (beq_iff_eq.mp text)
  rw [←rows,Array.extract_extract]
  rfl

theorem default_capture {pin : Array String} {capture : LinkedBodies.Capture}
    (gate : Leaves.Id.selection.capture.check pin = true)
    (found : readCapture defaultSelectionLocation pin = some capture) :
    capture.first = 6499 ∧ capture.text = Leaves.Id.selection.capture.text := by
  unfold readCapture at found
  simp only [defaultSelectionLocation,default_span gate] at found
  simp only [Bind.bind,Option.bind_eq_some_iff] at found
  obtain ⟨_,_,sig,_,h⟩ := found
  simp only [defaultSelectionRows] at h
  simp [guard] at h
  rw [←h.2]
  constructor <;> rfl

end RegexRel.OneReader.ClosedCli
