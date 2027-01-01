import RegexRel.OneReader.RelationTerminalReturn
import RegexRel.OneReader.RelationProductStoppedSteps

namespace RegexRel.OneReader.RelationSearch
open RelationSearchCapture (productCode)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

theorem productDrop84 : DropRoute productCode 84 [20,17,11] :=
  .step 84 85 20 _ rfl (by decide) (.step 85 86 17 _ rfl (by decide) (.step 86 87 11 _ rfl (by decide) (.done 87 rfl)))

theorem productDrop79 : DropRoute productCode 79 [20,17,11] :=
  .step 79 80 20 _ rfl (by decide) (.step 80 81 17 _ rfl (by decide) (.step 81 87 11 _ rfl (by decide) (.done 87 rfl)))

theorem productDrop82 : DropRoute productCode 82 [84,68,20,17,11] :=
  .step 82 83 84 _ rfl (by decide) (.step 83 84 68 _ rfl (by decide) productDrop84)

theorem productDrop72 : DropRoute productCode 72 [99,84,68,20,17,11] :=
  .step 72 82 99 _ rfl (by decide) productDrop82

theorem ProductStopArm.dropRoute (arm : ProductStopArm) : DropRoute productCode arm.dropPc arm.dropSlots := by
  cases arm
  · exact productDrop84
  · exact productDrop82
  · exact productDrop72
  · exact productDrop79

theorem ProductStopArm.dropDistinct (arm : ProductStopArm) : arm.dropSlots.Nodup := by cases arm <;> decide

theorem ProductStopArm.dropAway (arm : ProductStopArm) :
    0 ∉ arm.dropSlots ∧ cursorSlot ∉ arm.dropSlots ∧ clockSlot ∉ arm.dropSlots ∧ dropSlot ∉ arm.dropSlots := by cases arm <;> decide

end RegexRel.OneReader.RelationSearch
