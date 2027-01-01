import RegexRel.OneReader.RelationTerminalReturn
import RegexRel.OneReader.RelationSingleStoppedSteps

namespace RegexRel.OneReader.RelationSearch
open RelationSearchCapture (singleCode)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

theorem singleDrop72 : DropRoute singleCode 72 [17,14,8] :=
  .step 72 73 17 _ rfl (by decide) (.step 73 74 14 _ rfl (by decide) (.step 74 75 8 _ rfl (by decide) (.done 75 rfl)))
theorem singleDrop67 : DropRoute singleCode 67 [17,14,8] :=
  .step 67 68 17 _ rfl (by decide) (.step 68 69 14 _ rfl (by decide) (.step 69 75 8 _ rfl (by decide) (.done 75 rfl)))
theorem singleDrop70 : DropRoute singleCode 70 [68,58,17,14,8] :=
  .step 70 71 68 _ rfl (by decide) (.step 71 72 58 _ rfl (by decide) singleDrop72)
theorem singleDrop60 : DropRoute singleCode 60 [83,68,58,17,14,8] :=
  .step 60 70 83 _ rfl (by decide) singleDrop70

theorem ProductStopArm.singleDropRoute (arm : ProductStopArm) : DropRoute singleCode arm.singleDropPc arm.singleDropSlots := by
  cases arm
  · exact singleDrop72
  · exact singleDrop70
  · exact singleDrop60
  · exact singleDrop67
theorem ProductStopArm.singleDropDistinct (arm : ProductStopArm) : arm.singleDropSlots.Nodup := by cases arm <;> decide
theorem ProductStopArm.singleDropAway (arm : ProductStopArm) :
    0 ∉ arm.singleDropSlots ∧ cursorSlot ∉ arm.singleDropSlots ∧ clockSlot ∉ arm.singleDropSlots ∧ dropSlot ∉ arm.singleDropSlots := by cases arm <;> decide

end RegexRel.OneReader.RelationSearch
