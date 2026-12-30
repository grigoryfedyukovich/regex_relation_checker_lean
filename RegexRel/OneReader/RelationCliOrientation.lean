import RegexRel.OneReader.RelationCliCode
import RegexRel.OneReader.Promotions

namespace RegexRel.OneReader.RelationCli
open ReportHelpers (CheckedBody)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

inductive Direction where
  | forward | reversed | auto
  deriving DecidableEq,Repr

def Direction.packet : Direction → Val
  | .forward => .node "Forward" []
  | .reversed => .node "Reversed" []
  | .auto => .node "Auto" []

def orientationWorld : World := ⟨fun t => if t = "Forward" then 0 else if t = "Reversed" then 1 else if t = "Auto" then 2 else 3,
  fun _ => none,fun _ _ _ => none⟩

def invokeOrientation (cli : Array String) (v : Val) : Option Val := do
  -- Typed Into contract uses the captured From implementation.
  let .node tag [] := v | none
  guard (["Forward","Reversed","Auto"].contains tag)
  orientationArgBody.invoke cli orientationWorld (Store.set (fun _ => .released) 1 v)

theorem orientation_exact {cli} (gate : orientationArgBody.check cli = true) (dir : Direction) :
    invokeOrientation cli dir.packet = some dir.packet := by
  cases dir <;> simp [invokeOrientation,Direction.packet,guard,ReportHelpers.CheckedBody.invoke_eq gate] <;> rfl

theorem orientation_gate_refused {cli} (gate : orientationArgBody.check cli = false) (dir : Direction) :
    invokeOrientation cli dir.packet = none := by
  cases dir <;> simp [invokeOrientation,Direction.packet,guard,ReportHelpers.CheckedBody.invoke,gate]

end RegexRel.OneReader.RelationCli
