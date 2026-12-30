import RegexRel.OneReader.ClosedCallbacks
import RegexRel.OneReader.ValueTypedLayout

namespace RegexRel.OneReader.ClosedCallbacks
open LinkedBodies (Capture)
open ValueMemory (Frame typedAuditGate captureLocalLayout)

structure FrameInput where
  capture : Capture
  initial : Store
  finish : Store → Option (Val × Store)

def packFrame (cap : Capture) (initial caller : Store) : FrameInput :=
  ⟨cap, initial, fun out => some (out 0,caller)⟩

def emptyStore : Store := fun _ => .released
def inertWorld : World := ⟨fun _ => 0, fun _ => none, fun _ _ _ => none⟩

abbrev Inputs := String → List Val → Store → Option FrameInput

/-- Both the pinned source and the typed lowering are consulted at the
deterministic call boundary. The finish operation comes from that specific
callee's packet, so a local pointer cannot escape accidentally. -/
def FrameInput.select (input : FrameInput) (img : Array String) (callee : Nat) : Option Frame := do
  let layout ← captureLocalLayout input.capture img
  let code ← compileTyped (ValueMemory.LocalLayout.lookup layout) input.capture.text
  guard (typedAuditGate input.capture img code)
  return ⟨callee,code,code.length,0,input.initial,input.finish⟩

theorem FrameInput.select_checked {input : FrameInput} {img callee f}
    (chosen : input.select img callee = some f) :
    typedAuditGate input.capture img f.code = true ∧ f.callee = callee ∧ f.pc = 0 ∧
      f.initial = input.initial ∧ f.finish = input.finish := by
  simp only [FrameInput.select, Bind.bind, Option.bind_eq_some_iff] at chosen
  obtain ⟨layout, _, code, _, _, checked, selected⟩ := chosen
  have gate : typedAuditGate input.capture img code = true := by
    by_cases yes : typedAuditGate input.capture img code = true
    · exact yes
    · simp [guard,yes] at checked
  have same := (Option.some.inj selected).symm
  subst f
  exact ⟨gate,rfl,rfl,rfl,rfl⟩

def callbackBoundary (inputs : Inputs) (img : Array String) (worlds : Nat → World) (callee : Nat)
    (name : String) (args : List Val) (caller : Store) : Option (Val × Store) := do
  guard (isChildName name)
  let input ← inputs name args caller
  let f ← input.select img callee
  f.invoke worlds

theorem callbackBoundary_answered {inputs : Inputs} {img worlds callee name args caller out t}
    (answered : callbackBoundary inputs img worlds callee name args caller = some (out,t)) :
    isChildName name = true ∧
      ∃ input f, inputs name args caller = some input ∧ input.select img callee = some f ∧
        typedAuditGate input.capture img f.code = true ∧
        f.callee = callee ∧ f.pc = 0 ∧ f.invoke worlds = some (out,t) := by
  simp only [callbackBoundary, Bind.bind, Option.bind_eq_some_iff] at answered
  obtain ⟨_, named, input, formed, f, selected, called⟩ := answered
  have allowed : isChildName name = true := by
    by_cases yes : isChildName name = true
    · exact yes
    · simp [guard,yes] at named
  obtain ⟨gate, id, pc, _, _⟩ := FrameInput.select_checked selected
  exact ⟨allowed, input, f, formed, selected, gate, id, pc, called⟩

end RegexRel.OneReader.ClosedCallbacks
