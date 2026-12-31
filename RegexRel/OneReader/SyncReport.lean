import RegexRel.OneReader.ValueCallFrames

/-! Record the completed destructor calls of checked Match report frames.
The journal lives in the selected frame until its ordinary stack return succeeds. -/
namespace RegexRel.OneReader.SyncReport
open ValueMemory

def localSlot : Nat := 198
def callerSlot : Nat := 74

def recorded (name : String) : Bool :=
  name == "report_from_match_outcome" || name == "build_refusal_report"

def recordDrop (before : Store) (args : List Val) (out : Val × Store) : Val × Store :=
  (out.1, match out.1, before localSlot with
    | .node "()" [], .node "Drops" entries =>
      out.2.set localSlot (.node "Drops" (entries ++ [.node "Drop" args]))
    | _, _ => out.2)

def traceCall (call : String → List Val → Store → Option (Val × Store))
    (name : String) (args : List Val) (s : Store) : Option (Val × Store) :=
  if name = "@drop" then
    (call name args s).map (recordDrop s args)
  else call name args s

def instrumentWorld (name : String) (w : World) : World :=
  if recorded name then { w with call := traceCall w.call } else w

def publish (finish : Store → Option (Val × Store)) (out : Store) : Option (Val × Store) :=
  (finish out).map fun (value, caller) => (value, caller.set callerSlot (out localSlot))

def instrumentFrame (name : String) (f : Frame) : Frame :=
  if recorded name then
    { f with initial := f.initial.set localSlot (.node "Drops" []), finish := publish f.finish }
  else f

/-- Relation construction refusals use the same private drop trace.
The binary and empty callers publish it in their relation report cell. -/
def relationRefusalFrame (f : Frame) : Frame :=
  { f with
    initial := f.initial.set localSlot (.node "Drops" [])
    finish := fun out => (f.finish out).map fun (value, caller) => (value, caller.set 992 (out localSlot)) }

@[simp] theorem instrumentFrame_code (name : String) (f : Frame) :
    (instrumentFrame name f).code = f.code := by unfold instrumentFrame; split <;> rfl

@[simp] theorem instrumentFrame_pc (name : String) (f : Frame) :
    (instrumentFrame name f).pc = f.pc := by unfold instrumentFrame; split <;> rfl

@[simp] theorem instrumentFrame_fuel (name : String) (f : Frame) :
    (instrumentFrame name f).fuel = f.fuel := by unfold instrumentFrame; split <;> rfl

@[simp] theorem instrumentFrame_callee (name : String) (f : Frame) :
    (instrumentFrame name f).callee = f.callee := by unfold instrumentFrame; split <;> rfl

end RegexRel.OneReader.SyncReport
