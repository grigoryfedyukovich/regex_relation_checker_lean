import RegexRel.OneReader.ClosedCallbackParserFrames
import RegexRel.OneReader.ClosedCallbackLeafFrames
import RegexRel.OneReader.ClosedCallbackNfaFrames
import RegexRel.OneReader.ClosedCallbackReportFrames

namespace RegexRel.OneReader.ClosedCallbacks
open ValueMemory (Frame typedAuditGate)
open LinkedBodies (Capture)
set_option maxRecDepth 14000
set_option maxHeartbeats 6000000

inductive Child where
  | parser (kind : ParserChild)
  | leaf (kind : LeafChild)
  | nfa (kind : NfaChild)
  | report (kind : ReportChild)

def callbackChild (name : String) : Option Child :=
  (parserChild name).map Child.parser <|> (leafChild name).map Child.leaf <|>
    (nfaChild name).map Child.nfa <|> (reportChild name).map Child.report

def Child.capture : Child → Capture
  | .parser child => child.capture
  | .leaf child => child.capture
  | .nfa child => child.capture
  | .report child => child.capture

def Child.initial (args : List Val) (s : Store) : Child → Option Store
  | .parser child => child.initial args s
  | .leaf child => child.initial args s
  | .nfa child => child.initial args s
  | .report child => child.initial args s

def Child.finish (s : Store) : Child → Store → Option (Val × Store)
  | .parser child => child.finish s
  | .leaf _ => fun out => some (out 0,s)
  | .nfa child => child.finish s
  | .report child => child.finish s

def Child.world (img : Array String) : Child → World
  | .parser child => child.world img
  | .leaf child => child.world
  | .nfa child => child.world img
  | .report child => child.world img

/-- Each name identifies one pinned body before interpretation of its
packet. This makes a bad packet a refusal for that body. -/
def callbackInput : Inputs := fun name args caller => do
  let child ← callbackChild name
  let initial ← child.initial args caller
  return ⟨child.capture,initial,child.finish caller⟩

def callbackCapture (name : String) : Option Capture := (callbackChild name).map Child.capture

def callbackWorldSeed (img : Array String) (name : String) : Option World :=
  (callbackChild name).map (Child.world img)

theorem callbackInput_exact {name args caller input}
    (packet : callbackInput name args caller = some input) :
    callbackCapture name = some input.capture ∧
      ∃ child, callbackChild name = some child ∧ child.initial args caller = some input.initial ∧
        input.finish = child.finish caller := by
  simp only [callbackInput, Bind.bind, Option.bind_eq_some_iff] at packet
  obtain ⟨child, identified, initial, entered, packet⟩ := packet
  have same := (Option.some.inj packet).symm
  subst input
  exact ⟨by simp [callbackCapture,identified],child,identified,entered,rfl⟩

def selectCallbackFrame (img : Array String) (callee : Nat) (name : String)
    (args : List Val) (caller : Store) : Option Frame := do
  guard (isChildName name)
  let input ← callbackInput name args caller
  input.select img callee

theorem selectCallbackFrame_checked {img callee name args caller f}
    (selected : selectCallbackFrame img callee name args caller = some f) :
    isChildName name = true ∧ ∃ input, callbackInput name args caller = some input ∧
      typedAuditGate input.capture img f.code = true ∧ f.callee = callee ∧ f.pc = 0 ∧
        f.initial = input.initial ∧ f.finish = input.finish := by
  simp only [selectCallbackFrame, Bind.bind, Option.bind_eq_some_iff] at selected
  obtain ⟨_, named, input, packet, selection⟩ := selected
  have allowed : isChildName name = true := by
    by_cases yes : isChildName name = true
    · exact yes
    · simp [guard,yes] at named
  exact ⟨allowed,input,packet,FrameInput.select_checked selection⟩

theorem callbackCapture_inventory :
    callbackNames.all (fun name => (callbackCapture name).isSome) = true ∧
      (callbackNames.all fun name =>
        ((List.filter (· == name) (parserChildren.map Prod.fst ++ leafChildren.map Prod.fst ++
          nfaChildren.map Prod.fst ++ reportChildren.map Prod.fst)).length == 1)) = true := by decide

theorem knownChild_capture {name : String} (known : isChildName name = true) :
    ∃ capture, callbackCapture name = some capture := by
  apply Option.isSome_iff_exists.mp
  exact List.all_eq_true.mp callbackCapture_inventory.1 name (List.contains_iff_mem.mp known)

theorem requested_capture {format id invoke name args caller out after requests}
    (ran : dispatch format id invoke name args caller = some (out,after,requests))
    {q : ValueMemory.CallbackRequest Store} (inside : q ∈ requests) :
    ∃ capture, callbackCapture q.name = some capture :=
  knownChild_capture (dispatch_requests ran q inside).2.1

theorem selected_capture {img callee name args caller f}
    (selected : selectCallbackFrame img callee name args caller = some f) :
    ∃ capture, callbackCapture name = some capture ∧
      typedAuditGate capture img f.code = true ∧ f.callee = callee ∧ f.pc = 0 := by
  obtain ⟨_,input,packet,gate,id,pc,_⟩ := selectCallbackFrame_checked selected
  exact ⟨input.capture,(callbackInput_exact packet).1,gate,id,pc⟩

end RegexRel.OneReader.ClosedCallbacks
