import RegexRel.OneReader.RelocateSelect

/-! Typed selection of a registered callback from a direct parser frame. -/
namespace RegexRel.OneReader.Relocate
open ValueMemory ClosedRegistry ClosedCallbacks
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem callback_quiet {name : String} (named : isChildName name = true) :
    LiveRelationJournal.kind name = none := by
  unfold LiveRelationJournal.kind
  split <;> first | rfl | exact (Bool.false_ne_true named).elim

theorem callback_invoke_on (live : Bool) (m : Setup) (d : Nat) (parent : String)
    {name : String} {vs : List Val} {s : Store} {i : FrameInput} {g : List Code}
    (child : nested.child name = true) (named : isChildName name = true)
    (packet : callbackInput name vs s = some i)
    (typed : typedAuditGate i.capture m.img g = true) :
    (engine live m).invoke ((engine live m).eval d) (.direct parent) name vs s =
      (run ((engine live m).eval d (.callback name)) g g.length 0 i.initial).bind i.finish := by
  have selected : selectCallbackFrame m.img 0 name vs s =
      some ⟨0,g,g.length,0,i.initial,i.finish⟩ := by
    have lowered := typed
    unfold typedAuditGate at lowered
    split at lowered
    · contradiction
    · rename_i layout found
      have code := of_decide_eq_true lowered
      simp [selectCallbackFrame,named,packet,FrameInput.select,guard,found,code,typed]
  unfold ClosedRegistry.Machine.invoke ClosedRegistry.Machine.select
  rw [engine_pick live m _ (callback_quiet named)]
  change ((if nested.child name then m.standardPick (.direct parent) name vs s else none).bind
    (fun (f,c) => f.invoke (fun _ => (engine live m).eval d c))) = _
  simp only [child,↓reduceIte,Setup.standardPick,named,selected,Option.map_some,
    Option.bind_some,Frame.invoke]

theorem callback_invoke (m : Setup) (d : Nat) (parent : String)
    {name : String} {vs : List Val} {s : Store} {i : FrameInput} {g : List Code}
    (child : nested.child name = true) (named : isChildName name = true)
    (packet : callbackInput name vs s = some i)
    (typed : typedAuditGate i.capture m.img g = true) :
    m.machine.invoke (m.machine.eval d) (.direct parent) name vs s =
      (run (m.machine.eval d (.callback name)) g g.length 0 i.initial).bind i.finish :=
  callback_invoke_on false m d parent child named packet typed

end RegexRel.OneReader.Relocate
