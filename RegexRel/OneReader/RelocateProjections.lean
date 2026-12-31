import RegexRel.OneReader.RelocateCallback
import RegexRel.OneReader.RelocateConstructors
import RegexRel.OneReader.ClosedCallbackOptionSemantics

/-! The three Some cases of parser Option::map. Callback selection copies
the payload to the same private cells as the old projection. Their bodies
use neither calls nor tags. For current_offset the unused closure slot can
hold any value by the original offset_leaf theorem. -/
namespace RegexRel.OneReader.Relocate
open ValueMemory ClosedRegistry ClosedCallbacks
open ParserGroup (fixed executeLeaf executeReadLeaf)
set_option maxRecDepth 28000
set_option maxHeartbeats 5000000

def projectionGate (img : Array String) : Bool :=
  typedAuditGate ParserChild.current.capture img fixed.offsetEnd &&
  typedAuditGate ParserChild.alt.capture img fixed.altEnd &&
  typedAuditGate ParserChild.concat.capture img fixed.concatEnd

private theorem argument_released :
    ParserGroup.fresh.set 1 .released = emptyStore := by
  funext i
  simp [ParserGroup.fresh,Store.set,emptyStore]

private theorem offset_local (W : World) (entry : Val) :
    (run W fixed.offsetEnd 1 0 (emptyStore.set 2 entry)).map (· 0) =
    executeLeaf fixed.offsetEnd [ParserGroup.unit,entry] := by
  rw [offset_leaf, ← offset_leaf .released]
  change _ = (run ParserGroup.inert fixed.offsetEnd 1 0
    ((ParserGroup.fresh.set 1 .released).set 2 entry)).map (· 0)
  rw [argument_released]
  rfl

private theorem return_value {xs : Option Store} {out : Val} {s : Store}
    (h : xs.map (· 0) = some out) :
    xs.bind (fun t => some (t 0,s)) = some (out,s) := by
  obtain ⟨t,e,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [e]
  rfl

theorem offset_invoke (live : Bool) (m : Setup) (d : Nat) (parent : String) (s : Store) (closure entry : Val)
    {v : Val} (image : projectionGate m.img = true)
    (old : executeLeaf fixed.offsetEnd [ParserGroup.unit,entry] = some v) :
    (engine live m).invoke ((engine live m).eval d) (.direct parent) (parserClosure "current_offset")
      [closure,entry] s = some (v,s) := by
  let i : FrameInput := ⟨ParserChild.current.capture,emptyStore.set 2 entry,fun t => some (t 0,s)⟩
  have packet : callbackInput (parserClosure "current_offset") [closure,entry] s = some i := rfl
  have typed : typedAuditGate i.capture m.img fixed.offsetEnd = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp image).1).1
  rw [callback_invoke_on live m d parent (by decide) (by decide) packet typed]
  exact return_value ((offset_local _ _).trans old)

theorem end_invoke (live : Bool) (m : Setup) (d : Nat) (parent : String) (s : Store) (closure entry : Val)
    {v : Val} {fn : String} {g : List Code} (image : projectionGate m.img = true)
    (which : (fn = "parse_alt" ∧ g = fixed.altEnd) ∨
      (fn = "parse_concat" ∧ g = fixed.concatEnd))
    (old : executeReadLeaf g s entry = some v) :
    (engine live m).invoke ((engine live m).eval d) (.direct parent) (parserClosure fn)
      [closure,entry] s = some (v,s) := by
  obtain ⟨x,seen,read⟩ := Option.bind_eq_some_iff.mp old
  have ref : ClosedCallbacks.readRef s entry = some x := by
    cases entry <;> exact seen
  let i : FrameInput := ⟨(if fn = "parse_alt" then ParserChild.alt else .concat).capture,
    Leaves.refFrame emptyStore 2 x,fun t => some (t 0,s)⟩
  have packet : callbackInput (parserClosure fn) [closure,entry] s = some i := by
    have enter : callbackInput (parserClosure fn) [closure,entry] s =
        (ClosedCallbacks.readRef s entry).map (fun a =>
          ⟨i.capture,Leaves.refFrame emptyStore 2 a,fun t => some (t 0,s)⟩) := by
      rcases which with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        change ((ClosedCallbacks.readRef s entry).map (Leaves.refFrame emptyStore 2)).bind _ = _
      all_goals cases ClosedCallbacks.readRef s entry <;> rfl
    rw [enter,ref]
    rfl
  have child : nested.child (parserClosure fn) = true ∧ isChildName (parserClosure fn) = true := by
    rcases which with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have typed : typedAuditGate i.capture m.img g = true := by
    rcases which with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp image).1).2
    · exact (Bool.and_eq_true_iff.mp image).2
  rw [callback_invoke_on live m d parent child.1 child.2 packet typed]
  apply return_value
  rcases which with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact read

end RegexRel.OneReader.Relocate
