import RegexRel.OneReader.ClosedDirectSizeRegistry
import RegexRel.OneReader.ValueSizeBuilderFrames

/-! The actual Match size terminal adapts the expression at caller slot 6.
Run the selected required_states frame using the closed size registry,
with the original recursive call budget and original result publication. -/
namespace RegexRel.OneReader.MatchSizeBuilderCalls
open ValueMemory ClosedRegistry
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def selectSizeOwner (img : Array String) (rank owner cap : Nat) (s : Store) : Option Frame := do
  let (tree,_) ← FrontendValueAdapter.adapt 100 [] (s owner)
  guard (SizeRec.check img && cap < SizeRec.word)
  let base := Store.set (fun _ => .released) 100 tree
  return ⟨rank+1,SizeRec.requiredCode,2,0,SizeRec.frame base [.ref 100 [],.nat cap],
    fun t => some (t 0,s)⟩

structure CheckedSizeAnswer (img : Array String) (rank : Nat) (f : Frame) (out : Val) (t : Store) : Prop where
  allowed : directFrameAllowed "required_states" SizeRec.requiredCapture = true
  typed : typedAuditGate SizeRec.requiredCapture img f.code = true
  pc : f.pc = 0
  callee : f.callee = rank+1
  invoked : f.invoke (SizeRec.sizeLayout img).world = some (out,t)
  trace : let a := SizeRec.sizeLayout img
    ∃ exit, RunTrace plain plainBox (a.world (rank+1))
      (BoundCallsWithCallbacks plain plainBox (a.registry plain) (a.wrappers plain) (rank+1) (rank+1))
      f.code f.fuel f.pc f.initial exit ∧ f.finish exit = some (out,t)

/-- The Match and relation frontends both pass their live expression to
requiredRaw. Its selected frame runs in the exact closed size world. -/
theorem requiredRaw_answered {img rank owner cap s out t}
    (registryGate : SizeRec.registryTypedGate img = true)
    (entryGate : typedAuditGate SizeRec.requiredCapture img SizeRec.requiredCode = true)
    (answered : (requiredRaw img (s owner) cap rank).map (·,s) = some (out,t)) :
    ∃ f, selectSizeOwner img rank owner cap s = some f ∧ CheckedSizeAnswer img rank f out t := by
  obtain ⟨value,answered,same⟩ := Option.map_eq_some_iff.mp answered
  have valueEq : value = out := congrArg Prod.fst same
  have storeEq : s = t := congrArg Prod.snd same
  subst value
  subst t
  cases adapted : FrontendValueAdapter.adapt 100 [] (s owner) with
  | none => simp [requiredRaw,adapted] at answered
  | some packet =>
    obtain ⟨tree,other⟩ := packet
    have gate : (SizeRec.check img && decide (cap < SizeRec.word)) = true := by
      by_cases checked : (SizeRec.check img && decide (cap < SizeRec.word)) = true
      · exact checked
      · simp [requiredRaw,adapted,guard,checked] at answered
    let a := SizeRec.sizeLayout img
    let initial := SizeRec.frame (Store.set (fun _ => .released) 100 tree) [.ref 100 [],.nat cap]
    have old : (run (SizeRec.world rank) SizeRec.requiredCode 2 0 initial).map (· 0) = some out := by
      simpa [requiredRaw,adapted,gate,guard,SizeRec.invoke,Option.map_map,Function.comp_def,initial]
        using answered
    obtain ⟨exit,ran,result⟩ := Option.map_eq_some_iff.mp old
    cases result
    have preserved : run (a.world (rank+1)) SizeRec.requiredCode 2 0 initial = some exit :=
      (congrArg (fun w => run w SizeRec.requiredCode 2 0 initial)
        (SizeRec.sizeLayout_world img registryGate rank)).trans ran
    refine ⟨⟨rank+1,SizeRec.requiredCode,2,0,initial,fun exit => some (exit 0,s)⟩,?_,
      ⟨by decide,entryGate,rfl,rfl,?_,exit,?_,rfl⟩⟩
    · simp [selectSizeOwner,adapted,gate,guard,initial]
    · change (run (a.world (rank+1)) SizeRec.requiredCode 2 0 initial).bind
        (fun u => some (u 0,s)) = some (exit 0,s)
      rw [preserved]
      rfl
    · exact (a.plain_trace (rank+1) 2 0 SizeRec.requiredCode initial exit).mp preserved


theorem installedSize_answered (base : World) (img : Array String) (rank B R depth entryFuel : Nat)
    {args s out t} (registryGate : SizeRec.registryTypedGate img = true)
    (entryGate : typedAuditGate SizeRec.requiredCapture img SizeRec.requiredCode = true)
    (answered : (install base img rank B R depth entryFuel).call "required_states" args s = some (out,t)) :
    ∃ f, selectSizeBuilderFrame img rank B R depth entryFuel (rank+1) 0 "required_states" args s = some f ∧
      CheckedSizeAnswer img rank f out t := by
  simp only [install,beq_self_eq_true,↓reduceIte] at answered
  split at answered
  · exact requiredRaw_answered registryGate entryGate answered
  · contradiction

end RegexRel.OneReader.MatchSizeBuilderCalls
