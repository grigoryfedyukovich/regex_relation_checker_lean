import RegexRel.OneReader.ClosedInstall

namespace RegexRel.OneReader.ClosedRegistry
open ClosedCallbacks ClosedImage ValueMemory
set_option maxRecDepth 22000
set_option maxHeartbeats 5000000

def Admitted (n : String) (cap : LinkedBodies.Capture) : Prop :=
  (∃ k : Portal, n = k.name ∧ cap = k.capture) ∨
  callbackCapture n = some cap ∨ directFrameAllowed n cap = true

theorem Setup.entryPick_checked {cfg : Setup} {k n vs s f c}
    (h : cfg.entryPick k n vs s = some (f,c)) :
    n = k.name ∧ typedAuditGate k.capture cfg.img f.code = true ∧ f.pc = 0 := by
  simp only [entryPick,Bind.bind,Option.bind_eq_some_iff] at h
  obtain ⟨initial,_,sel⟩ := h
  split at sel
  · rename_i gate
    cases Option.some.inj sel
    exact ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp gate).1,(Bool.and_eq_true_iff.mp gate).2,rfl⟩
  · contradiction

theorem Setup.standard_checked {cfg : Setup} {here n vs s f c}
    (h : cfg.standardPick here n vs s = some (f,c)) :
    ∃ cap, Admitted n cap ∧ parserTypedAuditGate cap cfg.img f.code = true ∧ f.pc = 0 := by
  unfold standardPick at h
  split at h
  · obtain ⟨g,sel,r⟩ := Option.map_eq_some_iff.mp h
    cases r
    obtain ⟨cap,known,gate,_,pc⟩ := selected_capture sel
    exact ⟨cap,.inr (.inl known),parserTypedAuditGate_of_ordinary gate,pc⟩
  · split at h
    · rename_i scalar
      subst n
      split at h
      · obtain ⟨⟨g,symbol⟩,selected,eq⟩ := Option.map_eq_some_iff.mp h
        cases eq
        obtain ⟨cap,allowed,gate,pc⟩ := selectParserScalar_checked selected
        exact ⟨cap,.inr (.inr allowed),parserTypedAuditGate_of_ordinary gate,pc⟩
      · contradiction
    · obtain ⟨g,sel,r⟩ := Option.map_eq_some_iff.mp h
      cases r
      obtain ⟨orig,fromBody,placed⟩ := Option.bind_eq_some_iff.mp sel
      obtain ⟨b,_,_,_,_,_,allowed,gate,pc⟩ := ClosedStack.select_spec fromBody
      obtain ⟨code,first,_⟩ := Sync.prepare_spec placed
      rw [code,first]
      exact ⟨b.capture,.inr (.inr allowed),gate,pc⟩

theorem Setup.root_checked {cfg : Setup} {here n vs s f c}
    (h : cfg.pickRoot here n vs s = some (f,c)) :
    ∃ cap, Admitted n cap ∧ parserTypedAuditGate cap cfg.img f.code = true ∧ f.pc = 0 := by
  unfold pickRoot at h
  split at h
  · rename_i eq
    subst n
    obtain ⟨g,got,result⟩ := Option.map_eq_some_iff.mp h
    cases result
    obtain ⟨allowed,typed,pc⟩ := ErrorLeaf.checked got
    exact ⟨_,.inr (.inr allowed),parserTypedAuditGate_of_ordinary typed,pc⟩
  split at h
  · rename_i eq
    subst n
    obtain ⟨g,got,result⟩ := Option.map_eq_some_iff.mp h
    cases result
    obtain ⟨allowed,typed,pc⟩ := ErrorLeaf.checked got
    exact ⟨_,.inr (.inr allowed),parserTypedAuditGate_of_ordinary typed,pc⟩
  split at h
  · rename_i eq
    subst n
    split at h
    · obtain ⟨g,got,result⟩ := Option.map_eq_some_iff.mp h
      cases result
      obtain ⟨allowed,typed,pc⟩ := Budget.select_checked got
      exact ⟨_,.inr (.inr allowed),parserTypedAuditGate_of_ordinary typed,pc⟩
    · exact standard_checked h
  split at h
  · rename_i eq
    subst n
    split at h
    · split at h
      · rename_i accepted
        obtain ⟨⟨i,g⟩,got,result⟩ := Option.map_eq_some_iff.mp h
        cases result
        obtain ⟨allowed,typed,pc,_⟩ := Ranked.selectSize_checked (Bool.and_eq_true_iff.mp accepted).2 got
        exact ⟨_,.inr (.inr allowed),parserTypedAuditGate_of_ordinary typed,pc⟩
      · contradiction
    · exact standard_checked h
  · exact standard_checked h

theorem Setup.pick_checked {cfg : Setup} {here n vs s f c}
    (h : cfg.pick here n vs s = some (f,c)) :
    ∃ cap, Admitted n cap ∧ parserTypedAuditGate cap cfg.img f.code = true ∧ f.pc = 0 := by
  unfold pick at h
  split at h
  · have e := entryPick_checked h
    exact ⟨_,.inl ⟨_,e.1,rfl⟩,parserTypedAuditGate_of_ordinary e.2.1,e.2.2⟩
  · contradiction
  · obtain ⟨g,got,result⟩ := Option.map_eq_some_iff.mp h
    cases result
    obtain ⟨cap,ok,typed,pc⟩ := Budget.checked got
    exact ⟨cap,.inr (.inr ok),parserTypedAuditGate_of_ordinary typed,pc⟩
  · obtain ⟨g,got,result⟩ := Option.map_eq_some_iff.mp h
    cases result
    obtain ⟨cap,ok,typed,pc⟩ := Ranked.sizeChecked got
    exact ⟨cap,.inr ok,parserTypedAuditGate_of_ordinary typed,pc⟩
  · split at h
    · exact root_checked h
    · exact standard_checked h

theorem Setup.selected_checked {cfg : Setup} {depth top i n vs s f}
    (h : (cfg.machine.compile depth top).selected i n vs s = some f) :
    let a := cfg.machine.compile depth top
    a.rank f.callee < a.rank i ∧
      ∃ cap, Admitted n cap ∧ parserTypedAuditGate cap cfg.img f.code = true ∧ f.pc = 0 := by
  obtain ⟨_,chosen,less⟩ := Layout.selected_spec _ h
  refine ⟨less,?_⟩
  simp only [Machine.compile,Machine.layout,Setup.machine,Option.bind_eq_some_iff] at chosen
  obtain ⟨⟨g,c⟩,found,bound⟩ := chosen
  obtain ⟨k,_,rfl⟩ := Option.map_eq_some_iff.mp bound
  exact pick_checked (f := g) found

end RegexRel.OneReader.ClosedRegistry
