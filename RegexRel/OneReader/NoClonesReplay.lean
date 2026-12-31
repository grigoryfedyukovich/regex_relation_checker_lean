import RegexRel.OneReader.ClosedReplay

/-! Equal answers on the recorded packets also preserve the records,
including the evaluated operands and pre-call store. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

private theorem SameOps.recordedNext {w v : World} (h : SameOps w v) {pc s last u cs}
    (ran : ValueMemory.recordedNext w pc s last = some (u,cs))
    (agree : ∀ c ∈ cs, c.Exact v) : ValueMemory.recordedNext v pc s last = some (u,cs) := by
  cases last with
  | goto n | ret | stop => exact ran
  | switch a arms other | check want a n =>
    simpa only [ValueMemory.recordedNext,End.next,h.arg s] using ran
  | call d name xs k =>
    simp only [ValueMemory.recordedNext,Bind.bind] at ran
    obtain ⟨args,evaluated,tail⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨out,t⟩,called,saved⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨z,stored,eq⟩ := Option.bind_eq_some_iff.mp saved
    have recEq : [CallRecord.mk pc name args s out t false] = cs :=
      congrArg Prod.snd (Option.some.inj eq)
    subst cs
    have same := agree _ (List.mem_singleton_self _)
    simp only [ValueMemory.recordedNext,Bind.bind,CallRecord.Exact] at same ⊢
    rw [←h.arg,evaluated,Option.bind_some,same,Option.bind_some,stored,Option.bind_some]
    exact eq
  | drop d k =>
    simp only [ValueMemory.recordedNext,Bind.bind] at ran
    obtain ⟨args,evaluated,tail⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨out,t⟩,called,saved⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨z,stored,eq⟩ := Option.bind_eq_some_iff.mp saved
    have recEq : [CallRecord.mk pc "@drop" args s out t true] = cs :=
      congrArg Prod.snd (Option.some.inj eq)
    subst cs
    have same := agree _ (List.mem_singleton_self _)
    simp only [ValueMemory.recordedNext,Bind.bind,CallRecord.Exact] at same ⊢
    rw [evaluated,Option.bind_some,same,Option.bind_some,stored,Option.bind_some]
    exact eq

theorem SameOps.replayRecords {w v : World} (h : SameOps w v) {g fuel pc s t cs}
    (ran : runCalls w g fuel pc s = some (t,cs))
    (agree : ∀ c ∈ cs, c.Exact v) : runCalls v g fuel pc s = some (t,cs) := by
  induction fuel generalizing pc s cs with
  | zero => contradiction
  | succ fuel ih =>
    simp only [runCalls,Bind.bind] at ran ⊢
    obtain ⟨block,found,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨u,body,rest⟩ := Option.bind_eq_some_iff.mp rest
    rw [h.assign] at body
    rw [found,Option.bind_some,body,Option.bind_some]
    by_cases done : block.last = .ret
    · simpa only [done,ite_true] using rest
    · simp only [done,ite_false] at rest ⊢
      obtain ⟨⟨⟨dest,z⟩,calls⟩,moved,more⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨⟨result,tail⟩,returned,eq⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨rfl,rfl⟩ : result = t ∧ calls ++ tail = cs := Prod.mk.inj (Option.some.inj eq)
      have step := h.recordedNext moved (fun c hc => agree c (List.mem_append_left _ hc))
      rw [step,Option.bind_some]
      rw [ih returned (fun c hc => agree c (List.mem_append_right _ hc))]
      rfl

end RegexRel.OneReader.ClosedRegistry
