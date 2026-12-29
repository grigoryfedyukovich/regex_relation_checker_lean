import RegexRel.OneReader.ValueCallAudit

/-! A finite run depends only on the answers for its reached call packets.
The live store, including the store before a drop, is part of each key. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def SameOps (w v : World) : Prop := w.tagNumber = v.tagNumber ∧ w.const = v.const

variable {w v : World}

theorem SameOps.arg (h : SameOps w v) (s : Store) : Arg.eval w s = Arg.eval v s := by
  obtain ⟨t,c,f⟩ := w
  obtain ⟨t',c',f'⟩ := v
  obtain ⟨rfl,rfl⟩ : t = t' ∧ c = c' := h
  funext a
  cases a <;> rfl

theorem SameOps.rhs (h : SameOps w v) (s : Store) (r : Rhs) :
    Rhs.eval w s r = Rhs.eval v s r := by
  have args := h.arg s
  obtain ⟨t,c,f⟩ := w
  obtain ⟨t',c',f'⟩ := v
  obtain ⟨rfl,rfl⟩ : t = t' ∧ c = c' := h
  cases r with
  | op name xs =>
    cases xs with
    | nil => rfl
    | cons a tail =>
      cases tail with
      | nil => simp [Rhs.eval,args]
      | cons b rest => cases rest <;> simp [Rhs.eval,args]
  | disc _ => rfl
  | cast k a =>
    have cast : Cast.eval ⟨t,c,f⟩ s k = Cast.eval ⟨t,c,f'⟩ s k := rfl
    simp [Rhs.eval,args,cast]
  | _ => simp [Rhs.eval,args]

theorem SameOps.assign (h : SameOps w v) (s : Store) (body : List (Loc × Rhs)) :
    assignAll w s body = assignAll v s body := by
  simp [assignAll,h.rhs]

theorem SameOps.next (h : SameOps w v) {pc s last u cs}
    (ran : recordedNext w pc s last = some (u,cs))
    (agree : ∀ c ∈ cs, c.Exact v) : last.next v s = some u := by
  have proj := recordedNext_erased w pc s last
  rw [ran] at proj
  change some u = _ at proj
  rw [proj]
  cases last with
  | call d name xs k =>
    simp only [recordedNext,Bind.bind] at ran
    obtain ⟨args,ev,tail⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨out,t⟩,called,save⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨z,_,eq⟩ := Option.bind_eq_some_iff.mp save
    have shape : [CallRecord.mk pc name args s out t false] = cs :=
      congrArg Prod.snd (Option.some.inj eq)
    subst cs
    have same : v.call name args s = some (out,t) := agree _ (List.mem_singleton_self _)
    simp only [End.next,h.arg s] at ev ⊢
    rw [ev]
    simp only [Bind.bind,Option.bind_some,called,same]
  | drop d k =>
    simp only [recordedNext,Bind.bind] at ran
    obtain ⟨args,ev,tail⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨out,t⟩,called,save⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨z,_,eq⟩ := Option.bind_eq_some_iff.mp save
    have shape : [CallRecord.mk pc "@drop" args s out t true] = cs :=
      congrArg Prod.snd (Option.some.inj eq)
    subst cs
    have same : v.call "@drop" args s = some (out,t) := agree _ (List.mem_singleton_self _)
    simp [End.next,ev,called,same]
  | _ => simp only [End.next,h.arg s]

theorem SameOps.replay (h : SameOps w v) {g fuel pc s t cs}
    (ran : runCalls w g fuel pc s = some (t,cs))
    (agree : ∀ c ∈ cs, c.Exact v) : run v g fuel pc s = some t := by
  induction fuel generalizing pc s cs with
  | zero => contradiction
  | succ fuel ih =>
    simp only [runCalls,Bind.bind] at ran
    obtain ⟨block,found,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨u,body,rest⟩ := Option.bind_eq_some_iff.mp rest
    rw [h.assign] at body
    rw [run]
    simp only [Bind.bind,found,Option.bind_some,body]
    by_cases done : block.last = .ret
    · simp [done] at rest ⊢
      exact rest.1
    · simp only [done,↓reduceIte] at rest ⊢
      obtain ⟨⟨⟨dest,z⟩,calls⟩,moved,more⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨⟨result,tail⟩,returned,eq⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨rfl,rfl⟩ : result = t ∧ calls ++ tail = cs := Prod.mk.inj (Option.some.inj eq)
      have step := h.next moved (fun c hc => agree c (List.mem_append_left _ hc))
      rw [step]
      exact ih returned (fun c hc => agree c (List.mem_append_right _ hc))

end RegexRel.OneReader.ClosedRegistry
