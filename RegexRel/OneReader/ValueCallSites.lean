import RegexRel.OneReader.ValueCallAudit

/-! Every reached call packet is bound to its actual compiled terminator
and caller PC. This gives a static-to-dynamic name census, including
explicit @drop as a retirement operation. -/
namespace RegexRel.OneReader.ValueMemory
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

def endCallSite : End → Option (String × Bool)
  | .call _ name _ _ => some (name,false)
  | .drop _ _ => some ("@drop",true)
  | _ => none

def CallRecord.AtSite (g : List Code) (r : CallRecord) : Prop :=
  ∃ b, g[r.pc]? = some b ∧ endCallSite b.last = some (r.name,r.isDrop)

theorem recordedNext_site {w pc s last u cs}
    (h : recordedNext w pc s last = some (u,cs)) :
    ∀ r ∈ cs, r.pc = pc ∧ endCallSite last = some (r.name,r.isDrop) := by
  cases last
  case goto n =>
    change some ((n,s),[]) = some (u,cs) at h
    have empty : cs = [] := (Prod.mk.inj (Option.some.inj h)).2.symm
    simp [empty]
  case ret => contradiction
  case stop => contradiction
  case switch a arms other =>
    change ((End.switch a arms other).next w s).map (fun z => (z,([] : List CallRecord))) = some (u,cs) at h
    obtain ⟨q,_,eq⟩ := Option.map_eq_some_iff.mp h
    have empty : cs = [] := (Prod.mk.inj eq).2.symm
    simp [empty]
  case check want a n =>
    change ((End.check want a n).next w s).map (fun z => (z,([] : List CallRecord))) = some (u,cs) at h
    obtain ⟨q,_,eq⟩ := Option.map_eq_some_iff.mp h
    have empty : cs = [] := (Prod.mk.inj eq).2.symm
    simp [empty]
  case call d name args next =>
    simp only [recordedNext,Bind.bind] at h
    obtain ⟨vs,_,tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨v,t⟩,called,stored⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨z,_,eq⟩ := Option.bind_eq_some_iff.mp stored
    have same : cs = [⟨pc,name,vs,s,v,t,false⟩] := by simpa using congrArg Prod.snd (Option.some.inj eq).symm
    subst cs
    intro r member
    simp only [List.mem_singleton] at member
    subst r
    exact ⟨rfl,rfl⟩
  case drop d next =>
    simp only [recordedNext,Bind.bind] at h
    obtain ⟨args,_,tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨v,t⟩,called,stored⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨z,_,eq⟩ := Option.bind_eq_some_iff.mp stored
    have same : cs = [⟨pc,"@drop",args,s,v,t,true⟩] := by simpa using congrArg Prod.snd (Option.some.inj eq).symm
    subst cs
    intro r member
    simp only [List.mem_singleton] at member
    subst r
    exact ⟨rfl,rfl⟩

theorem runCalls_sites {w g fuel pc s out cs}
    (returned : runCalls w g fuel pc s = some (out,cs)) :
    ∀ r ∈ cs, r.AtSite g := by
  induction fuel generalizing pc s out cs with
  | zero => contradiction
  | succ f ih =>
    simp only [runCalls,Bind.bind] at returned
    obtain ⟨code,found,tail⟩ := Option.bind_eq_some_iff.mp returned
    obtain ⟨t,_,continued⟩ := Option.bind_eq_some_iff.mp tail
    by_cases ret : code.last = .ret
    · simp [ret] at continued
      have empty := continued.2
      intro r h
      rw [empty] at h
      exact (List.not_mem_nil h).elim
    · simp only [ret,↓reduceIte] at continued
      obtain ⟨⟨⟨dst,u⟩,calls⟩,actual,rest⟩ := Option.bind_eq_some_iff.mp continued
      obtain ⟨⟨v,tr⟩,rec,eq⟩ := Option.bind_eq_some_iff.mp rest
      have same : cs = calls++tr := by simpa using congrArg Prod.snd (Option.some.inj eq).symm
      subst cs
      intro r member
      rcases List.mem_append.mp member with h|h
      · obtain ⟨pcEq,site⟩ := recordedNext_site actual r h
        exact ⟨code,by simpa [pcEq] using found,site⟩
      · exact ih rec r h

def callNames (g : List Code) : List String :=
  g.filterMap fun b => (endCallSite b.last).map Prod.fst

theorem CallRecord.name_in_code {g r} (site : CallRecord.AtSite g r) : r.name ∈ callNames g := by
  obtain ⟨b,found,term⟩ := site
  have member : b ∈ g := List.mem_of_getElem? found
  exact List.mem_filterMap.mpr ⟨b,member,by simp [term]⟩

theorem runCalls_name_in_code {w g fuel pc s out cs}
    (returned : runCalls w g fuel pc s = some (out,cs)) {r : CallRecord} (member : r ∈ cs) :
    r.name ∈ callNames g := CallRecord.name_in_code (runCalls_sites returned r member)

end RegexRel.OneReader.ValueMemory
