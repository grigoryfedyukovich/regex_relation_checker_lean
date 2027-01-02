import RegexRel.OneReader.SyncReport

namespace RegexRel.OneReader.RefusalFit
open ValueMemory

/-- The relation build refusal records the same completed destructor
sequence as Match and sends it to the relation report journal. -/
theorem relation_refusal_journal {f : Frame} {world : Nat → World} {value : Val} {caller : Store} :
    (SyncReport.relationRefusalFrame f).invoke world = some (value,caller) ↔
      ∃ out original,
        run (world f.callee) f.code f.fuel f.pc
          (f.initial.set SyncReport.localSlot (.node "Drops" [])) = some out ∧
        f.finish out = some (value,original) ∧
        caller = original.set 992 (out SyncReport.localSlot) := by
  constructor
  · intro h
    change ((run (world f.callee) f.code f.fuel f.pc
      (f.initial.set SyncReport.localSlot (.node "Drops" []))).bind fun t =>
        (f.finish t).map fun (v,s) => (v,s.set 992 (t SyncReport.localSlot))) = some (value,caller) at h
    obtain ⟨out,ran,published⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨v,s⟩,finish,conclusion⟩ := Option.map_eq_some_iff.mp published
    obtain ⟨rfl,eq⟩ := Prod.mk.inj conclusion
    exact ⟨out,s,ran,finish,eq.symm⟩
  · rintro ⟨out,s,ran,finish,rfl⟩
    simp [SyncReport.relationRefusalFrame,Frame.invoke,ran,finish]

theorem relation_refusal_returns {f : Frame} {world : Nat → World} {value : Val} {caller : Store}
    (h : (SyncReport.relationRefusalFrame f).invoke world = some (value,caller)) :
    ∃ out original, f.finish out = some (value,original) ∧
      caller 992 = out SyncReport.localSlot ∧ ∀ i, i ≠ 992 → caller i = original i := by
  obtain ⟨out,s,_,finish,published⟩ := relation_refusal_journal.mp h
  subst caller
  exact ⟨out,s,finish,by simp [Store.set],fun i h => by simp [Store.set,h]⟩

end RegexRel.OneReader.RefusalFit
