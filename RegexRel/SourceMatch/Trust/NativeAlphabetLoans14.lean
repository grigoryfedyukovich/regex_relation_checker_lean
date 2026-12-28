module

public import RegexRel.SourceMatch.Trust.NativeAlphabetHeld14
public import RegexRel.SourceMatch.Trust.NativeDotReturnEntry14

/-! Both alphabet operands are issued directly from their owners. On the
return edge each handle is the sole loan of its allocation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeAlphabetLoans14

open NativeLoan14 (Place Pointer borrow locateLoan)
open NativeDomainOwners14 (State make reserve borrowLocalFrom)
open NativeDotReturnEntry14 (Single)
open NativeAlphabetHeld14 (prepare)

theorem issued_single {m after : NativeNormalize14.Memory} {p : Place} {ptr : Pointer}
    (issued : borrow m p.address p .shared = some (ptr,after)) :
    Single after ptr := by
  unfold borrow at issued
  obtain ⟨a,_,issued⟩ := Option.bind_eq_some_iff.mp issued
  split at issued
  · rename_i guard
    simp only [Bool.and_eq_true] at guard
    have empty := guard.1
    have vacant := List.isEmpty_iff.mp empty
    cases issued
    refine ⟨NativeLoan14.push a .shared, ?_, ?_⟩ <;>
      simp [locateLoan,NativeLoan14.locate,NativeLoan14.issue,NativeLoan14.place,
        NativeLoan14.push,vacant]
  · contradiction

private theorem made_slot {s after : State} {layout mode} {p d : Place}
    (ran : make s layout mode (some p) = some (after,d))
    (present : s.owners.atAddress p.address ≠ none) :
    after.owners.atAddress p.address = s.owners.atAddress p.address ∧ p.address ≠ d.address := by
  unfold make at ran
  obtain ⟨⟨src,one⟩,rs,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨dst,two⟩,rt,ran⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at ran
  split at ran
  · rename_i apart
    have guards : NativeDomainOwners14.apartFrom two p src = true ∧
        NativeDomainOwners14.apartFrom two p dst = true := by simpa using apart
    obtain ⟨_,_,ps,ss,sepS⟩ := NativeDomainOwners14.apartFrom_spec guards.1
    obtain ⟨_,_,pd,dd,sepD⟩ := NativeDomainOwners14.apartFrom_spec guards.2
    obtain ⟨_,_,rfl⟩ := NativeDomainOwners14.registered_slot ps
    obtain ⟨_,_,rfl⟩ := NativeDomainOwners14.registered_slot ss
    obtain ⟨_,_,rfl⟩ := NativeDomainOwners14.registered_slot pd
    obtain ⟨_,_,rfl⟩ := NativeDomainOwners14.registered_slot dd
    obtain ⟨⟨out,mem⟩,built,eq⟩ := Option.bind_eq_some_iff.mp ran
    cases eq
    unfold NativeConstants14.run at built
    obtain ⟨r,_,built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨items,_,built⟩ := Option.bind_eq_some_iff.mp built
    split at built
    · obtain ⟨array,_,normalized⟩ := Option.bind_eq_some_iff.mp built
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,freed⟩ := NativeNormalize14.run_spec normalized
      have kept := (NativeLoan14.free_spec freed.2).2.2.2 p.address (NativeDomainOwners14.apart_address sepS)
      have oneSlot := (NativeDomainOwners14.reserve_spec rs).2.2.2.2 p.address present
      have twoSlot := (NativeDomainOwners14.reserve_spec rt).2.2.2.2 p.address (oneSlot.symm ▸ present)
      exact ⟨kept.trans (twoSlot.trans oneSlot),NativeDomainOwners14.apart_address sepD⟩
    · contradiction
  · contradiction

private theorem prepared {s p mode index clip args}
    (ran : prepare s p mode index clip = some args) :
    Single args.state.owners args.accLoan ∧ Single args.state.owners args.domainLoan ∧
      NativeNormalize14.registered args.state.owners p = NativeNormalize14.registered s.owners p := by
  unfold prepare at ran
  obtain ⟨⟨arg,mem⟩,first,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨made,d⟩,built,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨own,install,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨one,stored,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨ready,g,ptr⟩,last,eq⟩ := Option.bind_eq_some_iff.mp ran
  cases eq
  have place := (NativeDomainOwners14.borrow_owner first).1
  have initial := issued_single first
  obtain ⟨a,live,sole⟩ := initial
  have present : mem.atAddress p.address ≠ none := by
    rw [← place]
    simp [(NativeLoan14.locateLoan_sound live).1]
  obtain ⟨same,away⟩ := made_slot built present
  have owned := (NativeDomainOwners14.borrowLocalFrom_spec last).1
  have shape := NativeDomainOwners14.ownLocal_frame install
  have oneShape := (NativeFrame14.init_storage stored).2.2
  have ptrPlace : ptr.place = d := by
    cases clip <;>
      simpa [oneShape,shape,NativeDomainOwners14.localFrame,NativeDomainOwners14.ownedAt,
        NativeFrame14.Cell.value,NativeDomainOwners14.domainLocal,NativeFrame14.setCell] using owned.symm
  unfold borrowLocalFrom at last
  obtain ⟨q,_,last⟩ := Option.bind_eq_some_iff.mp last
  obtain ⟨⟨lp,owners⟩,loan,last⟩ := Option.bind_eq_some_iff.mp last
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp last
  cases eq
  have qp := (NativeDomainOwners14.borrow_owner loan).1
  have elsewhere := (NativeFrameGuard14.borrow_shared_live loan).2.2
  have sameSlot : owners.atAddress p.address = mem.atAddress p.address :=
    (elsewhere p.address (by simpa only [qp.symm,ptrPlace] using away)).trans same
  have region := (NativeHeapGuard14.registered_frame sameSlot).trans
    ((NativeDomainOwners14.borrow_owner first).2 p)
  exact ⟨Single.frame ⟨a,live,sole⟩ (place.symm ▸ sameSlot),issued_single loan,region⟩

theorem single {s p mode index clip args}
    (ran : prepare s p mode index clip = some args) :
    Single args.state.owners args.accLoan ∧ Single args.state.owners args.domainLoan :=
  ⟨(prepared ran).1,(prepared ran).2.1⟩

theorem acc_region {s p mode index clip args}
    (ran : prepare s p mode index clip = some args) :
    NativeNormalize14.registered args.state.owners p = NativeNormalize14.registered s.owners p :=
  (prepared ran).2.2

theorem operands {s p mode index clip args}
    (ran : prepare s p mode index clip = some args) :
    Single args.state.owners (args.left clip) ∧ Single args.state.owners (args.right clip) := by
  obtain ⟨acc,domain⟩ := single ran
  cases clip
  · exact ⟨domain,acc⟩
  · exact ⟨acc,domain⟩

end RegexRel.SourceMatch.Trust.NativeAlphabetLoans14
