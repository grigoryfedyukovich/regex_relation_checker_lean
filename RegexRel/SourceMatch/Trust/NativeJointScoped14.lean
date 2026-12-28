module

public import RegexRel.SourceMatch.Trust.NativeJointHandoff14
public import RegexRel.SourceMatch.Trust.NativeUseEmpty14

/-! Reclaim the contiguous field-loan history from an actual caller.
Both the emptiness switch and the transition test return their loan,
retain the set registry and leave every byte unchanged. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointScoped14

open NativeLoan14 (Place Pointer borrow)
open NativeNormalize14 (Memory registered)
open NativeDomainOwners14 (State releaseLocal)
open NativeParserStore14 (Arena)
open NativeJointCursor14 (Active reattach)
open NativeVecPayStore14 (Carries withArena)
open NativeMemberHistory14 (advanced)
open NativeMember14 (resumed)
open NativeMemberQuery14 (Ready Done)
open NativeUseEmpty14 (run Value returned)
open NativeClassEntry14 (Owned)
open MirFrame14 (Frame)

def replace (a : Arena) (t : State) : Arena := ⟨t,a.kept,a.limit⟩

structure Back (a : Arena) (t : State) (p : Place) : Prop where
  frame : NativeLoan14.PreservesElsewhere a.u.owners t.owners p.address
  carries : Carries a (replace a t)
  counter : t.owners.nextId = a.u.owners.nextId
  bytes : t.bytes = a.u.bytes
  regions : ∀ p, registered t.owners p = registered a.u.owners p

theorem Back.active {s : NativeVecPayStore14.State} {xs c loans gen t p}
    (h : Active s xs c loans gen) (back : Back s.arena t p) :
    Active (withArena s (replace s.arena t)) xs c loans gen :=
  reattach h (NativeJointHeap14.extend h.shared back.carries)

theorem closing {a : Arena} {p : Place} {ptr : Pointer} {m : Memory} {q t : State} {n : Nat}
    (v : a.Valid) (issued : borrow a.u.owners p.address p .shared = some (ptr,m))
    (effect : Done ⟨a.u.bytes,m⟩ q ptr n) (released : releaseLocal q ptr = some t)
    (other : NativeLoan14.PreservesElsewhere a.u.owners m p.address)
    (frame : NativeLoan14.PreservesElsewhere q.owners t.owners ptr.place.address)
    (heap : NativeHeapGuard14.Valid t.bytes t.owners a.kept)
    (fence : NativeSuffix14.Fence t.bytes t.owners a.kept a.limit) : Back a t p := by
  obtain ⟨old,found,written,_⟩ := effect.retired
  have exactM := (NativeCensusRegistry14.borrowed v.exact issued).1
  have exactQ := exactM.keep found written rfl effect.frame
  obtain ⟨post,exit,rfl⟩ := Option.map_eq_some_iff.mp released
  have all : ∀ p, registered post p = registered a.u.owners p := by
    intro u
    rw [NativeDomainOwners14.release_owner exit,← (NativeDomainOwners14.borrow_owner issued).2]
    by_cases same : u.address = ptr.place.address
    · change m.atAddress ptr.place.address = some old at found
      simp [registered,NativeLoan14.locate,same,written,found,advanced,NativeLoan14.place]
      split <;> rfl
    · exact NativeHeapGuard14.registered_frame (effect.frame u.address same)
  have counter : m.nextId = a.u.owners.nextId := by
    unfold borrow at issued
    obtain ⟨_,_,issued⟩ := Option.bind_eq_some_iff.mp issued
    split at issued <;> cases issued
    rfl
  have away : NativeLoan14.PreservesElsewhere a.u.owners post p.address := by
    intro u different
    have off : u ≠ ptr.place.address := by rw [(NativeDomainOwners14.borrow_owner issued).1]; exact different
    exact (frame u off).trans ((effect.frame u off).trans (other u different))
  refine ⟨away,⟨⟨heap,fence,NativeCensusRegistry14.release_exact exactQ exit⟩,le_rfl,
    fun u _ => congrFun effect.bytes u,fun _ h => h,
    fun u mem r reg => .inl ⟨mem,(all u).symm.trans reg⟩⟩,?_,effect.bytes,all⟩
  unfold NativeLoan14.release at exit
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp exit
  cases eq
  exact effect.counter.trans counter

end RegexRel.SourceMatch.Trust.NativeJointScoped14
