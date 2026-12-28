module

public import RegexRel.SourceMatch.Trust.NativeJointScoped14

/-! Upgrade the matcher return invariant to the exact census required
by the shared caller. No live slot can appear outside the prior list:
the counter did not advance and every former address is still occupied.
The immutable header bytes fix both data pointer and capacity. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointRestore14

open NativeDomainOwners14 (State)
open NativeLoan14 (Place place)
open NativeNormalize14 (registered)
open NativeCensusRegistry14 (Exact current)
open NativeUseBorrow14 (Restored)
open NativeParserStore14 (Arena)
open NativeJointScoped14 (replace)
open NativeVecPayStore14 (Carries withArena)
open NativeJointCursor14 (Active reattach)

variable {a : Arena} {t : State}

theorem table (v : a.Valid) (post : Restored a.u t a.kept a.limit) :
    Exact t.owners a.kept := by
  have kept (p : Place) (mem : p ∈ a.kept) : current t.owners p.address = some p := by
    obtain ⟨_,_,reg,_⟩ := post.heap.live p mem
    obtain ⟨alloc,located,_⟩ := NativeHeapGuard14.locate_registered reg
    obtain ⟨slot,id⟩ := NativeLoan14.locate_sound located
    simp [current,slot,id]
  refine ⟨v.exact.distinct,fun p => ⟨kept p,?_⟩⟩
  intro here
  obtain ⟨alloc,present,_⟩ := Option.map_eq_some_iff.mp here
  have low := NativeRegistry14.id_lt_nextId post.heap.registry present
  rw [post.counter] at low
  obtain ⟨prior,old,_⟩ := post.future.origin _ _ present low
  have mem := v.exact.slot old
  have eq := Option.some.inj ((kept _ mem).symm.trans here)
  exact eq ▸ mem

theorem region (v : a.Valid) (post : Restored a.u t a.kept a.limit)
    (p : Place) (mem : p ∈ a.kept) :
    registered t.owners p = registered a.u.owners p := by
  obtain ⟨old,_,first,loaded⟩ := v.heap.live p mem
  obtain ⟨now,_,second,read⟩ := post.heap.live p mem
  rw [post.bytes] at read
  obtain ⟨before,head,_,_⟩ := NativeSet14.read_spec loaded
  obtain ⟨after,head',_,_⟩ := NativeSet14.read_spec read
  have same := Option.some.inj (head'.symm.trans head)
  have capacity := congrArg VecHeader14.Header.capacity same
  have data := congrArg VecHeader14.Header.data same
  rw [first,second]
  cases old
  cases now
  simp only [NativeSet14.descriptor,NativeSet14.current] at before after capacity data
  simp [capacity,data,before.1,after.1,before.2.1,after.2.1,before.2.2.1,after.2.2.1]

theorem carries (v : a.Valid) (post : Restored a.u t a.kept a.limit) :
    Carries a (replace a t) := by
  exact ⟨⟨post.heap,post.fence,table (a := a) v post⟩,le_rfl,fun j _ => congrFun post.bytes j,
    fun _ h => h,fun p mem _ reg => .inl ⟨mem,(region v post p mem).symm.trans reg⟩⟩

theorem active {s : NativeVecPayStore14.State} {xs c loans gen}
    (h : Active s xs c loans gen)
    (post : Restored s.arena.u t s.arena.kept s.arena.limit) :
    Active (withArena s (replace s.arena t)) xs c loans gen :=
  reattach h (NativeJointHeap14.extend h.shared (carries h.shared.storage.census post))

end RegexRel.SourceMatch.Trust.NativeJointRestore14
