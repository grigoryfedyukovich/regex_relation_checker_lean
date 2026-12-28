module

public import RegexRel.SourceMatch.Trust.NativeJointMove14
public import RegexRel.SourceMatch.Trust.NativeUseAdvance14

/-! A transition has a 24-byte Vec header followed by the target word.
The existing interval payload precedes the fresh slot. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointEdgeStore14

open NativeDomainOwners14 (State)
open NativeLoan14 (Place)
open NativeNormalize14 (registered footprint view)
open NativeHeapGuard14 (fresh checkedAllocatePublish)
open NativeSet14 (Region)
open MirIntervalBytes14 (Heap writeBytes write_noninterference read_written)
open VecHeader14 (encodeWord)
open NativeJointMove14 (Space)
open NativeCensus14 (Valid)
open MirNormalization14 (WordInterval)

def setTarget (s : State) (address dst : Nat) : State :=
  ⟨writeBytes s.bytes (address+24) (encodeWord dst),s.owners⟩

theorem word {s : State} {address dst : Nat} (width : dst < 2^64) :
    NativeUseAdvance14.target (setTarget s address dst) address = some dst := by
  change (MirIntervalBytes14.readBytes (writeBytes _ _ _) _ (encodeWord dst).length).bind _ = _
  rw [read_written]
  exact VecHeader14.word_roundtrip dst width

theorem away (s : State) (address dst : Nat) {j : Nat}
    (outside : j < address+24 ∨ address+32 ≤ j) :
    (setTarget s address dst).bytes j = s.bytes j :=
  write_noninterference s.bytes (address+24) j (encodeWord dst) outside

theorem kept {s : State} {ps : List Place} {address : Nat} (dst : Nat)
    (v : Valid s.bytes s.owners ps (address+24)) :
    Valid (setTarget s address dst).bytes s.owners ps (address+32) ∧
    ∀ p (_tracked : p ∈ ps), (setTarget s address dst).read p = s.read p := by
  have same (p : Place) (mem : p ∈ ps) (r : Region) (reg : registered s.owners p = some r)
      (j : Nat) (inside : footprint p r j) : (setTarget s address dst).bytes j = s.bytes j := by
    obtain ⟨head,data⟩ := v.fence.bounds p mem r reg
    exact away _ _ _ (.inl (by unfold footprint at inside; omega))
  have larger := v.fence.advance (show address+24 ≤ address+32 by omega)
  refine ⟨⟨⟨v.heap.registry,?_,v.heap.separated⟩,
    ⟨larger.memory,fun j high => (away _ _ _ (.inr high)).trans (larger.bytes _ high),
      larger.bounds⟩,v.exact⟩,?_⟩
  · intro p mem
    obtain ⟨r,xs,reg,loaded⟩ := v.heap.live p mem
    exact ⟨r,xs,reg,NativeHeapGuard14.read_frame loaded (same p mem r reg)⟩
  · intro p mem
    obtain ⟨r,xs,reg,loaded⟩ := v.heap.live p mem
    have hit := NativeHeapGuard14.read_frame loaded (same p mem r reg)
    rw [State.read_words,State.read_words]
    change (NativeNormalize14.read (setTarget s address dst).bytes s.owners p).map _ = _
    simp [NativeNormalize14.read,reg,hit,loaded]

theorem placed {s t : State} {ps : List Place} {p : Place} {r : Region}
    {limit address : Nat} {xs : List WordInterval}
    (v : Valid s.bytes s.owners ps limit)
    (room : Space limit address) (bound : r.data + 8*r.capacity ≤ limit)
    (ran : checkedAllocatePublish s.bytes s.owners ps address r.data r.capacity xs =
      some (p,t.bytes,t.owners)) :
    p = ⟨address,s.owners.nextId,0⟩ ∧ t.owners.nextId = s.owners.nextId + 1 ∧
    registered t.owners p = some (fresh s.owners r.data r.capacity) ∧
    Valid t.bytes t.owners (p :: ps) (address+24) ∧
    NativeLoan14.PreservesElsewhere s.owners t.owners address := by
  obtain ⟨_,allocated⟩ := NativeHeapGuard14.checked_allocatePublish_spec ran
  unfold NativeHeapGuard14.allocatePublish at allocated
  obtain ⟨⟨q,m⟩,claimed,tail⟩ := Option.bind_eq_some_iff.mp allocated
  obtain ⟨h,_,eq⟩ := Option.bind_eq_some_iff.mp tail
  change some (q,h,m) = some (p,t.bytes,t.owners) at eq
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq) |>.imp_right Prod.mk.inj
  obtain ⟨_,who,_,next,frame⟩ := NativeLoan14.allocate_spec claimed
  have reg := NativeHeapGuard14.allocate_registered claimed
  obtain ⟨valid,_,_,old,bytes⟩ := NativeHeapGuard14.checked_extend v.heap ran
  have le := room.above
  refine ⟨who,next,reg,⟨valid,⟨?_,?_,?_⟩,(NativeCensus14.checked_exact v.exact ran).1⟩,frame⟩
  · intro j high
    rw [frame _ (by omega)]
    exact v.fence.memory _ (by omega)
  · intro j high
    rw [bytes j]
    · exact v.fence.bytes _ (by omega)
    · simp only [who,footprint,fresh]
      omega
  · intro w mem z known
    rcases List.mem_cons.mp mem with eq | prior
    · subst w
      cases Option.some.inj (reg.symm.trans known)
      simp only [who,fresh]
      omega
    · obtain ⟨head,data⟩ := v.fence.bounds w prior z ((old w prior).1.symm.trans known)
      exact ⟨by omega,by omega⟩

end RegexRel.SourceMatch.Trust.NativeJointEdgeStore14
