module

public import RegexRel.SourceMatch.Trust.NativeUseSearchPrepare14
public import RegexRel.SourceMatch.Trust.NativeUseSearchRegister14

/-! Retire the representative scratch reservation when leaving the
    inner search loop. The descriptor supplies the allocation base
    and capacity. Character values require no per-element destructor. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchDrop14

open NativeLoan14 (Place)
open NativeNormalize14 (registered footprint)
open NativeParserStore14 (Arena)
open NativeUseSearchMemory14 (clear)
open NativeUseSearchQueue14 (WordAt)

def retire (a : Arena) (mark : Nat) : Arena :=
  NativeJointGraphHeap14.alter a (clear a.u.bytes mark (a.limit-mark)) mark

def drop (a : Arena) (mark base : Nat) : Option Arena := do
  let backing ← NativeReceiverBytesLayout14.readWord a.u.bytes base
  let capacity ← NativeReceiverBytesLayout14.readWord a.u.bytes (base+16)
  guard (mark ≤ base ∧ backing = base+32 ∧ backing+4*capacity = a.limit)
  return retire a mark

structure Scratch (a : Arena) (mark base capacity : Nat) : Prop where
  buffer : WordAt a.u.bytes base (base+32)
  capacityWord : WordAt a.u.bytes (base+16) capacity
  begins : mark ≤ base
  ends : base+32+4*capacity = a.limit
  memory : ∀ p, mark ≤ p → a.u.owners.atAddress p = none
  bounds : ∀ owner ∈ a.kept, ∀ r, registered a.u.owners owner = some r →
    owner.address+24 ≤ mark ∧ r.data+8*r.capacity ≤ mark

theorem below_frame {a : Arena} {mark p : Nat} (below : p < mark) :
    (retire a mark).u.bytes p = a.u.bytes p :=
  NativeUseSearchMemory14.clear_outside (Or.inl below)

theorem blank {a : Arena} {mark p : Nat} (high : mark ≤ p) (valid : a.Valid) :
    (retire a mark).u.bytes p = none := by
  by_cases inside : p < a.limit
  · exact NativeUseSearchMemory14.clear_inside ⟨high,by omega⟩
  · exact (NativeUseSearchMemory14.clear_outside (Or.inr (by omega))).trans
      (valid.fence.bytes p (Nat.le_of_not_gt inside))

theorem drop_exact {a : Arena} {mark base capacity : Nat} (valid : a.Valid)
    (scratch : Scratch a mark base capacity) :
    drop a mark base = some (retire a mark) ∧ (retire a mark).Valid ∧
      (retire a mark).kept = a.kept ∧ (retire a mark).u.owners = a.u.owners ∧
      (∀ p, p < mark → (retire a mark).u.bytes p = a.u.bytes p) ∧
      ∀ p, mark ≤ p → (retire a mark).u.bytes p = none := by
  have stable : NativeJointGraphHeap14.Stable a (retire a mark).u.bytes := by
    intro owner member r reg p live
    obtain ⟨head,body⟩ := scratch.bounds owner member r reg
    unfold footprint at live
    exact below_frame (by omega)
  have heap := NativeHeapGuard14.preserve valid.heap valid.heap.registry (fun _ _ => rfl) stable
  exact ⟨by simp [drop,scratch.buffer.loaded,scratch.capacityWord.loaded,scratch.begins,scratch.ends,guard],
    ⟨heap,⟨scratch.memory,fun _ high => blank high valid,scratch.bounds⟩,valid.exact⟩,
    rfl,rfl,fun _ below => below_frame below,fun _ high => blank high valid⟩

theorem state_kept {query : RustSearchMachine.Query}
    {a : Arena} {mark : Nat} {l : NativeUseSearchCommit14.Layout}
    {q : NativeUseSearchQueue14.Descriptor} {addresses : List Nat} {store : RustSearchStorage.Store query}
    (state : NativeUseSearchCommitGrowth14.StateAt a.u l q addresses store)
    (below : ∀ p, NativeUseSearchRegister14.StateByte a.u l q addresses query p → p < mark) :
    NativeUseSearchCommitGrowth14.StateAt (retire a mark).u l q addresses store :=
  NativeUseSearchRegister14.state_frame state (fun p needed => below_frame (below p needed))

end RegexRel.SourceMatch.Trust.NativeUseSearchDrop14
