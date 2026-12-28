module

public import RegexRel.SourceMatch.Trust.NativePartition14
public import RegexRel.SourceMatch.Trust.NativeClassAccess14

/-! A completed partition query closes one or two child loans. The
registry retains their tokens in its history while leaving the caller's
parent reference live and every decoded interval unchanged. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeMemberHistory14

open NativeMember14 (resumed)
open NativeLoan14 (Allocation Pointer Place store store_here store_elsewhere)
open NativeSet14 (Region)
open NativeNormalize14 (Memory registered)
open NativeFrameGuard14 (LiveShared)
open NativeHistory14 (Future Expired)
open NativeRegistry14 (Retired)
open NativeSuffix14 (Fence)
open NativeHeapGuard14 (Valid)
open MirIntervalBytes14 (Heap)

def advanced (a : Allocation Region) (n : Nat) : Allocation Region :=
  {a with nextLoan := a.nextLoan+n}

variable {m : Memory} {address : Nat} {a : Allocation Region}

theorem registry (valid : NativeRegistry14.Valid m) (found : m.atAddress address = some a) (n : Nat) :
    NativeRegistry14.Valid (resumed m address a n) := by
  refine ⟨NativeLoan14.existing_store_idsValid valid.1 found (new := advanced a n) rfl,?_⟩
  intro k b slot
  by_cases eq : k = address
  · subst k
    rw [resumed,store_here] at slot
    cases slot
    refine ⟨?_,(valid.2 _ _ found).2⟩
    intro l mem
    exact Nat.lt_of_lt_of_le (NativeRegistry14.loan_lt_nextLoan valid found mem) (Nat.le_add_right _ n)
  · rw [resumed,store_elsewhere _ _ _ _ eq] at slot
    exact valid.2 k b slot

theorem future (found : m.atAddress address = some a) (n : Nat) :
    Future m (resumed m address a n) := by
  apply NativeHistory14.transition found (b := advanced a n)
  exact ⟨rfl,Nat.le_refl _,fun _ _ h => ⟨Nat.lt_of_lt_of_le h.1 (Nat.le_add_right _ n),h.2⟩⟩

theorem regions (found : m.atAddress address = some a) (n : Nat) (p : Place) :
    registered (resumed m address a n) p = registered m p := by
  by_cases eq : p.address = address
  · simp [registered,NativeLoan14.locate,resumed,eq,found,store_here,NativeLoan14.place]
    split <;> rfl
  · exact NativeHeapGuard14.registered_frame (store_elsewhere _ _ _ _ eq)

theorem parent (found : m.atAddress address = some a) (n : Nat) {ptr : Pointer}
    (live : LiveShared m ptr) : LiveShared (resumed m address a n) ptr := by
  by_cases eq : ptr.place.address = address
  · obtain ⟨kind,value,read⟩ := live
    refine ⟨kind,value,?_⟩
    simp [NativeLoan14.read,NativeLoan14.locateLoan,NativeLoan14.locate,resumed,eq,found,
      store_here,NativeLoan14.place] at read ⊢
    split_ifs at read ⊢ <;> simp_all
    split_ifs at read ⊢ <;> simp_all
  · exact live.memory (store_elsewhere _ _ _ _ eq)

theorem expired (valid : NativeRegistry14.Valid m) (found : m.atAddress address = some a)
    (n i : Nat) (used : i < n) :
    Expired (resumed m address a n)
      ⟨NativeLoan14.place address a,⟨a.nextLoan+i,.shared⟩⟩ := by
  refine ⟨NativeRegistry14.id_lt_nextId valid found,?_⟩
  intro b slot _
  change (resumed m address a n).atAddress address = some b at slot
  rw [resumed,store_here] at slot
  cases slot
  refine Or.inr ⟨rfl,?_⟩
  change a.nextLoan+i < a.nextLoan+n ∧ a.nextLoan+i ∉ a.stack.map MirBorrow14.Loan.token
  refine ⟨by omega,?_⟩
  intro mem
  obtain ⟨loan,active,same⟩ := List.mem_map.mp mem
  have below := NativeRegistry14.loan_lt_nextLoan valid found active
  omega

theorem heap {bytes : Heap} {kept : List Place}
    (valid : Valid bytes m kept) (found : m.atAddress address = some a) (n : Nat) :
    Valid bytes (resumed m address a n) kept := by
  refine ⟨registry valid.registry found n,?_,?_⟩
  · intro p mem
    rw [regions found]
    exact valid.live p mem
  · intro p pm q qm ne r s rp rq
    rw [regions found] at rp rq
    exact valid.separated p pm q qm ne r s rp rq

theorem fence {bytes : Heap} {kept : List Place} {limit : Nat}
    (before : Fence bytes m kept limit) (found : m.atAddress address = some a) (n : Nat) :
    Fence bytes (resumed m address a n) kept limit := by
  refine ⟨?_,before.bytes,?_⟩
  · intro k high
    have ne : k ≠ address := by
      intro same
      subst k
      rw [before.memory _ high] at found
      contradiction
    exact (store_elsewhere _ _ _ _ ne).trans (before.memory k high)
  · intro p mem r reg
    rw [regions found] at reg
    exact before.bounds p mem r reg

end RegexRel.SourceMatch.Trust.NativeMemberHistory14
