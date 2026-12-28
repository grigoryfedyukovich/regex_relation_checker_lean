module

public import RegexRel.SourceMatch.Trust.NativeMemberQuery14

/-! Run a sequence of native byte probes on the retained parser result
and return it unborrowed. The old parent and every temporary child are
retired, including when a later caller uses the owner again. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeMemberUse14

open NativeDomainOwners14 (State releaseLocal)
open NativeLoan14 (Pointer Place)
open NativeDotReturnEntry14 (Single)
open NativeClassEntry14 (Owned)
open NativeClassEnd14 (ReturnedClass)
open NativeClassDeliver14 (Delivered)
open NativeClassReplay14 (Caller Image)
open NativeClassOutcome14 (Reached)
open NativeClassScan14 (InputCell)
open NativeClassReuse14 (Held hold)
open NativeClassSurvivors14 (state mark owners Restored)
open NativeMemberQuery14 (Ready Done many issued)
open NativeHistory14 (Expired Future)
open NativeSuffix14 (Fence)
open NativeHeapGuard14 (Valid)
open NativeFrame14 (Region)
open RustIntervals (test)

structure Closed (s t : State) (places : List Place) (limit : Nat) (ptr : Pointer) : Prop where
  same : t.bytes = s.bytes
  counter : t.owners.nextId = s.owners.nextId
  retired : Expired t.owners ptr
  owned : Owned t.owners ptr.place
  future : Future s.owners t.owners
  heap : Valid t.bytes t.owners places
  fence : Fence t.bytes t.owners places limit
  frame : ∀ j, j ≠ ptr.place.address → t.owners.atAddress j = s.owners.atAddress j
  reads : ∀ p, t.read p = s.read p

theorem close {s : State} {ps : List Place} {limit : Nat} {ptr : Pointer} {rows : List Interval}
    (ready : Ready s ps limit ptr rows) (single : Single s.owners ptr) :
    ∃ t, releaseLocal s ptr = some t ∧ Closed s t ps limit ptr := by
  obtain ⟨a,located,stack⟩ := single
  obtain ⟨found,id,_⟩ := NativeLoan14.locateLoan_sound located
  let m := NativeLoan14.store s.owners ptr.place.address (some {a with stack := a.stack.tail})
  have released : NativeLoan14.release s.owners ptr.place.address ptr = some m := by
    simp [NativeLoan14.release,located,m]
  have ran : releaseLocal s ptr = some ⟨s.bytes,m⟩ := by simp [releaseLocal,released]
  have regions := NativeDomainOwners14.release_owner released
  have unchanged := NativeDomainOwners14.releaseLocal_effect ran
  have heap := ready.heap
  refine ⟨_,ran,⟨rfl,rfl,NativeHistory14.release_expired heap.registry released,
    ⟨{a with stack := a.stack.tail},?_,by simp [stack]⟩,NativeHistory14.released released,
    ⟨NativeRegistry14.release_valid heap.registry released,?_,?_⟩,
    ⟨?_,ready.fence.bytes,?_⟩,fun _ ne => NativeLoan14.store_elsewhere _ _ _ _ ne,
    unchanged.2⟩⟩
  · have ident : NativeLoan14.place ptr.place.address {a with stack := a.stack.tail} = ptr.place := id
    simp [NativeLoan14.locate,m,ident]
  · intro p mem
    obtain ⟨r,xs,reg,read⟩ := heap.live p mem
    exact ⟨r,xs,(regions p).trans reg,read⟩
  · intro p pm q qm ne r v rp rq
    exact heap.separated p pm q qm ne r v ((regions p).symm.trans rp) ((regions q).symm.trans rq)
  · intro j high
    have ne : j ≠ ptr.place.address := by
      intro eq
      subst j
      rw [ready.fence.memory _ high] at found
      contradiction
    exact (NativeLoan14.store_elsewhere _ _ _ _ ne).trans (ready.fence.memory _ high)
  · intro p mem r reg
    exact ready.fence.bounds p mem r ((regions p).symm.trans reg)

theorem still_single {s t : State} {ptr : Pointer} {n : Nat}
    (single : Single s.owners ptr) (done : Done s t ptr n) : Single t.owners ptr := by
  obtain ⟨a,located,stack⟩ := single
  obtain ⟨found,id,top⟩ := NativeLoan14.locateLoan_sound located
  obtain ⟨b,old,next,_⟩ := done.retired
  cases Option.some.inj (found.symm.trans old)
  have same : NativeLoan14.place ptr.place.address (NativeMemberHistory14.advanced a n) = ptr.place := id
  have head : (NativeMemberHistory14.advanced a n).stack.head? = some ptr.loan := top
  exact ⟨NativeMemberHistory14.advanced a n,by simp [NativeLoan14.locateLoan,NativeLoan14.locate,next,same,head],stack⟩

def useResult (s : State) (ptr : Pointer) (letters : List Scalar) : Option (List Bool × State) := do
  let (answers,checked) ← many ptr s letters
  let released ← releaseLocal checked ptr
  return (answers,released)

theorem use_exact {s : State} {ps : List Place} {limit : Nat} {ptr : Pointer} {rows : List Interval}
    (ready : Ready s ps limit ptr rows) (single : Single s.owners ptr) (letters : List Scalar) :
    ∃ checked t, useResult s ptr letters = some (letters.map (test rows),t) ∧
      Done s checked ptr (issued rows letters) ∧ Closed checked t ps limit ptr ∧
      Future s.owners t.owners ∧
      ∀ a, s.owners.atAddress ptr.place.address = some a → ∀ i, i < issued rows letters →
        Expired t.owners (NativeMemberQuery14.child ptr (a.nextLoan+i)) := by
  obtain ⟨checked,ran,after,done⟩ := NativeMemberQuery14.repeated ready letters
  obtain ⟨t,release,post⟩ := close after (still_single single done)
  refine ⟨checked,t,by simp [useResult,ran,release],done,post,done.future.trans post.future,?_⟩
  intro a original i used
  obtain ⟨b,before,_,expired⟩ := done.retired
  cases Option.some.inj (original.symm.trans before)
  exact (expired i used).later post.future

theorem single_held {c : Caller} {d : Delivered} {cap : Nat} {f : Region} {ptr : Pointer} {next : Caller}
    (issued : hold c d cap f = some (ptr,next)) : Single next.u.owners ptr := by
  unfold hold at issued
  obtain ⟨⟨arg,owners⟩,borrowed,eq⟩ := Option.bind_eq_some_iff.mp issued
  cases eq
  exact NativeAlphabetLoans14.issued_single borrowed

theorem retained {im : Image raw manifest} {a r start owner c m input mode}
    {last : InputCell} {stop : Nat} {d : Delivered}
    {ptr : Pointer} {next : Caller} {result : ReturnedClass} {cap : Nat} {f : Region}
    (valid : NativeClassReplay14.Ready c)
    (history : Reached im m a r start owner c input mode (.ok last stop d))
    (issued : hold c d cap f = some (ptr,next)) (held : Held c d ptr next)
    (later : Restored next result) (letters : List Scalar) :
    ∃ rows checked t, d.out.state.read d.result = some rows ∧
      useResult (state result) ptr letters = some (letters.map (test rows),t) ∧
      Done (state result) checked ptr (NativeMemberQuery14.issued rows letters) ∧
      Closed checked t (owners next result) (mark result) ptr ∧
      Future c.u.owners t.owners ∧ Owned t.owners d.result := by
  obtain ⟨rows,read,shape⟩ := NativeClassAccess14.projection valid history
  have mem : ptr.place ∈ next.kept := by simp [held.kept,held.place]
  have present : ptr.place ∈ owners next result := by
    cases result <;> simp [owners,mem]
  obtain ⟨live,same⟩ := later.loans.shared mem held.live
  have single := (single_held issued).frame (later.loans.slots ptr.place mem)
  have ready : Ready (state result) (owners next result) (mark result) ptr rows :=
    ⟨later.heap,later.fence,present,live,by rw [same,held.view,read],shape.2⟩
  obtain ⟨checked,t,ran,done,closed,future,_⟩ := use_exact ready single letters
  exact ⟨rows,checked,t,read,ran,done,closed,held.future.trans (later.future.trans future),
    held.place ▸ closed.owned⟩

end RegexRel.SourceMatch.Trust.NativeMemberUse14
