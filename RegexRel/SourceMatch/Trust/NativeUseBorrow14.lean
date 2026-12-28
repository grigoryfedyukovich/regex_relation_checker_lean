module

public import RegexRel.SourceMatch.Trust.NativeMemberUse14

/-! Open a lexical CharSet borrow from an already initialized caller owner.
The caller keeps the same bytes and the same allocation identities as the
partition service runs and releases the temporary references. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseBorrow14

open NativeDomainOwners14 (State releaseLocal)
open NativeLoan14 (Place Pointer borrow)
open NativeClassEntry14 (Owned)
open NativeHeapGuard14 (Valid)
open NativeSuffix14 (Fence)
open NativeHistory14 (Future Expired)
open NativeMemberQuery14 (Ready Done count child query)
open NativeMemberUse14 (Closed)
open NativeNormalize14 (registered)
open NativeFrameGuard14 (LiveShared)
open NativeSharedState14 (readShared)

theorem read_project (s : State) (p : Place) :
    (NativeNormalize14.read s.bytes s.owners p).map (List.map MirNormalization14.project) =
      s.read p := by
  cases h : registered s.owners p <;>
    simp [NativeNormalize14.read, State.read, State.slot, h,
      NativeDomain14.values, NativeDomain14.fetch]

structure Restored (s t : State) (places : List Place) (limit : Nat) : Prop where
  bytes : t.bytes = s.bytes
  counter : t.owners.nextId = s.owners.nextId
  future : Future s.owners t.owners
  heap : Valid t.bytes t.owners places
  fence : Fence t.bytes t.owners places limit
  reads : ∀ p, t.read p = s.read p
  unborrowed : ∀ p, Owned s.owners p → Owned t.owners p
  otherLoans : ∀ q, LiveShared s.owners q →
    LiveShared t.owners q ∧ readShared t.bytes t.owners q = readShared s.bytes s.owners q

theorem Restored.refl {s : State} {places : List Place} {limit : Nat} (heap : Valid s.bytes s.owners places) (fence : Fence s.bytes s.owners places limit) :
    Restored s s places limit :=
  ⟨rfl, rfl, Future.refl _, heap, fence, fun _ => rfl, fun _ owned => owned,
    fun _ live => ⟨live,rfl⟩⟩

theorem Restored.trans {s t u : State} {places : List Place} {limit : Nat} (first : Restored s t places limit) (second : Restored t u places limit) :
    Restored s u places limit := by
  refine ⟨second.bytes.trans first.bytes, second.counter.trans first.counter,
    first.future.trans second.future, second.heap, second.fence,
    fun p => (second.reads p).trans (first.reads p),
    fun p own => second.unborrowed p (first.unborrowed p own), ?_⟩
  intro q live
  obtain ⟨mid,read⟩ := first.otherLoans q live
  obtain ⟨last,same⟩ := second.otherLoans q mid
  exact ⟨last,same.trans read⟩

theorem open_exact {s : State} {ps : List Place} {limit : Nat} {p : Place} {rows : List Interval}
    (heap : Valid s.bytes s.owners ps) (fence : Fence s.bytes s.owners ps limit)
    (tracked : p ∈ ps) (own : Owned s.owners p) (read : s.read p = some rows)
    (norm : RustIntervals.Normalized rows) :
    ∃ ptr m, borrow s.owners p.address p .shared = some (ptr,m) ∧ ptr.place = p ∧
      Ready ⟨s.bytes,m⟩ ps limit ptr rows ∧
      NativeDotReturnEntry14.Single m ptr ∧
      m.nextId = s.owners.nextId ∧
      NativeLoan14.PreservesElsewhere s.owners m p.address := by
  obtain ⟨r,xs,reg,decoded⟩ := heap.live p tracked
  obtain ⟨a,located,empty⟩ := own
  have payload : a.payload = some r := by simpa [registered,located] using reg
  let ptr := NativeLoan14.issue p.address a .shared
  let m := NativeLoan14.store s.owners p.address (some (NativeLoan14.push a .shared))
  have issued : borrow s.owners p.address p .shared = some (ptr,m) := by
    simp [borrow, located, empty, payload, ptr, m]
  obtain ⟨place,regions⟩ := NativeDomainOwners14.borrow_owner issued
  obtain ⟨_,active,other⟩ := NativeFrameGuard14.borrow_shared_live issued
  have nextHeap := NativeHeapGuard14.preserve heap (NativeRegistry14.borrow_valid heap.registry issued)
    (fun q _ => regions q) (fun _ _ _ _ _ _ => rfl)
  have found := (NativeLoan14.locate_sound located).1
  have nextFence : Fence s.bytes m ps limit := by
    refine ⟨?_, fence.bytes, fun q h r reg => fence.bounds q h r ((regions q).symm.trans reg)⟩
    intro j high
    have away : j ≠ p.address := by
      intro eq
      subst j
      rw [fence.memory _ high] at found
      contradiction
    exact (other j away).trans (fence.memory _ high)
  refine ⟨ptr,m,issued,place,⟨nextHeap,nextFence,place.symm ▸ tracked,active,?_,norm⟩,
    NativeAlphabetLoans14.issued_single issued,rfl,other⟩
  rw [NativeSharedState14.readShared_eq active, place]
  unfold NativeNormalize14.read
  rw [regions p]
  exact (read_project s p).trans read

structure Scoped (s t : State) (places : List Place) (limit : Nat)
    (p : Place) (ptr : Pointer) (n : Nat) : Prop where
  restored : Restored s t places limit
  address : ptr.place = p
  retired : Expired t.owners ptr
  children : ∃ a, s.owners.atAddress p.address = some a ∧
    ∀ i, i < n → Expired t.owners (child ptr (a.nextLoan + 1 + i))
  elsewhere : NativeLoan14.PreservesElsewhere s.owners t.owners p.address

theorem query_exact {s : State} {ps : List Place} {limit : Nat} {p : Place} {rows : List Interval}
    (heap : Valid s.bytes s.owners ps) (fence : Fence s.bytes s.owners ps limit)
    (tracked : p ∈ ps) (own : Owned s.owners p) (read : s.read p = some rows)
    (norm : RustIntervals.Normalized rows) (letter : Scalar) :
    ∃ ptr m checked t,
      borrow s.owners p.address p .shared = some (ptr,m) ∧
      query ⟨s.bytes,m⟩ ptr letter = some (RustIntervals.test rows letter, checked) ∧
      releaseLocal checked ptr = some t ∧ Scoped s t ps limit p ptr (count rows letter) := by
  obtain ⟨ptr,m,issued,place,ready,single,counter,other⟩ :=
    open_exact heap fence tracked own read norm
  obtain ⟨checked,ran,next,done⟩ := NativeMemberQuery14.one ready letter
  obtain ⟨t,released,closed⟩ := NativeMemberUse14.close next (NativeMemberUse14.still_single single done)
  have bytes := closed.same.trans done.bytes
  have allReads (q : Place) : t.read q = s.read q := by
    rw [closed.reads q]
    have borrowedRegions := (NativeDomainOwners14.borrow_owner issued).2
    obtain ⟨a,found,written,_⟩ := done.retired
    change m.atAddress ptr.place.address = some a at found
    have reg : ∀ q, registered checked.owners q = registered m q := by
      intro q
      by_cases same : q.address = ptr.place.address
      · simp [registered, NativeLoan14.locate, same, written, found,
          NativeMemberHistory14.advanced, NativeLoan14.place]; split <;> rfl
      · exact NativeHeapGuard14.registered_frame (done.frame _ same)
    simp [State.read, State.slot, done.bytes, reg q, borrowedRegions q]
  have elsewhere (j : Nat) (away : j ≠ p.address) : t.owners.atAddress j = s.owners.atAddress j := by
    have otherAddress : j ≠ ptr.place.address := by simpa [place] using away
    exact (closed.frame j otherAddress).trans ((done.frame j otherAddress).trans (other j away))
  have finalOwned : Owned t.owners p := place ▸ closed.owned
  have ownAt (q : Place) (owned : Owned s.owners q) : Owned t.owners q := by
    by_cases same : q.address = p.address
    · obtain ⟨b,located,_⟩ := own
      obtain ⟨d,prior,_⟩ := owned
      obtain ⟨bf,bp⟩ := NativeLoan14.locate_sound located
      obtain ⟨df,dq⟩ := NativeLoan14.locate_sound prior
      rw [same,bf] at df
      cases Option.some.inj df
      rw [same,bp] at dq
      exact dq ▸ finalOwned
    · exact owned.frame (elsewhere q.address same)
  have loans (q : Pointer) (live : LiveShared s.owners q) :
      LiveShared t.owners q ∧ readShared t.bytes t.owners q = readShared s.bytes s.owners q := by
    obtain ⟨a,located,empty⟩ := own
    obtain ⟨b,_,found,_,head,_⟩ := live.locate
    have away : q.place.address ≠ p.address := by
      intro eq
      rw [eq,(NativeLoan14.locate_sound located).1] at found
      cases Option.some.inj found
      simp [empty] at head
    have agrees := elsewhere q.place.address away
    refine ⟨live.memory agrees,?_⟩
    rw [bytes, NativeSharedState14.readShared_eq (live.memory agrees), NativeSharedState14.readShared_eq live]
    simp [NativeNormalize14.read, NativeHeapGuard14.registered_frame agrees]
  refine ⟨ptr,m,checked,t,issued,ran,released,
    ⟨⟨bytes,closed.counter.trans (done.counter.trans counter),
      (NativeHistory14.borrowed issued).trans (done.future.trans closed.future),
      closed.heap,closed.fence,allReads,ownAt,loans⟩,
      place,closed.retired,?_,elsewhere⟩⟩
  obtain ⟨a,located,empty⟩ := own
  have found := (NativeLoan14.locate_sound located).1
  have pay : a.payload.isSome = true := by
    obtain ⟨r,_,reg,_⟩ := heap.live p tracked
    have payload : a.payload = some r := by simpa [registered,located] using reg
    simp [payload]
  simp [borrow,located,empty,pay] at issued
  obtain ⟨_,rfl⟩ := issued
  obtain ⟨b,old,_,spent⟩ := done.retired
  rw [place,NativeLoan14.store_here] at old
  cases Option.some.inj old
  exact ⟨a,found,fun i hi => (spent i hi).later closed.future⟩

end RegexRel.SourceMatch.Trust.NativeUseBorrow14
