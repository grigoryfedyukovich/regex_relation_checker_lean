module

public import RegexRel.SourceMatch.Trust.NativeUseClone14
public import RegexRel.SourceMatch.Trust.NativeJointLabel14

/-! Keep the exact live allocation census across the field loan,
fresh clone placement and loan release. The copied label and all
parts records remain readable on the same heap. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointCloneCarry14

open NativeLoan14 (Pointer Place reborrowShared release)
open NativeNormalize14 (Memory registered footprint)
open NativeDomainOwners14 (State)
open NativeUseClone14 (Copy Copied copy)
open NativeParserStore14 (Arena)
open NativeVecPayStore14 (Carries)
open NativeCensusRegistry14 (Exact)
open NativeSuffix14 (header data endAddress)
open NativeHeapGuard14 (checkedAllocatePublish)
open NativeCoexist14 (Keeps)
open MirNormalization14 (WordInterval)
open MirIntervalBytes14 (Heap)

def arena (ps : List Place) (out : Copy) : Arena :=
  ⟨out.state,out.owner :: ps,out.frontier⟩

private theorem field {m locked : Memory} {ptr child : Pointer}
    (issued : reborrowShared m ptr.place.address ptr = some (child,locked)) :
    ∀ q, registered locked q = registered m q := by
  unfold reborrowShared at issued
  obtain ⟨a,located,issued⟩ := Option.bind_eq_some_iff.mp issued
  split at issued
  · cases issued
    have found := (NativeLoan14.locateLoan_sound located).1
    intro q
    by_cases here : q.address = ptr.place.address
    · simp [registered,NativeLoan14.locate,here,found,NativeLoan14.place,NativeLoan14.push]
      split <;> rfl
    · simp [registered,NativeLoan14.locate,here]
  · contradiction

private theorem closed {m t : Memory} {address : Nat} {ptr : Pointer}
    (ran : release m address ptr = some t) :
    ∀ q, registered t q = registered m q := by
  unfold release at ran
  obtain ⟨a,found,ran⟩ := Option.bind_eq_some_iff.mp ran
  cases ran
  have stored := (NativeLoan14.locateLoan_sound found).1
  intro q
  by_cases here : q.address = address
  · simp [registered,NativeLoan14.locate,here,stored,NativeLoan14.place]
    split <;> rfl
  · simp [registered,NativeLoan14.locate,here]

private theorem placed {h out : Heap} {m after : Memory} {ps : List Place}
    {index limit : Nat} {p : Place} {xs : List WordInterval}
    (valid : NativeHeapGuard14.Valid h m ps) (exactly : Exact m ps)
    (above : limit ≤ header index)
    (ran : checkedAllocatePublish h m ps (header index) (data index) xs.length xs =
      some (p,out,after)) :
    Exact after (p :: ps) ∧ Keeps limit h out ∧
      (∀ q ∈ ps, registered after q = registered m q) ∧
      (∀ r, registered after p = some r → ∀ j, footprint p r j → limit ≤ j) := by
  obtain ⟨_,loc,_,stable,_⟩ := NativeHeapGuard14.checked_extend valid ran
  obtain ⟨_,actual⟩ := NativeHeapGuard14.checked_allocatePublish_spec ran
  unfold NativeHeapGuard14.allocatePublish at actual
  obtain ⟨⟨q,t⟩,allocation,tail⟩ := Option.bind_eq_some_iff.mp actual
  obtain ⟨bytes,wrote,same⟩ := Option.bind_eq_some_iff.mp tail
  cases same
  have head : limit ≤ p.address := by rw [(NativeLoan14.allocate_spec allocation).2.1]; exact above
  have body : limit ≤ data index := by unfold data; omega
  refine ⟨(NativeCensusRegistry14.allocated exactly allocation).1,
    NativeCoexistFrames14.publish_keeps head (fun _ => body) wrote,
    fun u mem => (stable u mem).1,?_⟩
  intro r registeredAt j hit
  simp [registered,loc] at registeredAt
  subst r
  rcases hit with lo | lo
  · exact head.trans lo.1
  · exact body.trans lo.1

theorem copied {s : State} {ps : List Place} {limit index : Nat} {ptr : Pointer}
    {out : Copy} {rows : List Interval} (valid : NativeCensus14.Valid s.bytes s.owners ps limit)
    (above : limit ≤ header index) (ran : copy s ps index ptr = some out)
    (done : Copied s ps ptr rows out) :
    out.frontier = endAddress index rows.length ∧ Carries ⟨s,ps,limit⟩ (arena ps out) := by
  unfold copy at ran
  obtain ⟨⟨slice,locked⟩,opened,tail⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨xs,_,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨⟨p,bytes,m⟩,created,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨after,released,same⟩ := Option.bind_eq_some_iff.mp tail
  cases same
  unfold NativeMember14.intervals at opened
  obtain ⟨⟨child,loaned⟩,issued,tail⟩ := Option.bind_eq_some_iff.mp opened
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  unfold NativeMember14.closeSlice at released
  split at released
  · contradiction
  have old := field issued
  have openHeap := NativeHeapGuard14.preserve valid.heap
    (NativeRegistry14.reborrow_valid valid.heap.registry issued) (fun q _ => old q) (fun _ _ _ _ _ _ => rfl)
  have census := (NativeCensusRegistry14.reborrowed valid.exact issued).1
  obtain ⟨added,frame,kept,fresh⟩ := placed openHeap census above created
  have final := NativeCensusRegistry14.release_exact added released
  have sameRegion := closed released
  constructor
  · have value := done.data
    rw [State.read_words] at value
    have read := (NativeHeapGuard14.checked_extend openHeap created).2.2.1
    change (NativeNormalize14.read bytes after p).map _ = some rows at value
    have current : NativeNormalize14.read bytes after p = some xs := by
      simpa [NativeNormalize14.read,sameRegion] using read
    rw [current,Option.map_some] at value
    rw [← Option.some.inj value,List.length_map]
  refine ⟨⟨done.heap,done.fence,final⟩,?_,frame,fun q member => List.mem_cons_of_mem _ member,?_⟩
  · change limit ≤ endAddress index xs.length
    unfold endAddress data
    omega
  · intro q member r reg
    change q ∈ p :: ps at member
    have was : registered m q = some r := (sameRegion q).symm.trans reg
    rcases List.mem_cons.mp member with head | prior
    · subst q
      exact Or.inr (fresh r was)
    · exact Or.inl ⟨prior,((kept q prior).trans (old q)).symm.trans was⟩

end RegexRel.SourceMatch.Trust.NativeJointCloneCarry14
