module

public import RegexRel.SourceMatch.Trust.NativeUseSearchPrepare14

/-! Temporary shared borrows in the NFA step preserve the full arena
    census. Subsequent record writes retain that census and validity
    whenever they leave owned regions and the allocation suffix alone. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchCensus14

open NativeDomainOwners14 (State)
open NativeParserStore14 (Arena)
open NativeCensusRegistry14 (Exact current)
open NativeJointScoped14 (replace)

theorem exact_restored {s t : State} {kept : List NativeLoan14.Place} {limit : Nat}
    (exact : Exact s.owners kept)
    (post : NativeUseBorrow14.Restored s t kept limit) :
    Exact t.owners kept := by
  refine ⟨exact.distinct,?_⟩
  intro p
  constructor
  · intro member
    obtain ⟨r,_,reg,_⟩ := post.heap.live p member
    obtain ⟨a,found,_⟩ := NativeHeapGuard14.locate_registered reg
    obtain ⟨slot,identified⟩ := NativeLoan14.locate_sound found
    simp [current,slot,identified]
  · intro seen
    obtain ⟨a,slot,identified⟩ := Option.map_eq_some_iff.mp seen
    have oldId : a.id < s.owners.nextId :=
      post.counter ▸ NativeRegistry14.id_lt_nextId post.heap.registry slot
    obtain ⟨old,origin,_⟩ := post.future.origin p.address a slot oldId
    have member := exact.slot origin
    obtain ⟨r,_,reg,_⟩ := post.heap.live _ member
    obtain ⟨b,found,_⟩ := NativeHeapGuard14.locate_registered reg
    obtain ⟨sameAddress,identifiedAgain⟩ := NativeLoan14.locate_sound found
    change t.owners.atAddress p.address = some b at sameAddress
    cases Option.some.inj (sameAddress.symm.trans slot)
    exact (identifiedAgain.symm.trans identified) ▸ member

theorem registered_restored {s t : State} {kept : List NativeLoan14.Place} {limit : Nat}
    (heap : NativeHeapGuard14.Valid s.bytes s.owners kept)
    (post : NativeUseBorrow14.Restored s t kept limit)
    {place : NativeLoan14.Place} (member : place ∈ kept) :
    NativeNormalize14.registered t.owners place = NativeNormalize14.registered s.owners place := by
  obtain ⟨r,_,before,readBefore⟩ := heap.live place member
  obtain ⟨u,_,after,readAfter⟩ := post.heap.live place member
  obtain ⟨currentBefore,headerBefore,_,_⟩ := NativeSet14.read_spec readBefore
  obtain ⟨currentAfter,headerAfter,_,_⟩ := NativeSet14.read_spec readAfter
  rw [post.bytes] at headerAfter
  have sameHeader := Option.some.inj (headerAfter.symm.trans headerBefore)
  have data := congrArg VecHeader14.Header.data sameHeader
  have capacity := congrArg VecHeader14.Header.capacity sameHeader
  simp only [NativeSet14.descriptor] at data capacity
  have same : u = r := by
    obtain ⟨owner,epoch,ptr,cap,live⟩ := r
    obtain ⟨nextOwner,nextEpoch,nextPtr,nextCap,nextLive⟩ := u
    obtain ⟨rLive,rOwner,rEpoch,_⟩ := currentBefore
    obtain ⟨uLive,uOwner,uEpoch,_⟩ := currentAfter
    congr
    · exact uOwner.trans rOwner.symm
    · exact uEpoch.trans rEpoch.symm
    · exact uLive.trans rLive.symm
  rw [before,after,same]

theorem replace_restored {a : Arena} {t : State} (valid : a.Valid)
    (post : NativeUseBorrow14.Restored a.u t a.kept a.limit) :
    (replace a t).Valid :=
  ⟨post.heap,post.fence,exact_restored valid.exact post⟩

theorem replace_writes {a : Arena} {t : State} (valid : a.Valid)
    (owned : NativeUseSearchFrames14.Frame a.u t a.kept)
    (suffix : ∀ p, a.limit ≤ p → t.bytes p = a.u.bytes p) : (replace a t).Valid :=
  ⟨owned.heap valid.heap,owned.fence valid.fence suffix,owned.owners.symm ▸ valid.exact⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchCensus14
