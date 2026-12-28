module

public import RegexRel.SourceMatch.Trust.NativeUseBorrow14
public import RegexRel.SourceMatch.Fix04.Emission

/-! The CharSet clone used by the NFA builder copies the actual initialized
Vec elements while the source field loan is live. The destination owns
fresh storage in the caller's suffix. The loan ends before the new owner
moves to Builder::transition. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseClone14

open NativeDomainOwners14 (State releaseLocal)
open NativeLoan14 (Place Pointer borrow)
open NativeClassEntry14 (Owned)
open NativeHeapGuard14 (Valid checkedAllocatePublish)
open NativeSuffix14 (Fence Space header data endAddress)
open NativeMember14 (Slice intervals readSlice closeSlice)
open NativeMemberQuery14 (Ready)
open NativeNormalize14 (registered Memory)
open NativeHistory14 (Future Expired)
open NativeFrameGuard14 (LiveShared)
open NativeSharedState14 (readShared)
open MirNormalization14 (WordInterval project)

structure Copy where
  owner : Place
  state : State
  frontier : Nat

def copy (s : State) (ps : List Place) (index : Nat) (ptr : Pointer) : Option Copy := do
  let (slice,locked) ← intervals s.bytes s.owners ptr.place.address ptr
  let xs ← readSlice s.bytes locked ptr.place.address slice
  let (p,bytes,m) ← checkedAllocatePublish s.bytes locked ps (header index) (data index) xs.length xs
  let after ← closeSlice m ptr.place.address slice
  return ⟨p,⟨bytes,after⟩,endAddress index xs.length⟩

structure Copied (s : State) (ps : List Place) (ptr : Pointer) (xs : List Interval) (out : Copy) : Prop where
  heap : Valid out.state.bytes out.state.owners (out.owner :: ps)
  fence : Fence out.state.bytes out.state.owners (out.owner :: ps) out.frontier
  data : out.state.read out.owner = some xs
  owner : Owned out.state.owners out.owner
  source : Ready out.state (out.owner :: ps) out.frontier ptr xs
  counter : out.state.owners.nextId = s.owners.nextId + 1
  identity : out.owner.id = s.owners.nextId
  epoch : out.owner.epoch = 0
  single : NativeDotReturnEntry14.Single s.owners ptr →
    NativeDotReturnEntry14.Single out.state.owners ptr
  future : Future s.owners out.state.owners
  retained : ∀ p ∈ ps, out.state.read p = s.read p
  token : ∃ a, s.owners.atAddress ptr.place.address = some a ∧
    Expired out.state.owners (NativeMemberQuery14.child ptr a.nextLoan)

theorem checked_allocation {s : State} {ps : List Place} {index : Nat}
    {xs : List WordInterval} {p : Place} {bytes : MirIntervalBytes14.Heap} {m : Memory}
    (ran : checkedAllocatePublish s.bytes s.owners ps (header index) (data index) xs.length xs =
      some (p,bytes,m)) :
    NativeLoan14.allocate s.owners (header index) (NativeHeapGuard14.fresh s.owners (data index) xs.length) =
      some (p,m) := by
  obtain ⟨_,actual⟩ := NativeHeapGuard14.checked_allocatePublish_spec ran
  unfold NativeHeapGuard14.allocatePublish at actual
  obtain ⟨⟨q,b⟩,allocation,remaining⟩ := Option.bind_eq_some_iff.mp actual
  obtain ⟨out,_,same⟩ := Option.bind_eq_some_iff.mp remaining
  change some (q,out,b) = some (p,bytes,m) at same
  cases same
  exact allocation

theorem copy_exact {s : State} {ps : List Place} {limit index : Nat} {ptr : Pointer}
    {rows : List Interval} (ready : Ready s ps limit ptr rows) (fits : Space limit index rows.length) :
    ∃ out, copy s ps index ptr = some out ∧ Copied s ps ptr rows out := by
  obtain ⟨a,located,found,identity,_,r,payload⟩ := ready.active.locate
  have projected := ready.read
  cases read : readShared s.bytes s.owners ptr with
  | none => rw [read] at projected; contradiction
  | some xs =>
    rw [read,Option.map_some] at projected
    have rowsEq := Option.some.inj projected
    have decoded : NativeSet14.read s.bytes r (NativeMember14.view ptr) = some xs := by
      simpa [readShared,ready.active.1,NativeLoan14.read,located,payload,
        NativeMember14.view,NativeNormalize14.view] using read
    have fitsWords : Space limit index xs.length := by simpa [← rowsEq] using fits
    let b := NativeLoan14.issue ptr.place.address a .shared
    let slice : Slice := ⟨b⟩
    let locked := NativeLoan14.store s.owners ptr.place.address (some (NativeLoan14.push a .shared))
    let openState : State := ⟨s.bytes,locked⟩
    have issued : NativeLoan14.reborrowShared s.owners ptr.place.address ptr = some (b,locked) := by
      simp [NativeLoan14.reborrowShared,located,payload,b,locked]
    obtain ⟨got,fileRead,_⟩ := NativeMember14.intervals_exact located payload decoded
    have regionSame (q : Place) : registered locked q = registered s.owners q := by
      by_cases same : q.address = ptr.place.address
      · simp [registered,NativeLoan14.locate,same,locked,found,NativeLoan14.place,
          NativeLoan14.push]; split <;> rfl
      · exact NativeHeapGuard14.registered_frame (NativeLoan14.store_elsewhere _ _ _ _ same)
    have openHeap : Valid s.bytes locked ps := NativeHeapGuard14.preserve ready.heap
      (NativeRegistry14.reborrow_valid ready.heap.registry issued) (fun q _ => regionSame q)
      (fun _ _ _ _ _ _ => rfl)
    have below : ptr.place.address < limit := by
      by_contra notBelow
      rw [ready.fence.memory _ (Nat.le_of_not_gt notBelow)] at found
      contradiction
    have openFence : Fence s.bytes locked ps limit :=
      ⟨fun q high => (NativeLoan14.store_elsewhere _ _ _ _ (by omega)).trans (ready.fence.memory q high),
        ready.fence.bytes,fun q mem r reg => ready.fence.bounds q mem r ((regionSame q).symm.trans reg)⟩
    obtain ⟨p,bytes,m,allocated,place,counter,heap,freshRead,fence⟩ :=
      NativeSuffix14.allocate xs openHeap openFence fitsWords
    have newAllocation := checked_allocation (s := openState) allocated
    have elsewhere := (NativeLoan14.allocate_spec newAllocation).2.2.2.2
    have apart : ptr.place.address ≠ header index := by have := fits.above; omega
    have parentSame : m.atAddress ptr.place.address = locked.atAddress ptr.place.address :=
      elsewhere _ apart
    have oldSlot : m.atAddress ptr.place.address = some (NativeLoan14.push a .shared) :=
      parentSame.trans (NativeLoan14.store_here _ _ _)
    let advanced := NativeMemberHistory14.advanced a 1
    let after := NativeLoan14.store m ptr.place.address (some advanced)
    have bAddress : b.place.address = ptr.place.address := rfl
    have released : NativeLoan14.release m b.place.address b = some after := by
      simp [NativeLoan14.release,NativeLoan14.locateLoan,NativeLoan14.locate,
        oldSlot,b,NativeLoan14.issue,NativeLoan14.push,advanced,NativeMemberHistory14.advanced,
        after,NativeLoan14.place]
    have sliceDone : closeSlice m ptr.place.address slice = some after := by
      have ordinary : NativeLoan14.release m ptr.place.address slice.child = some after := by
        simpa only [bAddress] using released
      have shared : slice.child.loan.kind = .shared := rfl
      simp [closeSlice,shared,ordinary]
    have kept (q : Place) : registered after q = registered m q :=
      NativeDomainOwners14.release_owner released q
    have lastHeap : Valid bytes after (p::ps) := NativeHeapGuard14.preserve heap
      (NativeRegistry14.release_valid heap.registry released) (fun q _ => kept q) (fun _ _ _ _ _ _ => rfl)
    have newLimit := fitsWords.forward
    have afterFence : Fence bytes after (p::ps) (endAddress index xs.length) :=
      ⟨fun j high => (NativeLoan14.store_elsewhere _ _ _ _ (by omega)).trans (fence.memory j high),
        fence.bytes,fun q h r reg => fence.bounds q h r ((kept q).symm.trans reg)⟩
    have readable (q : Place) : NativeNormalize14.read bytes after q = NativeNormalize14.read bytes m q := by
      simp [NativeNormalize14.read,kept q]
    have oldRead (q : Place) (member : q ∈ ps) :
        NativeNormalize14.read bytes after q = NativeNormalize14.read s.bytes s.owners q := by
      rw [readable q,(NativeHeapGuard14.checked_extend openHeap allocated).2.2.2.1 q member |>.2]
      simp [NativeNormalize14.read,regionSame q]
    have activeLocated : NativeLoan14.locateLoan after ptr.place.address ptr = some advanced := by
      have whereAt : NativeLoan14.place ptr.place.address advanced = ptr.place := identity
      have activeTop : advanced.stack.head? = some ptr.loan := (NativeLoan14.locateLoan_sound located).2.2
      simp [after,NativeLoan14.locateLoan,NativeLoan14.locate,whereAt,activeTop]
    have restored : LiveShared after ptr :=
      ⟨ready.active.1,r,by simp [NativeLoan14.read,activeLocated,advanced,NativeMemberHistory14.advanced,payload]⟩
    have single : NativeDotReturnEntry14.Single s.owners ptr → NativeDotReturnEntry14.Single after ptr := by
      rintro ⟨old,prior,stack⟩
      rw [located] at prior
      cases Option.some.inj prior
      exact ⟨advanced,activeLocated,stack⟩
    have pApart : p.address ≠ ptr.place.address := by rw [place]; exact Ne.symm apart
    have owned : Owned after p := by
      have fresh : Owned m p := ⟨_,NativeHeapGuard14.allocate_locate newAllocation,rfl⟩
      exact fresh.frame (NativeLoan14.store_elsewhere _ _ _ _ pApart)
    let out : Copy := ⟨p,⟨bytes,after⟩,endAddress index xs.length⟩
    have retired := NativeHistory14.release_expired heap.registry released
    have childEq : b = NativeMemberQuery14.child ptr a.nextLoan := by simp [b,NativeLoan14.issue,identity,NativeMemberQuery14.child]
    have result : out.state.read p = some rows := by
      rw [← NativeUseBorrow14.read_project]
      change (NativeNormalize14.read bytes after p).map (List.map project) = some rows
      rw [readable p,freshRead,Option.map_some,rowsEq]
    have source : Ready out.state (p::ps) out.frontier ptr rows :=
      ⟨lastHeap,afterFence,List.mem_cons_of_mem _ ready.member,restored,
        by rw [NativeSharedState14.readShared_eq restored,oldRead _ ready.member,
          ← NativeSharedState14.readShared_eq ready.active]; exact ready.read,
        ready.normalized⟩
    refine ⟨out,?_,⟨lastHeap,afterFence,result,owned,source,counter,
      congrArg Place.id place,congrArg Place.epoch place,single,
      (NativeHistory14.reborrowed issued).trans
        ((NativeHistory14.allocated newAllocation).trans (NativeHistory14.released released)),?_ ,
      ⟨a,found,childEq ▸ retired⟩⟩⟩
    · have liveSlice : readSlice s.bytes locked ptr.place.address slice = some xs := fileRead
      simp [copy,got,liveSlice,allocated,sliceDone,out,slice,b,locked]
    · intro q member
      rw [← NativeUseBorrow14.read_project,← NativeUseBorrow14.read_project]
      exact congrArg (Option.map (List.map project)) (oldRead q member)

/-- Drop the owned header and its complete allocation footprint. The
    other clone's reserved header and payload must be disjoint. -/
def drop (s : State) (p : Place) : Option State := do
  let r ← registered s.owners p
  let m ← NativeLoan14.free s.owners p.address p
  return ⟨NativeNormalize14.clear s.bytes p r,m⟩

theorem drop_independent {s : State} {ps : List Place} {p q : Place}
    (heap : Valid s.bytes s.owners ps) (inP : p ∈ ps) (inQ : q ∈ ps) (distinct : p ≠ q)
    (own : Owned s.owners p) :
    ∃ t, drop s p = some t ∧ t.read q = s.read q ∧
      NativeHistory14.Gone t.owners p ∧ t.owners.nextId = s.owners.nextId := by
  obtain ⟨a,located,stack⟩ := own
  obtain ⟨r,_,rp,_⟩ := heap.live p inP
  obtain ⟨u,xs,rq,decoded⟩ := heap.live q inQ
  let m := NativeLoan14.store s.owners p.address none
  have freed : NativeLoan14.free s.owners p.address p = some m := by
    simp [NativeLoan14.free,located,stack,m]
  have differs := heap.separated p inP q inQ distinct r u rp rq
  have unchanged := (NativeLoan14.free_spec freed).2.2.2 q.address
    (NativeNormalize14.separate_headers differs)
  have region := (NativeHeapGuard14.registered_frame (p := q) unchanged).trans rq
  let bytes := NativeNormalize14.clear s.bytes p r
  have agreement (j : Nat) (inside : NativeNormalize14.footprint q u j) : bytes j = s.bytes j := by
    have outside := NativeHeapGuard14.footprint_disjoint
      (NativeHeapGuard14.separate_symm differs) inside
    simp [bytes,NativeNormalize14.clear,outside]
  have now := NativeHeapGuard14.read_frame decoded agreement
  let t : State := ⟨bytes,m⟩
  refine ⟨t,by simp [drop,rp,freed,t,bytes],?_,
    NativeHistory14.free_gone heap.registry freed,(NativeLoan14.free_spec freed).2.2.1⟩
  simp [State.read,State.slot,t,region,rq,NativeDomain14.values,NativeDomain14.fetch,now,decoded]

def IndependentDrops (out : Copy) (ptr : Pointer) (rows : List Interval) : Prop :=
  ∃ t, releaseLocal out.state ptr = some t ∧
    (∃ last, drop t ptr.place = some last ∧ last.read out.owner = some rows ∧
      NativeHistory14.Gone last.owners ptr.place) ∧
    (∃ last, drop t out.owner = some last ∧ last.read ptr.place = some rows ∧
      NativeHistory14.Gone last.owners out.owner)

theorem either_drop {s : State} {ps : List Place} {ptr : Pointer} {rows : List Interval} {out : Copy}
    (before : Ready s ps limit ptr rows) (copied : Copied s ps ptr rows out)
    (one : NativeDotReturnEntry14.Single s.owners ptr) :
    IndependentDrops out ptr rows := by
  obtain ⟨t,released,post⟩ := NativeMemberUse14.close copied.source (copied.single one)
  obtain ⟨r,_,reg,decoded⟩ := before.heap.live ptr.place before.member
  have oldId := NativeSuffix14.fresh_owner before.heap ptr.place before.member r reg
  have sourceId : r.owner = ptr.place.id := (NativeSet14.read_spec decoded).1.2.1
  have distinct : out.owner ≠ ptr.place := by
    intro same
    have id := congrArg Place.id same
    exact oldId.ne ((sourceId.trans id.symm).trans copied.identity)
  have sourceMem : ptr.place ∈ out.owner::ps := List.mem_cons_of_mem _ before.member
  have outputMem : out.owner ∈ out.owner::ps := by simp
  have cloneOwned := copied.owner.frame (post.frame out.owner.address (by
    obtain ⟨u,_,rg,_⟩ := copied.heap.live out.owner outputMem
    obtain ⟨v,_,rs,_⟩ := copied.heap.live ptr.place sourceMem
    exact Ne.symm (NativeNormalize14.separate_headers
      (copied.heap.separated out.owner outputMem ptr.place sourceMem distinct u v rg rs))))
  obtain ⟨left,dropSrc,leftRead,leftGone,_⟩ :=
    drop_independent post.heap sourceMem outputMem distinct.symm post.owned
  obtain ⟨right,dropDst,rightRead,rightGone,_⟩ :=
    drop_independent post.heap outputMem sourceMem distinct cloneOwned
  have sourceRead : out.state.read ptr.place = some rows := by
    rw [← NativeUseBorrow14.read_project,← NativeSharedState14.readShared_eq copied.source.active]
    exact copied.source.read
  exact ⟨t,released,⟨left,dropSrc,leftRead.trans ((post.reads _).trans copied.data),leftGone⟩,
    ⟨right,dropDst,rightRead.trans ((post.reads _).trans sourceRead),rightGone⟩⟩

open MirFrame14 (Frame collect fetch init put)

inductive Value where
  | classExpr (owner : Place)
  | builder (address : Nat)
  | index (state : Nat)
  | shared (p : Pointer)
  | owned (p : Place)
  deriving DecidableEq

def copyable : Value → Bool
  | .owned _ => false
  | .shared ref => decide (ref.loan.kind = .shared)
  | _ => true

structure Handoff where
  copied : Copy
  caller : Frame Value
  callee : Frame Value
  receiver : Pointer
  block : Nat

def handoff (s : State) (ps : List Place) (dest : Nat) (f : Frame Value) : Option Handoff := do
  let .classExpr owner ← f 3 | none
  let (ptr,m) ← borrow s.owners owner.address owner .shared
  let f ← init f 11 (.shared ptr)
  let (.shared arg,f) ← fetch copyable f (.copy 11) | none
  let cloned ← copy ⟨s.bytes,m⟩ ps dest arg
  let f ← init f 15 (.owned cloned.owner)
  let ([.builder b,.index sourceId,.index targetId,.owned p], caller) ←
    collect copyable f [.copy 1,.copy 12,.copy 13,.move 15] | none
  return ⟨cloned,caller,MirFrame14.args [.builder b,.index sourceId,.index targetId,.owned p],ptr,14⟩

def saved (f : Frame Value) (ptr : Pointer) : Frame Value :=
  put (put f 11 (some (.shared ptr))) 15 none

def arguments (b sourceId targetId : Nat) (p : Place) : Frame Value :=
  MirFrame14.args [.builder b,.index sourceId,.index targetId,.owned p]

theorem handoff_path {s : State} {ps : List Place} {dest : Nat} {f : Frame Value}
    {p : Place} {ptr : Pointer} {m : Memory} {cloned : Copy} {b sourceId targetId : Nat}
    (owner : f 3 = some (.classExpr p))
    (receiver : f 1 = some (.builder b))
    (source : f 12 = some (.index sourceId)) (target : f 13 = some (.index targetId))
    (scratch : f 11 = none ∧ f 15 = none)
    (issued : borrow s.owners p.address p .shared = some (ptr,m))
    (shared : ptr.loan.kind = .shared)
    (copied : copy ⟨s.bytes,m⟩ ps dest ptr = some cloned) :
    handoff s ps dest f = some ⟨cloned,saved f ptr,
      arguments b sourceId targetId cloned.owner,ptr,14⟩ := by
  simp [handoff,owner,receiver,source,target,scratch,issued,shared,copied,fetch,init,
    collect,copyable,put,arguments,saved]
  funext j
  by_cases changed : j = 15 <;> simp [put,changed]

theorem handoff_exact {s : State} {ps : List Place} {limit dest : Nat} {p : Place}
    {rows : List Interval} {f : Frame Value} {b sourceId targetId : Nat}
    (heap : Valid s.bytes s.owners ps) (fence : Fence s.bytes s.owners ps limit)
    (tracked : p ∈ ps) (owned : Owned s.owners p) (read : s.read p = some rows)
    (norm : RustIntervals.Normalized rows) (space : Space limit dest rows.length)
    (owner : f 3 = some (.classExpr p)) (receiver : f 1 = some (.builder b))
    (source : f 12 = some (.index sourceId)) (target : f 13 = some (.index targetId))
    (scratch : f 11 = none ∧ f 15 = none) :
    ∃ out issuedMemory, handoff s ps dest f = some out ∧ out.block = 14 ∧
      borrow s.owners p.address p .shared = some (out.receiver,issuedMemory) ∧
      Copied ⟨s.bytes,issuedMemory⟩ ps out.receiver rows out.copied ∧
      out.caller 15 = none ∧ out.callee 4 = some (.owned out.copied.owner) ∧
      out.copied.state.read p = some rows ∧ out.copied.owner.id = s.owners.nextId ∧
      Future s.owners out.copied.state.owners ∧ IndependentDrops out.copied out.receiver rows := by
  obtain ⟨ptr,m,issued,_,ready,single,counter,_⟩ :=
    NativeUseBorrow14.open_exact heap fence tracked owned read norm
  obtain ⟨cloned,clonedRun,copied⟩ := copy_exact ready space
  have physical := (NativeDomainOwners14.borrow_owner issued).2 p
  have borrowed : (⟨s.bytes,m⟩ : State).read p = some rows := by
    simpa [State.read,State.slot,physical] using read
  exact ⟨⟨cloned,saved f ptr,arguments b sourceId targetId cloned.owner,ptr,14⟩,m,
    handoff_path owner receiver source target scratch issued ready.active.1 clonedRun,rfl,
    issued,copied, by simp [saved],rfl,(copied.retained p tracked).trans borrowed,
    copied.identity.trans counter,(NativeHistory14.borrowed issued).trans copied.future,
    either_drop ready copied single⟩

structure Image (bytes : ByteArray) (manifest : String) where
  raw : Fix04.Emission.Certificate .library bytes manifest
  buildBound : PublicPin.Bound PublicPin.pin52317 (raw.image.splitOn "\n")
  cloneBound : PublicPin.Bound PublicPin.pin29194 (raw.image.splitOn "\n")

def load (bytes : ByteArray) (manifest : String) : Option (Image bytes manifest) := do
  let raw ← Fix04.Emission.load .library bytes manifest
  let rows := raw.image.splitOn "\n"
  if checked : PublicPin.pin52317.check rows = true ∧ PublicPin.pin29194.check rows = true then
    return ⟨raw,PublicPin.Body.check_iff.mp checked.1,PublicPin.Body.check_iff.mp checked.2⟩
  else none

theorem checked_handoff {bytes manifest} (im : Image bytes manifest)
    {s : State} {ps : List Place} {limit dest : Nat} {p : Place}
    {rows : List Interval} {f : Frame Value} {b sourceId targetId : Nat}
    (heap : Valid s.bytes s.owners ps) (fence : Fence s.bytes s.owners ps limit)
    (tracked : p ∈ ps) (owned : Owned s.owners p) (read : s.read p = some rows)
    (norm : RustIntervals.Normalized rows) (space : Space limit dest rows.length)
    (owner : f 3 = some (.classExpr p)) (receiver : f 1 = some (.builder b))
    (source : f 12 = some (.index sourceId)) (target : f 13 = some (.index targetId))
    (scratch : f 11 = none ∧ f 15 = none) :
    PublicPin.Bound PublicPin.pin52317 (im.raw.image.splitOn "\n") ∧
    PublicPin.Bound PublicPin.pin29194 (im.raw.image.splitOn "\n") ∧
    ∃ out, handoff s ps dest f = some out ∧ out.block = 14 ∧ out.caller 15 = none ∧
      out.callee 4 = some (.owned out.copied.owner) ∧ out.copied.state.read p = some rows ∧
      out.copied.state.read out.copied.owner = some rows ∧ Owned out.copied.state.owners out.copied.owner ∧
      out.copied.owner.id = s.owners.nextId ∧
      Valid out.copied.state.bytes out.copied.state.owners (out.copied.owner::ps) ∧
      Future s.owners out.copied.state.owners ∧ IndependentDrops out.copied out.receiver rows := by
  obtain ⟨out,_,ran,block,_,copied,moved,ownerArg,unchanged,fresh,history,drops⟩ :=
    handoff_exact heap fence tracked owned read norm space owner receiver source target scratch
  exact ⟨im.buildBound,im.cloneBound,out,ran,block,moved,ownerArg,unchanged,copied.data,copied.owner,
    fresh,copied.heap,history,drops⟩

end RegexRel.SourceMatch.Trust.NativeUseClone14
