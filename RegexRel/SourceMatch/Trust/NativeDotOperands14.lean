module

public import RegexRel.SourceMatch.Trust.NativeDotState14
public import RegexRel.SourceMatch.Trust.NativeClassEntry14
public import RegexRel.SourceMatch.Trust.NativeSuffix14

/-! The early dot loan spans construction of the newline singleton on
the caller's heap. The second loan leaves both real arguments live. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeDotOperands14

open NativeDomainOwners14 (State Storage DomainStorage localFrame)
open NativeLoan14 (Memory Place Pointer borrow)
open NativeNormalize14 (registered view)
open NativeFrame14 (Stack setCell)
open NativeSetCall14 (Value)
open NativeHeapGuard14 (Valid fresh)
open NativeSuffix14 (Fence Space header data endAddress)
open NativeClassEntry14 (Owned)

def storage (index : Nat) : Storage := ⟨header index,data index,1⟩

def newlineWord := MirCharsetConstruct14.endpoints RustCharsetAlphabet.newline RustCharsetAlphabet.newline

private theorem issue {m : NativeNormalize14.Memory} {p : Place}
    (owned : Owned m p) (live : ∃ r, registered m p = some r) :
    ∃ ptr after, borrow m p.address p .shared = some (ptr,after) := by
  obtain ⟨a, located, free⟩ := owned
  obtain ⟨r, reg⟩ := live
  have payload : a.payload = some r := by simpa [registered,located] using reg
  exact ⟨NativeLoan14.issue p.address a .shared,
    NativeLoan14.store m p.address (some (NativeLoan14.push a .shared)),
    by simp [borrow,located,free,payload]⟩

private theorem borrow_frame {m after : NativeNormalize14.Memory} {p : Place} {ptr : Pointer}
    (issued : borrow m p.address p .shared = some (ptr,after)) :
    NativeLoan14.PreservesElsewhere m after p.address := by
  unfold borrow at issued
  obtain ⟨a,_,done⟩ := Option.bind_eq_some_iff.mp issued
  split at done
  · cases done
    exact fun _ outside => NativeLoan14.store_elsewhere _ _ _ _ outside
  · contradiction

private theorem borrow_heap {s : State} {after : NativeNormalize14.Memory} {p : Place}
    {ptr : Pointer} {ps : List Place} (heap : Valid s.bytes s.owners ps)
    (issued : borrow s.owners p.address p .shared = some (ptr,after)) :
    Valid s.bytes after ps :=
  NativeHeapGuard14.preserve heap (NativeRegistry14.borrow_valid heap.registry issued)
    (fun q _ => (NativeDomainOwners14.borrow_owner issued).2 q) (by intros; rfl)

private theorem borrow_fence {s : State} {after : NativeNormalize14.Memory} {p : Place}
    {ptr : Pointer} {ps : List Place} {lim : Nat} (fence : Fence s.bytes s.owners ps lim)
    (member : p ∈ ps) (live : ∃ r, registered s.owners p = some r)
    (issued : borrow s.owners p.address p .shared = some (ptr,after)) :
    Fence s.bytes after ps lim := by
  obtain ⟨r,reg⟩ := live
  have below := (fence.bounds p member r reg).1
  refine ⟨?_,fence.bytes,?_⟩
  · intro q high
    rw [borrow_frame issued q (by omega)]
    exact fence.memory q high
  · intro q mem qr found
    exact fence.bounds q mem qr (((NativeDomainOwners14.borrow_owner issued).2 q).symm.trans found)

private theorem singleton {s : State} {d : Place} {kept : List Place} {limit index : Nat}
    (heap : Valid s.bytes s.owners (d :: kept)) (fence : Fence s.bytes s.owners (d :: kept) limit)
    (positive : 0 < s.owners.nextId) (room : Space limit index 1) :
    ∃ after p, NativeDomainOwners14.makeNewline s (storage index) d = some (after,p) ∧
      NativeLoan14.allocate s.owners (header index) (fresh s.owners (data index) 1) =
        some (p,after.owners) ∧
      Valid after.bytes after.owners (p :: d :: kept) ∧
      Fence after.bytes after.owners (p :: d :: kept) (endAddress index 1) ∧
      Owned after.owners p ∧
      (∀ q ∈ d :: kept, NativeNormalize14.read after.bytes after.owners q =
        NativeNormalize14.read s.bytes s.owners q) ∧
      (∀ q, q < header index → after.bytes q = s.bytes q) := by
  let p : Place := ⟨header index,s.owners.nextId,0⟩
  let r := fresh s.owners (data index) 1
  let after := {NativeLoan14.store s.owners p.address (some ⟨s.owners.nextId,0,0,some r,[]⟩)
    with nextId := s.owners.nextId+1}
  let bytes := NativeSet14.install s.bytes r (view p) [newlineWord]
  have alloc : NativeLoan14.allocate s.owners (header index) r = some (p,after) :=
    NativeHeapGuard14.allocate_exact (fence.memory _ room.above)
  have ready : NativeSet14.Ready s.bytes r (view p) 1 := NativeSuffix14.ready fence room (by decide)
  have pub : NativeSet14.publish s.bytes r (view p) [newlineWord] = some bytes :=
    NativeSet14.publish_exact ready
  have checked : NativeHeapGuard14.checkedAllocatePublish s.bytes s.owners (d :: kept)
      (header index) (data index) 1 [newlineWord] = some (p,bytes,after) := by
    have fits := NativeHeapGuard14.fitsCheck_iff.mpr (NativeSuffix14.fence_fits (capacity := 1) fence room.above)
    simp [NativeHeapGuard14.checkedAllocatePublish,fits,NativeHeapGuard14.allocatePublish,alloc,pub,r]
  obtain ⟨valid,located,_,survive,byteFrame⟩ := NativeHeapGuard14.checked_extend heap checked
  obtain ⟨_,_,advanced⟩ := NativeSuffix14.allocate_fence heap fence room checked
  let temp : NativeDomain14.Temp := ⟨p.id-1,⟨data index,room.pointer⟩,view p⟩
  have tempRegion : temp.slot.region = r := by
    change NativeSet14.Region.mk (s.owners.nextId-1+1) 0 (data index) 1 true = r
    have id : s.owners.nextId - 1 + 1 = s.owners.nextId := by omega
    simp [id,r,fresh]
  have box : IntervalPack14.AllocationReady s.bytes temp.owner temp.address := by
    refine ⟨?_,?_,?_⟩
    · rw [MirBox14.pointer_guards_exact]
      change 0 < 4 ∧ data index &&& 3 = 0 ∧ (data index ≠ 0 ∨ 8 = 0)
      have aligned : data index % 4 = 0 := by unfold data header; omega
      refine ⟨by decide, ?_, Or.inl (by unfold data; omega)⟩
      exact (Nat.and_two_pow_sub_one_eq_mod (data index) 2).trans aligned
    · simpa [endAddress] using room.endpoint
    · change VecPayload14.vacant s.bytes (data index) 1 = true
      exact NativeSuffix14.vacant_data fence room.above
  have tempReady : NativeSet14.Ready s.bytes temp.slot.region temp.target 1 := by
    rw [tempRegion]
    exact ready
  have packed : NativeConstruct14.singleton s.bytes temp.owner temp.address temp.target
      RustCharsetAlphabet.newline = some bytes := by
    unfold NativeConstruct14.singleton
    rw [MirIntervalBytes14.singletonPack_exact _ _ _ _ box.admitted box.bounded box.uninitialized]
    simp only [Bind.bind,Option.bind_some]
    change NativeConstruct14.finishHeader s.bytes _ temp.slot.region temp.target = _
    unfold NativeConstruct14.finishHeader
    rw [ite_eq_left tempReady]
    change some (NativeSet14.install s.bytes temp.slot.region (view p) [newlineWord]) = _
    rw [tempRegion]
  obtain ⟨dr,xs,dreg,sourceRead⟩ := heap.live d (by simp)
  have dReg' := (survive d (by simp)).1.trans dreg
  have pReg := NativeHeapGuard14.allocate_registered alloc
  have apart : NativeDomainOwners14.apartFrom ⟨s.bytes,after⟩ d p = true := by
    have diff : d ≠ p := by
      intro same
      have before := (fence.bounds d (by simp) dr dreg).1
      have above := room.above
      rw [same] at before
      change header index + 24 ≤ limit at before
      omega
    have sep := valid.separated d (by simp) p (by simp) diff dr r dReg' pReg
    have leftId : dr.owner = d.id := (NativeSet14.read_spec sourceRead).1.2.1
    have yes : NativeDomain14.apart ⟨dr,view d⟩ ⟨r,view p⟩ :=
      ⟨by rw [leftId]; exact sep.1,sep.2⟩
    simp [NativeDomainOwners14.apartFrom,State.slot,dReg',pReg,yes]
  have vacancy := NativeSuffix14.vacant_data (n := 1) fence room.above
  have allow : NativeEarlyLoan14.allowed s (storage index) := by
    refine ⟨⟨room.pointer,positive,rfl⟩,by
      rw [Bool.and_eq_true]
      exact ⟨ready.2.2.2.2.2.1,vacancy⟩⟩
  have validTemp : NativeDomain14.valid s.bytes temp :=
    ⟨box.admitted,box.bounded,box.uninitialized,tempReady⟩
  refine ⟨⟨bytes,after⟩,p,?_,alloc,valid,advanced,⟨_,located,rfl⟩,
    (fun q mem => (survive q mem).2),?_⟩
  swap
  · intro q below
    apply byteFrame
    simp only [NativeNormalize14.footprint,p,fresh,data]
    omega
  rw [NativeEarlyLoan14.make_eq,ite_eq_left allow]
  simp only [storage, Storage.region, ← show r = ⟨s.owners.nextId,0,data index,1,true⟩ from rfl,
    alloc,Bind.bind,Option.bind_some]
  have construction : NativeEarlyLoan14.construct ⟨s.bytes,after⟩ (storage index) d p = some bytes := by
    unfold NativeEarlyLoan14.construct
    have width : (storage index).data < 2^64 := room.pointer
    rw [dite_eq_left width]
    change (if NativeDomainOwners14.apartFrom ⟨s.bytes,after⟩ d p = true ∧
      NativeDomain14.valid s.bytes temp then
        NativeConstruct14.singleton s.bytes temp.owner temp.address temp.target RustCharsetAlphabet.newline
      else none) = _
    rw [ite_eq_left ⟨apart,validTemp⟩,packed]
  rw [show (⟨header index,data index,1⟩ : Storage) = storage index from rfl,construction]
  rfl

structure Receipt (start ready : State) (args : Stack Value) (l r : Pointer)
    (domain : Place) (kept : List Place) (index : Nat) : Prop where
  heap : Valid ready.bytes ready.owners (l.place :: r.place :: kept)
  fence : Fence ready.bytes ready.owners (l.place :: r.place :: kept) (endAddress index 1)
  leftPlace : l.place = domain
  rightAddress : r.place.address = header index
  owner3 : args 3 = .initialized (.owned l.place)
  owner9 : args 9 = .initialized (.owned r.place)
  vacant6 : args 6 = .vacant
  future : NativeHistory14.Future start.owners ready.owners
  nextId : ready.owners.nextId = start.owners.nextId + 1
  allocations : ∀ q ∈ kept, ready.owners.atAddress q.address = start.owners.atAddress q.address
  reads : ∀ q ∈ kept, NativeNormalize14.read ready.bytes ready.owners q =
    NativeNormalize14.read start.bytes start.owners q
  bytes : ∀ q, q < header index → ready.bytes q = start.bytes q

theorem succeeds {s after : State} {layout : DomainStorage} {mode : Alphabet} {d : Place}
    {kept : List Place} {limit index : Nat}
    (made : NativeDomainOwners14.make s layout mode none = some (after,d))
    (heap : Valid after.bytes after.owners (d :: kept))
    (fence : Fence after.bytes after.owners (d :: kept) limit)
    (owned : Owned after.owners d) (freshDomain : d ∉ kept)
    (positive : 0 < after.owners.nextId) (room : Space limit index 1) :
    ∃ ready args l r, NativeDotState14.arguments s layout (storage index) mode =
      some (ready,args,l,r) ∧ Receipt after ready args l r d kept index := by
  obtain ⟨dr,_,dreg,_⟩ := heap.live d (by simp)
  obtain ⟨l,m,issuedL⟩ := issue owned ⟨dr,dreg⟩
  let borrowed : State := ⟨after.bytes,m⟩
  have leftHeap : Valid borrowed.bytes borrowed.owners (d :: kept) := borrow_heap (s := after) heap issuedL
  have leftFence : Fence borrowed.bytes borrowed.owners (d :: kept) limit :=
    borrow_fence (s := after) fence (by simp) ⟨dr,dreg⟩ issuedL
  have leftCounter := NativeEarlyLoan14.borrow_counter issuedL
  obtain ⟨both,p,ran,alloc,pairHeap,pairFence,pOwn,preserved,bytesPreserved⟩ :=
    singleton leftHeap leftFence (leftCounter.symm ▸ positive) room
  obtain ⟨pr,_,preg,_⟩ := pairHeap.live p (by simp)
  obtain ⟨r,n,issuedR⟩ := issue pOwn ⟨pr,preg⟩
  let ready : State := ⟨both.bytes,n⟩
  let frame := setCell (setCell (NativeEarlyDot14.start d) 7 (.initialized (.shared l)))
    9 (.initialized (.owned p))
  let args := setCell frame 8 (.initialized (.shared r))
  have early : NativeEarlyDot14.prepare after (storage index) d = some (both,frame,l,p) := by
    rw [NativeEarlyDot14.ordered]
    simp [NativeEarlyLoan14.early,issuedL,show (⟨after.bytes,m⟩ : State) = borrowed from rfl,
      ran,NativeEarlyDot14.install,frame]
  have right : NativeDomainOwners14.borrowLocalFrom both frame 9 8 = some (ready,args,r) := by
    unfold NativeDomainOwners14.borrowLocalFrom
    rw [show NativeDomainOwners14.ownedAt frame 9 = some p from rfl]
    simp only [Bind.bind,Option.bind_some,issuedR]
    rfl
  have executed : NativeDotState14.arguments s layout (storage index) mode = some (ready,args,l,r) := by
    simp [NativeDotState14.arguments,made,early,right]
  have lPlace := (NativeDomainOwners14.borrow_owner issuedL).1
  have rPlace := (NativeDomainOwners14.borrow_owner issuedR).1
  obtain ⟨_,pPlace,_,next,elsewhere⟩ := NativeLoan14.allocate_spec alloc
  have member (q : Place) (mem : q ∈ l.place :: r.place :: kept) : q ∈ p :: d :: kept := by
    rw [lPlace,rPlace] at mem
    simpa [or_comm, or_left_comm] using mem
  have endHeap := borrow_heap (s := both) pairHeap issuedR
  have endFence := borrow_fence (s := both) pairFence (by simp) ⟨pr,preg⟩ issuedR
  have histories := (NativeHistory14.borrowed issuedL).trans
    ((NativeHistory14.allocated alloc).trans (NativeHistory14.borrowed issuedR))
  refine ⟨ready,args,l,r,executed,⟨NativeClassEntry14.restrict endHeap member,
    endFence.restrict member,lPlace,by rw [rPlace,pPlace],?_,?_,rfl,histories,?_,?_,?_,bytesPreserved⟩⟩
  · rw [lPlace]
    rfl
  · rw [rPlace]
    rfl
  · change n.nextId = after.owners.nextId+1
    rw [NativeEarlyLoan14.borrow_counter issuedR,next,leftCounter]
  · intro q mem
    obtain ⟨qr,_,reg,_⟩ := heap.live q (by simp [mem])
    have smaller := (fence.bounds q (by simp [mem]) qr reg).1
    have above := room.above
    have domainDiff : q.address ≠ d.address := by
      have sep := heap.separated d (by simp) q (by simp [mem])
        (fun same => freshDomain (same.symm ▸ mem)) dr qr dreg reg
      exact NativeNormalize14.separate_headers sep
    have singletonDiff : q.address ≠ p.address := by rw [pPlace]; simp only; omega
    exact (borrow_frame issuedR q.address singletonDiff).trans
      ((elsewhere q.address (by simpa [pPlace] using singletonDiff)).trans
        (borrow_frame issuedL q.address domainDiff))
  · intro q mem
    have a := (NativeDomainOwners14.borrow_owner issuedR).2 q
    have b := (NativeDomainOwners14.borrow_owner issuedL).2 q
    change NativeNormalize14.read both.bytes n q = _
    simpa only [NativeNormalize14.read,a,b,borrowed] using preserved q (by simp [mem])

end RegexRel.SourceMatch.Trust.NativeDotOperands14
