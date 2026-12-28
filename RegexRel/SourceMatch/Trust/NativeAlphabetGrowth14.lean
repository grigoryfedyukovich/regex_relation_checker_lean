module

public import RegexRel.SourceMatch.Trust.NativeDomainOwners14
public import RegexRel.SourceMatch.Trust.NativeGrowingCalls14
public import RegexRel.SourceMatch.Trust.NativeGrowSuffix14
public import RegexRel.SourceMatch.Trust.NativePaidGrowth14
public import RegexRel.SourceMatch.Trust.NativeSharedState14
public import RegexRel.SourceMatch.Trust.NativeHistory14

/-! Paid growth at the binary call inside class complement or clipping.
The stack determines the operand order. Each shared argument resolves in
the live caller registry before the empty result is published. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeAlphabetGrowth14

open NativeDomainOwners14 (State localFrame alphabetSite)
open NativeLoan14 (Place Pointer)
open NativeDomain14 (Slot apart fetch)
open NativeNormalize14 (Memory registered view footprint)
open NativeFrame14 (Stack)
open NativeSetCall14 (Value)
open NativeTransfer14 (receiver)
open MirNormalization14 (WordInterval project)
open NativeGrowSuffix14 (Budget Bounds)
open NativeSuffix14 (Fence header data)

def operands (clip : Bool) : List MirFrame14.Operand :=
  [NativeSetCall14.operand (alphabetSite clip), .copy (alphabetSite clip).right]

def operation (clip : Bool) : NativeGrowingCalls14.Op := if clip then .intersect else .subtract

def emitted (clip : Bool) (xs ys : List WordInterval) : List WordInterval :=
  if clip then NativeIntersect14.intersectWords xs ys else NativeSubtract14.subtractWords xs ys

structure Prepared where
  left : Pointer
  right : Pointer
  a : Slot
  b : Slot
  xs : List WordInterval
  ys : List WordInterval
  result : Place
  memory : Memory
  frame : Stack Value
  growth : NativeGrow14.State

def Prepared.pay (p : Prepared) (clip : Bool) (funds : Nat) : NativePaidGrowth14.Result :=
  NativePaidGrowth14.fold [p.a,p.b] p.growth funds (emitted clip p.xs p.ys)

def prepare (clip : Bool) (s : State) (frame : Stack Value) (kept : List Place) (index : Nat)
    (bank : List NativeGrow14.Allocation) : Option Prepared := do
  let ([.shared l,.shared r], after) ←
    NativeFrame14.collect 10 localFrame NativeSetCall14.copyable frame (operands clip) | none
  let a ← receiver s.owners l
  let b ← receiver s.owners r
  let xs ← fetch s.bytes a
  let ys ← fetch s.bytes b
  let (result,bytes,memory) ← NativeHeapGuard14.checkedAllocatePublish s.bytes s.owners
    (l.place :: r.place :: kept) (header index) (data index) 0 []
  return ⟨l,r,a,b,xs,ys,result,memory,after,⟨bytes,⟨NativeHeapGuard14.fresh s.owners
    (data index) 0,view result⟩,bank⟩⟩

def run (clip : Bool) (s : State) (frame : Stack Value) (kept : List Place) (index : Nat)
    (bank : List NativeGrow14.Allocation) (funds : Nat) : Option (Prepared × NativePaidGrowth14.Result) := do
  let p ← prepare clip s frame kept index bank
  return (p,p.pay clip funds)

structure Ready (before : State) (kept : List Place) (index : Nat) (p : Prepared) : Prop where
  heap : NativeHeapGuard14.Valid p.growth.bytes p.memory (p.result :: p.left.place :: p.right.place :: kept)
  fence : Fence p.growth.bytes p.memory (p.result :: p.left.place :: p.right.place :: kept) (data index)
  leftLive : NativeFrameGuard14.LiveShared p.memory p.left
  rightLive : NativeFrameGuard14.LiveShared p.memory p.right
  leftResolved : receiver p.memory p.left = some p.a
  rightResolved : receiver p.memory p.right = some p.b
  leftRead : fetch p.growth.bytes p.a = some p.xs
  rightRead : fetch p.growth.bytes p.b = some p.ys
  empty : fetch p.growth.bytes p.growth.slot = some []
  apart : NativeSubtract14.Separated p.a p.b p.growth.slot
  cap : p.growth.slot.region.capacity = 0
  location : p.growth.slot.place.header = header index
  outputView : p.growth.slot.place = view p.result
  outputReg : registered p.memory p.result = some p.growth.slot.region
  resultLocated : NativeLoan14.locate p.memory p.result.address p.result =
    some ⟨before.owners.nextId,0,0,some p.growth.slot.region,[]⟩
  future : NativeHistory14.Future before.owners p.memory
  allocations : ∀ q ∈ kept, p.memory.atAddress q.address = before.owners.atAddress q.address
  inputBounds : ∀ a ∈ [p.a,p.b], Bounds (data index) a
  outputBounds : Bounds (data index) p.growth.slot
  regions : ∀ q ∈ kept, registered p.memory q = registered before.owners q
  below : ∀ q, q < header index → p.growth.bytes q = before.bytes q

private theorem receiver_exact {m : Memory} {ptr : Pointer} {r : NativeSet14.Region}
    (alive : NativeFrameGuard14.LiveShared m ptr) (reg : registered m ptr.place = some r) :
    receiver m ptr = some ⟨r,view ptr.place⟩ := by
  obtain ⟨a,located,found,id,_,_⟩ := alive.locate
  have payload : a.payload = some r := by
    simpa [registered,NativeLoan14.locate,found,id] using reg
  simp [receiver,alive.1,NativeLoan14.read,located,payload]

private theorem apart_slots {bytes p q r t xs ys}
    (sep : NativeNormalize14.separate p q r t)
    (left : NativeSet14.read bytes r (view p) = some xs)
    (right : NativeSet14.read bytes t (view q) = some ys) :
    apart ⟨r,view p⟩ ⟨t,view q⟩ := by
  have l : r.owner = p.id := (NativeSet14.read_spec left).1.2.1
  have rr : t.owner = q.id := (NativeSet14.read_spec right).1.2.1
  exact ⟨by rw [l,rr]; exact sep.1,sep.2⟩

theorem collect {frame : Stack Value} {l r : Pointer} (clip : Bool)
    (left : frame (alphabetSite clip).left = .initialized (.shared l))
    (right : frame (alphabetSite clip).right = .initialized (.shared r)) :
    ∃ after, NativeFrame14.collect 10 localFrame NativeSetCall14.copyable frame (operands clip) =
      some ([.shared l,.shared r],after) ∧
      after = NativeSetCall14.moved (alphabetSite clip) localFrame frame := by
  cases clip <;>
    simp [operands,alphabetSite,NativeDomainOwners14.complementSite,NativeDomainOwners14.clippedSite,
      NativeSetCall14.operand,NativeSetCall14.moved,NativeFrame14.collect,NativeFrame14.fetch,
      localFrame,NativeFrame14.Region.locate,
      NativeFrame14.Cell.value,NativeSetCall14.copyable] at left right ⊢ <;> simp [NativeFrame14.setCell,left,right]

theorem prepare_exact {clip : Bool} {s : State} {frame after : Stack Value} {l r : Pointer}
    {kept : List Place} {limit index : Nat} {bank : List NativeGrow14.Allocation}
    (collected : NativeFrame14.collect 10 localFrame NativeSetCall14.copyable frame (operands clip) =
      some ([.shared l,.shared r],after))
    (leftLive : NativeFrameGuard14.LiveShared s.owners l)
    (rightLive : NativeFrameGuard14.LiveShared s.owners r)
    (different : l.place ≠ r.place)
    (valid : NativeHeapGuard14.Valid s.bytes s.owners (l.place :: r.place :: kept))
    (fence : Fence s.bytes s.owners (l.place :: r.place :: kept) limit)
    (room : NativeSuffix14.Space limit index 0) :
    ∃ p, prepare clip s frame kept index bank = some p ∧ Ready s kept index p ∧
      p.left = l ∧ p.right = r ∧ p.frame = after ∧ p.growth.plan = bank ∧
      NativeSharedState14.readShared s.bytes s.owners l = some p.xs ∧
      NativeSharedState14.readShared s.bytes s.owners r = some p.ys := by
  obtain ⟨result,bytes,memory,alloc,placeEq,_,keptHeap,empty,keptFence⟩ :=
    NativeSuffix14.allocate [] valid fence room
  obtain ⟨_,located,_,survive,byteFrame⟩ := NativeHeapGuard14.checked_extend valid alloc
  let d : Slot := ⟨NativeHeapGuard14.fresh s.owners (data index) 0,view result⟩
  have outputReg : registered memory result = some d.region := by simp [registered,located,d]
  have emptyRead : fetch bytes d = some [] := by simpa [NativeNormalize14.read,outputReg,fetch,d] using empty
  obtain ⟨lr,xs,lreg,lread⟩ := valid.live l.place (by simp)
  obtain ⟨rr,ys,rreg,rread⟩ := valid.live r.place (by simp)
  let a : Slot := ⟨lr,view l.place⟩
  let b : Slot := ⟨rr,view r.place⟩
  have lbefore : fetch s.bytes a = some xs := lread
  have rbefore : fetch s.bytes b = some ys := rread
  have lnew := (survive l.place (by simp)).1.trans lreg
  have rnew := (survive r.place (by simp)).1.trans rreg
  have lafter : fetch bytes a = some xs := by
    simpa [NativeNormalize14.read,lnew,lreg,lread,a,fetch] using (survive l.place (by simp)).2
  have rafter : fetch bytes b = some ys := by
    simpa [NativeNormalize14.read,rnew,rreg,rread,b,fetch] using (survive r.place (by simp)).2
  have identity (q : Place) (mem : q ∈ l.place :: r.place :: kept) (rr : NativeSet14.Region)
      (reg : registered s.owners q = some rr) : q.address ≠ result.address := by
    have bound := (fence.bounds q mem rr reg).1
    have top := room.above
    rw [placeEq]
    change q.address ≠ header index
    omega
  have allocated : NativeLoan14.allocate s.owners (header index) d.region = some (result,memory) := by
    obtain ⟨_,raw⟩ := NativeHeapGuard14.checked_allocatePublish_spec alloc
    unfold NativeHeapGuard14.allocatePublish at raw
    obtain ⟨⟨q,m⟩,reg,raw⟩ := Option.bind_eq_some_iff.mp raw
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp raw
    cases eq
    exact reg
  have elsewhere := (NativeLoan14.allocate_spec allocated).2.2.2.2
  have alive (ptr : Pointer) (live : NativeFrameGuard14.LiveShared s.owners ptr)
      (addr : ptr.place.address ≠ result.address) : NativeFrameGuard14.LiveShared memory ptr :=
    live.memory (elsewhere _ (by simpa [placeEq] using addr))
  have leftAddr := identity l.place (by simp) lr lreg
  have rightAddr := identity r.place (by simp) rr rreg
  have leftAfter := alive l leftLive leftAddr
  have rightAfter := alive r rightLive rightAddr
  have ab := apart_slots (valid.separated l.place (by simp) r.place (by simp) different
    lr rr lreg rreg) lread rread
  have ad := apart_slots (keptHeap.separated l.place (by simp) result (by simp)
    (fun eq => leftAddr (congrArg Place.address eq)) lr d.region lnew outputReg) lafter emptyRead
  have bd := apart_slots (keptHeap.separated r.place (by simp) result (by simp)
    (fun eq => rightAddr (congrArg Place.address eq)) rr d.region rnew outputReg) rafter emptyRead
  let p : Prepared := ⟨l,r,a,b,xs,ys,result,memory,after,⟨bytes,d,bank⟩⟩
  refine ⟨p,?_,⟨keptHeap,by simpa [NativeSuffix14.endAddress,p] using keptFence,
    leftAfter,rightAfter,receiver_exact leftAfter lnew,receiver_exact rightAfter rnew,
    lafter,rafter,emptyRead,⟨ab,ad,bd⟩,rfl,congrArg Place.address placeEq,rfl,outputReg,located,NativeHistory14.allocated allocated,?_,
    ?_,keptFence.bounds result (by simp) d.region outputReg,?_,?_⟩,rfl,rfl,rfl,rfl,?_,?_⟩
  · simp [prepare,collected,receiver_exact leftLive lreg,receiver_exact rightLive rreg,
      lbefore,rbefore,show NativeHeapGuard14.checkedAllocatePublish s.bytes s.owners (l.place :: r.place :: kept) (header index) (data index) 0 [] = some (result,bytes,memory) from alloc,p,a,b,d]
  · intro q mem
    obtain ⟨qr,_,reg,_⟩ := valid.live q (by simp [mem])
    exact elsewhere q.address (by simpa [placeEq] using identity q (by simp [mem]) qr reg)
  · intro slot h
    rcases List.mem_cons.mp h with h | h
    · subst slot
      exact keptFence.bounds l.place (by simp) lr lnew
    · have h := List.mem_singleton.mp h
      subst slot
      exact keptFence.bounds r.place (by simp) rr rnew
  · intro q mem
    exact (survive q (by simp [mem])).1
  · intro q below
    apply byteFrame
    simp only [footprint,placeEq,NativeHeapGuard14.fresh,List.length_nil]
    omega
  · rw [NativeSharedState14.readShared_eq leftLive]
    simp [NativeNormalize14.read,lreg,lread,p]
  · rw [NativeSharedState14.readShared_eq rightLive]
    simp [NativeNormalize14.read,rreg,rread,p]

theorem call_row (image : NativeSetCall14.Input raw manifest) (clip : Bool) :
    (image.raw.capture.image.splitOn "\n")[(alphabetSite clip).line-1]? =
      some (alphabetSite clip).render :=
  (image.site (NativeDomainOwners14.alphabet_member clip)).2.2

theorem complete {before kept index p clip funds} (ready : Ready before kept index p)
    (complete : (p.pay clip funds).stop = none) :
    NativeGrowingCalls14.body (operation clip) p.a p.b p.growth = some (p.pay clip funds).state ∧
    NativeDomain14.values (p.pay clip funds).state.bytes (p.pay clip funds).state.slot =
      some ((emitted clip p.xs p.ys).map project) := by
  have fold := NativePaidGrowth14.fold_success complete
  have read := NativeGrow14.fold_exact ready.empty fold
  have out : fetch (p.pay clip funds).state.bytes (p.pay clip funds).state.slot =
      some (emitted clip p.xs p.ys) := by simpa [Prepared.pay] using read
  refine ⟨?_,by simp [NativeDomain14.values,out]⟩
  cases clip
  · exact (NativeSubtract14.subtract_agrees_fold ready.leftRead ready.rightRead ready.empty
      ready.apart).trans fold
  · exact (NativeIntersect14.intersect_agrees_fold ready.leftRead ready.rightRead ready.empty
      ready.apart).trans fold

def upper (clip : Bool) (xs ys : List WordInterval) : Nat :=
  NativeGrowingCalls14.upper (operation clip) xs.length ys.length

theorem emitted_bound (clip : Bool) (xs ys : List WordInterval) :
    (emitted clip xs ys).length ≤ upper clip xs ys := by
  cases clip
  · exact (NativeSubtract14.subtractWords_length xs ys).le.trans
      (NativeGrowingCalls14.subtract_upper xs ys)
  · exact NativeGrowingCalls14.intersect_upper xs ys

structure Admitted (before : State) (kept : List Place) (index : Nat) (clip : Bool)
    (p : Prepared) (bankUpper : Nat) : Prop where
  ready : Ready before kept index p
  bank : p.growth.plan = NativeGrowSuffix14.plan (data index) bankUpper 0
  planned : NativeGrow14.PlanReady [p.a,p.b] p.growth 0 (emitted clip p.xs p.ys).length

theorem admit {before kept index clip p bankUpper}
    (ready : Ready before kept index p)
    (bank : p.growth.plan = NativeGrowSuffix14.plan (data index) bankUpper 0)
    (budget : Budget (data index) bankUpper)
    (bound : (emitted clip p.xs p.ys).length ≤ bankUpper) :
    Admitted before kept index clip p bankUpper := by
  have apart : NativeGrow14.allApart [p.a,p.b] p.growth.slot = true := by
    rw [NativeGrow14.allApart_iff]
    intro t h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact ready.apart.2.1
    · exact ready.apart.2.2
  have pos : 0 < data index := by unfold data; omega
  have alignment : data index % 8 = 0 := by unfold data header; omega
  have planned := NativeGrowSuffix14.ready ready.fence (Nat.le_refl _) pos alignment
    ready.inputBounds ready.outputBounds apart budget (Nat.zero_le _) (by simpa using bound)
  have eq : (⟨p.growth.bytes,p.growth.slot,NativeGrowSuffix14.plan (data index) bankUpper
      p.growth.slot.region.capacity⟩ : NativeGrow14.State) = p.growth := by
    rw [ready.cap,← bank]
  exact ⟨ready,bank,eq ▸ planned⟩

private theorem pay_enough {ops start out words funds}
    (native : NativeGrow14.fold ops start words = some out)
    (bank : (start.plan.map NativePaidGrowth14.allocationBytes).sum ≤ funds) :
    (NativePaidGrowth14.fold ops start funds words).stop = none := by
  induction words generalizing start funds with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨mid,one,tail⟩ := Option.bind_eq_some_iff.mp native
    obtain ⟨used,prices,cost⟩ := NativePaidGrowth14.charge_plan one
    rw [prices,List.map_append,List.sum_append,← cost] at bank
    have fit : NativePaidGrowth14.charge start mid ≤ funds := by omega
    have step := NativePaidGrowth14.step_ok_iff.mpr ⟨one,fit,rfl⟩
    simpa [NativePaidGrowth14.fold,step] using
      ih (funds := funds - NativePaidGrowth14.charge start mid) tail (by omega)

theorem funded {before kept index clip p bankUpper funds}
    (admitted : Admitted before kept index clip p bankUpper)
    (enough : (p.growth.plan.map NativePaidGrowth14.allocationBytes).sum ≤ funds) :
    (p.pay clip funds).stop = none := by
  obtain ⟨out,native⟩ := NativeGrow14.fold_attempt admitted.ready.empty admitted.planned
  exact pay_enough native enough

theorem prefix_preserved {before kept index clip p bankUpper} (admitted : Admitted before kept index clip p bankUpper)
    (funds : Nat) :
    fetch (p.pay clip funds).state.bytes (p.pay clip funds).state.slot =
      some ((emitted clip p.xs p.ys).take (p.pay clip funds).accepted) ∧
    fetch (p.pay clip funds).state.bytes p.a = some p.xs ∧
    fetch (p.pay clip funds).state.bytes p.b = some p.ys ∧
    ∀ q, q < header index → (p.pay clip funds).state.bytes q = before.bytes q := by
  have paid := (NativePaidGrowth14.fold_spec [p.a,p.b] p.growth funds (emitted clip p.xs p.ys)).1
  have result := (paid.valid admitted.ready.empty admitted.planned.1).1
  refine ⟨result,NativeGrow14.fold_preserved paid.native (by simp) admitted.ready.leftRead,
    NativeGrow14.fold_preserved paid.native (by simp) admitted.ready.rightRead,?_⟩
  intro q below
  refine (NativeGrow14.fold_frame paid.native q ?_ ?_ ?_).trans (admitted.ready.below q below)
  · exact Or.inl (admitted.ready.location.symm ▸ below)
  · rw [NativeGrow14.Outside,admitted.ready.cap]
    omega
  · intro a mem
    rw [admitted.bank] at mem
    have floor := NativeGrowSuffix14.plan_floor mem
    unfold data at floor
    exact Or.inl (by omega)

theorem complete_pinned (image : NativeSetCall14.Input raw manifest)
    {before kept index p clip funds} (ready : Ready before kept index p)
    (done : (p.pay clip funds).stop = none) :
    (image.raw.capture.image.splitOn "\n")[(alphabetSite clip).line-1]? =
      some (alphabetSite clip).render ∧
    NativeGrowingCalls14.body (operation clip) p.a p.b p.growth = some (p.pay clip funds).state ∧
    NativeGrowingCalls14.graph image.image.program (operation clip) (p.xs.map project) (p.ys.map project) =
      some (.ok ((emitted clip p.xs p.ys).map project)) ∧
    NativeDomain14.values (p.pay clip funds).state.bytes (p.pay clip funds).state.slot =
      some ((emitted clip p.xs p.ys).map project) := by
  obtain ⟨ran,result⟩ := complete ready done
  refine ⟨call_row image clip,ran,?_,result⟩
  cases clip
  · simp [operation,NativeGrowingCalls14.graph,CharsetAdmission12.Program.subtract_exact,
      MatchRelA3Charset.pinned_subtract_exact,emitted,NativeSubtract14.subtractWords_project]
  · have left := NativeSet14.width ready.leftRead
    have right := NativeSet14.width ready.rightRead
    simp only [operation,ite_true,NativeGrowingCalls14.graph,CharsetAdmission12.Program.intersect_exact,
      emitted,NativeIntersect14.intersectWords_project]
    rw [MatchRelA3Charset.pinned_intersect_exact _ _ (by simp only [List.length_map]; omega) (by simp only [List.length_map]; omega)]

end RegexRel.SourceMatch.Trust.NativeAlphabetGrowth14
