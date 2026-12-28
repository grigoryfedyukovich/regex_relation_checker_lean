module

public import RegexRel.SourceMatch.Trust.NativeDotDomain14

/-! The class exit borrows its accumulator before calling the alphabet
constructor. The owned alphabet is then borrowed in the callee frame. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeAlphabetHeld14

open NativeDomainOwners14 (State Storage make reserve apartFrom)
open NativeLoan14 (Place Pointer borrow)
open NativeNormalize14 (Memory registered read view footprint)
open NativeSuffix14 (Fence header)
open NativeDotDomain14 (layout mark destIndex storage)
open NativeFrame14 (Stack Region setCell)
open NativeSetCall14 (Value)
open NativeSharedState14 (readShared)
open NativeFrameGuard14 (LiveShared)

structure Borrowed (s : State) (p : Place) (tracked : List Place) (limit : Nat)
    (ptr : Pointer) (after : Memory) : Prop where
  heap : NativeHeapGuard14.Valid s.bytes after tracked
  fence : Fence s.bytes after tracked limit
  place : ptr.place = p
  live : LiveShared after ptr
  regions : ∀ q, registered after q = registered s.owners q
  counter : after.nextId = s.owners.nextId
  future : NativeHistory14.Future s.owners after
  slots : ∀ q, q ≠ p.address → after.atAddress q = s.owners.atAddress q
  read : readShared s.bytes after ptr = read s.bytes s.owners p

theorem borrow_owned {s : State} {p : Place} {tracked : List Place} {limit : Nat}
    (own : NativeClassEntry14.Owned s.owners p)
    (heap : NativeHeapGuard14.Valid s.bytes s.owners tracked)
    (fence : Fence s.bytes s.owners tracked limit) (member : p ∈ tracked) :
    ∃ ptr after, borrow s.owners p.address p .shared = some (ptr,after) ∧
      Borrowed s p tracked limit ptr after := by
  obtain ⟨a,located,vacant⟩ := own
  obtain ⟨r,_,reg,_⟩ := heap.live p member
  have payload : a.payload = some r := by simpa [registered,located] using reg
  let ptr := NativeLoan14.issue p.address a .shared
  let after := NativeLoan14.store s.owners p.address (some (NativeLoan14.push a .shared))
  have ran : borrow s.owners p.address p .shared = some (ptr,after) := by
    simp [borrow,located,vacant,payload,ptr,after]
  obtain ⟨place,regions⟩ := NativeDomainOwners14.borrow_owner ran
  obtain ⟨_,live,slots⟩ := NativeFrameGuard14.borrow_shared_live ran
  have guard : NativeHeapGuard14.Valid s.bytes after tracked :=
    NativeHeapGuard14.preserve heap (NativeRegistry14.borrow_valid heap.registry ran)
      (fun q _ => regions q) (fun _ _ _ _ _ _ => rfl)
  have nextFence : Fence s.bytes after tracked limit := by
    refine ⟨?_,fence.bytes,?_⟩
    · intro q high
      have low := (fence.bounds p member r reg).1
      rw [slots q (by omega)]
      exact fence.memory q high
    · intro q mem region found
      exact fence.bounds q mem region ((regions q).symm.trans found)
  refine ⟨ptr,after,ran,guard,nextFence,place,live,regions,rfl,NativeHistory14.borrowed ran,slots,?_⟩
  simp only [NativeSharedState14.readShared_eq live,place,NativeNormalize14.read,regions]

private theorem reserve_alloc {s t p after} (ran : reserve s t = some (p,after)) :
    NativeLoan14.allocate s.owners t.header (t.region s) = some (p,after.owners) := by
  unfold reserve at ran
  split at ran
  · contradiction
  · simp only [Pure.pure,Bind.bind] at ran
    obtain ⟨⟨q,m⟩,allocated,eq⟩ := Option.bind_eq_some_iff.mp ran
    cases eq
    exact allocated

private theorem make_protected {s after : State} {p d : Place} {kept : List Place}
    {mode : Alphabet} {limit index : Nat}
    (valid : NativeHeapGuard14.Valid s.bytes s.owners kept) (fence : Fence s.bytes s.owners kept limit)
    (member : p ∈ kept) (above : limit ≤ header index)
    (ran : make s (layout mode index) mode none = some (after,d)) :
    make s (layout mode index) mode (some p) = some (after,d) := by
  obtain ⟨r,xs,reg,rd⟩ := valid.live p member
  have occupied : s.owners.atAddress p.address ≠ none := by
    intro missing
    simp [registered,NativeLoan14.locate,missing] at reg
  obtain ⟨ph,pd⟩ := fence.bounds p member r reg
  have oldId := NativeSuffix14.fresh_owner valid p member r reg
  unfold make at ran ⊢
  obtain ⟨⟨src,one⟩,rs,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨dst,two⟩,rt,ran⟩ := Option.bind_eq_some_iff.mp ran
  have aSrc := reserve_alloc rs
  have cOne := (NativeLoan14.allocate_spec aSrc).2.2.2.1
  obtain ⟨_,srcEq,regSrc,srcLive,oldOne⟩ := NativeDomainOwners14.reserve_spec rs
  obtain ⟨_,dstEq,regDst,_,oldTwo⟩ := NativeDomainOwners14.reserve_spec rt
  have pOne := oldOne p.address occupied
  have pTwo := (oldTwo p.address (pOne.symm ▸ occupied)).trans pOne
  have pReg := (NativeHeapGuard14.registered_frame pTwo).trans reg
  have srcReg := (NativeHeapGuard14.registered_frame (oldTwo src.address srcLive)).trans regSrc
  have lowDst : limit ≤ header (destIndex mode index) := by
    rw [NativeDotDomain14.consecutive]
    unfold NativeSuffix14.endAddress NativeSuffix14.data
    omega
  have source : NativeDomain14.apart ⟨r,view p⟩
      ⟨(layout mode index).scratch.region s,view src⟩ := by
    simp only [NativeDomain14.apart,NativeBinary14.separate,NativeBinary14.disjoint,NativeNormalize14.view,
      srcEq,layout,storage,Storage.region,NativeSuffix14.data] at *
    omega
  have dest : NativeDomain14.apart ⟨r,view p⟩
      ⟨(layout mode index).domain.region one,view dst⟩ := by
    simp only [NativeDomain14.apart,NativeBinary14.separate,NativeBinary14.disjoint,NativeNormalize14.view,
      dstEq,layout,storage,Storage.region,NativeSuffix14.data,cOne] at *
    omega
  simpa [rs,rt,apartFrom,State.slot,pReg,srcReg,regDst,source,dest] using ran


structure Arguments where
  state : State
  frame : Stack Value
  domain : Place
  accLoan : Pointer
  domainLoan : Pointer

def Arguments.left (args : Arguments) (clip : Bool) : Pointer :=
  if clip then args.accLoan else args.domainLoan

def Arguments.right (args : Arguments) (clip : Bool) : Pointer :=
  if clip then args.domainLoan else args.accLoan

open NativeDomainOwners14 (localFrame vacant domainLocal borrowLocal borrowLocalFrom
  alphabetSite ownLocal)

def prepare (s : State) (p : Place) (mode : Alphabet) (index : Nat) (clip : Bool) :
    Option Arguments := do
  let (arg,m) ← borrow s.owners p.address p .shared
  let (made,d) ← make ⟨s.bytes,m⟩ (layout mode index) mode (some p)
  let frame ← ownLocal vacant (domainLocal clip) d
  let frame ← NativeFrame14.init 10 localFrame frame 1 (.shared arg)
  let (ready,frame,ptr) ← borrowLocalFrom made frame (domainLocal clip) (borrowLocal clip)
  return ⟨ready,frame,d,arg,ptr⟩

structure Ready (s : State) (p : Place) (kept : List Place)
    (mode : Alphabet) (index : Nat) (clip : Bool) (args : Arguments) : Prop where
  heap : NativeHeapGuard14.Valid args.state.bytes args.state.owners (p :: args.domain :: kept)
  fence : Fence args.state.bytes args.state.owners (p :: args.domain :: kept) (mark mode index)
  place : args.domain = ⟨header (destIndex mode index),s.owners.nextId + 1,0⟩
  distinct : args.domain ∉ p :: kept
  accPlace : args.accLoan.place = p
  domainPlace : args.domainLoan.place = args.domain
  accLive : LiveShared args.state.owners args.accLoan
  domainLive : LiveShared args.state.owners args.domainLoan
  accRead : readShared args.state.bytes args.state.owners args.accLoan = read s.bytes s.owners p
  domainRead : (readShared args.state.bytes args.state.owners args.domainLoan).map
    (List.map MirNormalization14.project) = some (RustCharsetPrimitives.alphabetIntervals mode)
  frameAcc : args.frame 1 = .initialized (.shared args.accLoan)
  frameDomain : args.frame (borrowLocal clip) = .initialized (.shared args.domainLoan)
  frameOwner : args.frame (domainLocal clip) = .initialized (.owned args.domain)
  frameLeft : args.frame (alphabetSite clip).left = .initialized (.shared (args.left clip))
  frameRight : args.frame (alphabetSite clip).right = .initialized (.shared (args.right clip))
  frameDest : (args.frame (alphabetSite clip).dst).value = none
  future : NativeHistory14.Future s.owners args.state.owners
  counter : args.state.owners.nextId = s.owners.nextId + 2
  slots : ∀ (q : Place) (_member : q ∈ kept), args.state.owners.atAddress q.address = s.owners.atAddress q.address
  bytes : ∀ (q : Place) (_member : q ∈ p :: kept) (r : NativeSet14.Region),
    registered s.owners q = some r → ∀ j, footprint q r j → args.state.bytes j = s.bytes j

theorem succeeds {s : State} {p : Place} {kept : List Place} {mode : Alphabet}
    {limit index : Nat} {clip : Bool} {cap : Nat} {f : Region} {stack : Stack Value}
    (loop : NativeClassEntry14.Loop cap f stack s.bytes s.owners p kept)
    (fence : Fence s.bytes s.owners (p :: kept) limit)
    (above : limit ≤ header index) (positive : 0 < index) (bound : mark mode index ≤ 2^64) :
    ∃ args, prepare s p mode index clip = some args ∧ Ready s p kept mode index clip args := by
  obtain ⟨arg,m,issued,early⟩ := borrow_owned loop.owner loop.heap fence (by simp)
  let borrowed : State := ⟨s.bytes,m⟩
  obtain ⟨made,d,ran,domain⟩ := NativeDotDomain14.succeeds
    (s := borrowed) early.heap early.fence above positive bound
  have built := make_protected early.heap early.fence (p := p) (by simp) above ran
  change make ⟨s.bytes,m⟩ (layout mode index) mode (some p) = some (made,d) at built
  have perm : ∀ (q : Place), q ∈ p :: d :: kept → q ∈ d :: p :: kept := by
    simp [or_left_comm]
  have heap := NativeClassEntry14.restrict domain.heap perm
  have marked := domain.fence.restrict perm
  obtain ⟨ptr,last,issuedD,dom⟩ := borrow_owned domain.owned heap marked (by simp)
  have lowDst : limit ≤ header (destIndex mode index) := by
    rw [NativeDotDomain14.consecutive]
    unfold NativeSuffix14.endAddress NativeSuffix14.data
    omega
  have away (q : Place) (member : q ∈ p :: kept) : q.address ≠ d.address := by
    obtain ⟨r,_,reg,_⟩ := loop.heap.live q member
    have h := (fence.bounds q member r reg).1
    have eq := congrArg Place.address domain.place
    change d.address = header (destIndex mode index) at eq
    omega
  have lastSlot (q : Place) (mem : q ∈ p :: kept) :
      last.atAddress q.address = m.atAddress q.address :=
    (dom.slots q.address (away q mem)).trans (domain.slots q mem)
  have oldLive : LiveShared last arg := early.live.memory
    (by rw [early.place]; exact lastSlot p (by simp))
  have bytesSame (q : Place) (mem : q ∈ p :: kept) (r : NativeSet14.Region)
      (rg : registered s.owners q = some r) (i : Nat) (hit : footprint q r i) :
      made.bytes i = s.bytes i :=
    domain.bytes q mem r ((early.regions q).trans rg) i hit
  have oldRead : readShared made.bytes last arg = read s.bytes s.owners p := by
    obtain ⟨r,xs,reg,rd⟩ := loop.heap.live p (by simp)
    have lastReg := (NativeHeapGuard14.registered_frame (lastSlot p (by simp))).trans
      ((early.regions p).trans reg)
    have keptRead := NativeHeapGuard14.read_frame rd (bytesSame p (by simp) r reg)
    simp [NativeSharedState14.readShared_eq oldLive,early.place,
      NativeNormalize14.read,reg,lastReg,rd,keptRead]
  have keptSlot (q : Place) (mem : q ∈ kept) :
      last.atAddress q.address = s.owners.atAddress q.address := by
    obtain ⟨r,_,rp,_⟩ := loop.heap.live p (by simp)
    obtain ⟨t,_,rt,_⟩ := loop.heap.live q (by simp [mem])
    have diff : p ≠ q := fun eq => loop.distinct (eq ▸ mem)
    have sep := loop.heap.separated p (by simp) q (by simp [mem]) diff r t rp rt
    exact (lastSlot q (by simp [mem])).trans (early.slots q.address (NativeNormalize14.separate_headers sep))
  let own := setCell vacant (domainLocal clip) (.initialized (.owned d))
  let one := setCell own 1 (.initialized (.shared arg))
  let operands := setCell one (borrowLocal clip) (.initialized (.shared ptr))
  let args : Arguments := ⟨⟨made.bytes,last⟩,operands,d,arg,ptr⟩
  have installOwned : ownLocal vacant (domainLocal clip) d = some own := by cases clip <;> rfl
  have installOne : NativeFrame14.init 10 localFrame own 1 (.shared arg) = some one := by
    cases clip <;> rfl
  have installBoth : borrowLocalFrom made one (domainLocal clip) (borrowLocal clip) =
      some (⟨made.bytes,last⟩,operands,ptr) := by
    have owned : NativeDomainOwners14.ownedAt one (domainLocal clip) = some d := by cases clip <;> rfl
    have init : NativeFrame14.init 10 localFrame one (borrowLocal clip) (.shared ptr) =
        some operands := by cases clip <;> rfl
    simp [borrowLocalFrom,owned,issuedD,init]
  refine ⟨args,by simp [prepare,issued,built,installOwned,installOne,installBoth,args],?_⟩
  have domainRead :
      (readShared made.bytes last ptr).map (List.map MirNormalization14.project) =
        some (RustCharsetPrimitives.alphabetIntervals mode) := by
    rw [dom.read]
    exact (NativeDomainOwners14.State.read_words made d).symm.trans domain.value
  have domainPlace : d = ⟨header (destIndex mode index),s.owners.nextId + 1,0⟩ := by
    exact domain.place.trans (by rw [show borrowed.owners.nextId = s.owners.nextId from early.counter])
  refine ⟨dom.heap,dom.fence,domainPlace,fun mem => away d mem rfl,early.place,dom.place,
    oldLive,dom.live,oldRead,domainRead,?_,?_,?_,?_,?_,?_,
    early.future.trans (domain.future.trans dom.future),?_,keptSlot,bytesSame⟩
  all_goals try cases clip <;> rfl
  exact dom.counter.trans (domain.counter.trans (by
    rw [show borrowed.owners.nextId = s.owners.nextId from early.counter]))

end RegexRel.SourceMatch.Trust.NativeAlphabetHeld14
