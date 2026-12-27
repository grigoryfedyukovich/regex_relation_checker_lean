module

public import RegexRel.SourceMatch.Trust.NativeSetCall14

/-! The complement, clipped and any callers, from owned inputs and fresh
local storage through the actual direct set-call sites and their continuations.
Places identify allocations. Moving an owned local transfers its place, and
does not move the bytes of the allocation it owns. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeDomainOwners14

open MirIntervalBytes14 (Heap)
open MirNormalization14 (project)
open NativeLoan14 (Place Pointer allocate borrow release free)
open NativeNormalize14 (Memory registered view footprint)
open NativeDomain14 (Slot apart fetch values)
open NativeSetCall14 (Site Value)
open NativeFrame14 (Stack setCell)

structure State where
  bytes : Heap
  owners : Memory

def State.slot (s : State) (p : Place) : Option Slot :=
  (registered s.owners p).map fun r => ⟨r,view p⟩

def State.read (s : State) (p : Place) : Option (List Interval) :=
  (s.slot p).bind (values s.bytes)

structure Storage where
  header : Nat
  data : Nat
  capacity : Nat

/-- The native allocator chooses fresh identities here. A storage request
    supplies the available addresses and capacity, never an identity or loan. -/
def Storage.region (t : Storage) (s : State) : NativeSet14.Region :=
  ⟨s.owners.nextId,0,t.data,t.capacity,true⟩

def reserve (s : State) (t : Storage) : Option (Place × State) := do
  if !(VecPayload14.vacant s.bytes t.header 3 &&
      VecPayload14.vacant s.bytes t.data t.capacity) then none else pure ()
  let (p,m) ← allocate s.owners t.header (t.region s)
  return (p,⟨s.bytes,m⟩)

def apartFrom (s : State) (a b : Place) : Bool :=
  match s.slot a, s.slot b with
  | some x, some y => decide (apart x y)
  | _, _ => false

def complementSite : Site := ⟨30689,.subtract,0,6,true,1,4⟩
def clippedSite : Site := ⟨30724,.intersect,0,1,false,3,4⟩
def dotSite : Site := ⟨29918,.subtract,6,7,true,8,6⟩

def alphabetSite (clip : Bool) : Site := if clip then clippedSite else complementSite
def domainLocal (clip : Bool) : Nat := if clip then 4 else 3
def borrowLocal (clip : Bool) : Nat := if clip then 3 else 6

def relocation (rows : List String) : Bool :=
  NativeSetCall14.checked rows &&
  NativeAdmission14.check rows PublicPin.pin30663 &&
  NativeAdmission14.check rows PublicPin.pin30701 &&
  NativeAdmission14.check rows PublicPin.pin29880

structure DomainStorage where
  scratch : Storage
  domain : Storage

/-- The result of from_u32_intervals is registered in the allocated
    domain local, and the moved vector at the scratch place is retired. -/
def make (s : State) (layout : DomainStorage) (mode : Alphabet)
    (keep : Option Place) : Option (State × Place) := do
  let (src,s) ← reserve s layout.scratch
  let (dst,s) ← reserve s layout.domain
  if keep.all (fun p => apartFrom s p src && apartFrom s p dst) then
    let (bytes,m) ← NativeConstants14.run s.bytes s.owners src dst (.alphabet mode)
    return (⟨bytes,m⟩,dst)
  else none

/-- The allocation used by the Box constructor is the one registered as
    the singleton local. Its allocated place determines the allocation token. -/
def makeNewline (s : State) (t : Storage) (domain : Place) : Option (State × Place) := do
  if h : t.data < 2^64 ∧ 0 < s.owners.nextId ∧ t.capacity = 1 then
    let (p,s) ← reserve s t
    let temp : NativeDomain14.Temp := ⟨p.id-1,⟨t.data,h.1⟩,view p⟩
    if apartFrom s domain p = true ∧ NativeDomain14.valid s.bytes temp then
      let bytes ← NativeConstruct14.singleton s.bytes temp.owner temp.address temp.target
        RustCharsetAlphabet.newline
      return ({s with bytes := bytes},p)
    else none
  else none

def localFrame : NativeFrame14.Region := ⟨0,10⟩

def vacant : Stack Value := fun _ => .vacant

def ownLocal (frame : Stack Value) (n : Nat) (p : Place) : Option (Stack Value) :=
  NativeFrame14.init 10 localFrame frame n (.owned p)

def ownedAt (frame : Stack Value) (n : Nat) : Option Place := do
  let .owned p ← (frame n).value | none
  return p

/-- Issues each shared reference from the place of its owned source local. -/
def borrowLocalFrom (s : State) (frame : Stack Value) (src dst : Nat) :
    Option (State × Stack Value × Pointer) := do
  let p ← ownedAt frame src
  let (ptr,m) ← borrow s.owners p.address p .shared
  let frame ← NativeFrame14.init 10 localFrame frame dst (.shared ptr)
  return (⟨s.bytes,m⟩,frame,ptr)

def releaseLocal (s : State) (ptr : Pointer) : Option State :=
  (release s.owners ptr.place.address ptr).map fun m => ⟨s.bytes,m⟩

/-- The drop checks that the owner is live and has no outstanding loans.
    The kept values have disjoint footprints from the storage being freed. -/
def dropLocal (s : State) (frame : Stack Value) (n : Nat) (kept : List Place) :
    Option (State × Stack Value) := do
  let (.owned p, frame) ← NativeFrame14.fetch 10 localFrame NativeSetCall14.copyable frame (.move n) | none
  if kept.all (fun k => apartFrom s k p) then
    let r ← registered s.owners p
    let owners ← free s.owners p.address p
    return (⟨NativeNormalize14.clear s.bytes p r,owners⟩,frame)
  else none

def moveLocal (frame : Stack Value) (src dst : Nat) : Option (Stack Value) := do
  let (.owned p, frame) ← NativeFrame14.fetch 10 localFrame NativeSetCall14.copyable frame (.move src) | none
  ownLocal frame dst p

/-- The reservation comes from a fresh allocation. The call resolves the
    arguments from the frame and live shared loans, and publishes its own
    result. The caller continues at the returned basic block. -/
def callLocal (site : Site) (s : State) (frame : Stack Value) (dest : Storage) :
    Option (State × Stack Value × Nat) := do
  let (dst,s) ← reserve s dest
  let slots : NativeSetCall14.Reservation := fun k => if k = site.dst then some dst else none
  let (bytes,frame,next) ← NativeSetCall14.call site 10 localFrame frame slots s.bytes s.owners
  return (⟨bytes,s.owners⟩,frame,next)

structure Returned where
  state : State
  frame : Stack Value
  result : Place
  block : Nat

def finish (s : State) (frame : Stack Value) (block : Nat) : Option Returned := do
  let p ← ownedAt frame 0
  return ⟨s,frame,p,block⟩

/-- Complement and clipping accept a borrowed _1 in MIR. This public
    entry takes its owner, issues _1, and returns the loan on exit. -/
def alphabet (s : State) (input : Place) (layout : DomainStorage) (dest : Storage)
    (mode : Alphabet) (clip : Bool) : Option Returned := do
  let (s,domain) ← make s layout mode (some input)
  let frame ← ownLocal vacant (domainLocal clip) domain
  let (arg,m) ← borrow s.owners input.address input .shared
  let frame ← NativeFrame14.init 10 localFrame frame 1 (.shared arg)
  let (s,frame,ptr) ← borrowLocalFrom ⟨s.bytes,m⟩ frame (domainLocal clip) (borrowLocal clip)
  let (s,frame,4) ← callLocal (alphabetSite clip) s frame dest | none
  let ret ← ownedAt frame 0
  let s ← releaseLocal s ptr
  let (s,frame) ← dropLocal s frame (domainLocal clip) [input,ret]
  let s ← releaseLocal s arg
  finish s (setCell (setCell frame (borrowLocal clip) .moved) 1 .moved) 5

/-- Any takes the bb3 branch from the newline flag. The false arm
    returns at bb8 after bb6 drops the domain and bb7 drops the singleton. -/
def dot (s : State) (layout : DomainStorage) (single dest : Storage)
    (mode : Alphabet) (newline : Bool) : Option Returned := do
  let (s,domain) ← make s layout mode none
  let frame ← ownLocal vacant 3 domain
  if newline then
    let frame ← moveLocal frame 3 0
    finish s frame 8
  else
    let (s,singleton) ← makeNewline s single domain
    let frame ← ownLocal frame 9 singleton
    let (s,frame,l) ← borrowLocalFrom s frame 3 7
    let (s,frame,r) ← borrowLocalFrom s frame 9 8
    let (s,frame,6) ← callLocal dotSite s frame dest | none
    let ret ← ownedAt frame 6
    let s ← releaseLocal s l
    let (s,frame) ← dropLocal s frame 3 [singleton,ret]
    let frame ← moveLocal frame 6 3
    let s ← releaseLocal s r
    let (s,frame) ← dropLocal s frame 9 [ret]
    let frame ← moveLocal (setCell frame 8 .moved) 3 0
    finish s frame 8


theorem apartFrom_spec {s a b} (h : apartFrom s a b = true) :
    ∃ x y, s.slot a = some x ∧ s.slot b = some y ∧ apart x y := by
  cases ha : s.slot a <;> cases hb : s.slot b <;> simp [apartFrom,ha,hb] at h ⊢
  assumption

theorem registered_slot {s : State} {p a} (h : s.slot p = some a) :
    ∃ r, registered s.owners p = some r ∧ a = ⟨r,view p⟩ := by
  obtain ⟨r,hr,e⟩ := Option.map_eq_some_iff.mp h
  exact ⟨r,hr,e.symm⟩

theorem State.read_words (s : State) (p : Place) :
    s.read p = (NativeNormalize14.read s.bytes s.owners p).map (List.map project) := by
  simp [State.read,State.slot,NativeNormalize14.read,Option.bind_map,values,fetch]
  cases registered s.owners p <;> rfl

theorem reserve_spec {s t p after} (ran : reserve s t = some (p,after)) :
    after.bytes = s.bytes ∧
    p = ⟨t.header,s.owners.nextId,0⟩ ∧
    registered after.owners p = some (t.region s) ∧ after.owners.atAddress p.address ≠ none ∧
    ∀ other, s.owners.atAddress other ≠ none →
      after.owners.atAddress other = s.owners.atAddress other := by
  unfold reserve at ran
  split at ran
  · contradiction
  · simp only [Pure.pure,Bind.bind] at ran
    obtain ⟨⟨q,m⟩,allocated,ret⟩ := Option.bind_eq_some_iff.mp ran
    cases ret
    obtain ⟨unused,eq,_,_,elsewhere⟩ := NativeLoan14.allocate_spec allocated
    refine ⟨rfl,eq,?_,?_,fun other old => elsewhere other ?_⟩
    · subst q
      unfold allocate at allocated
      simp [unused] at allocated
      obtain ⟨_,rfl⟩ := allocated
      simp [registered,NativeLoan14.locate,NativeLoan14.place,NativeLoan14.store]
    · subst q
      unfold allocate at allocated
      simp [unused] at allocated
      obtain ⟨_,rfl⟩ := allocated
      simp [NativeLoan14.store]
    · intro same
      exact old (same ▸ unused)

theorem slot_congr (s t : State) (p : Place)
    (same : s.owners.atAddress p.address = t.owners.atAddress p.address) :
    s.slot p = t.slot p := by simp [State.slot,registered,NativeLoan14.locate,same]

theorem read_frame {s t : State} {p r} (reg : registered s.owners p = some r)
    (owners : s.owners.atAddress p.address = t.owners.atAddress p.address)
    (outside : ∀ q, footprint p r q → t.bytes q = s.bytes q) :
    t.read p = s.read p := by
  rw [State.read,State.read,← slot_congr s t p owners]
  simp only [State.slot,reg,Option.map_some,Option.bind_some,values,fetch]
  congr 1
  by_cases live : NativeSet14.current r (view p)
  · have header : VecHeader14.read t.bytes p.address = VecHeader14.read s.bytes p.address := by
      unfold VecHeader14.read
      rw [VecPayload14.read_bytes_congr _ _ _ _ (fun q lo hi => outside q (Or.inl ⟨lo,hi⟩))]
    unfold NativeSet14.read
    simp only [live,↓reduceIte]
    change (VecHeader14.read t.bytes p.address).bind _ = (VecHeader14.read s.bytes p.address).bind _
    rw [header]
    cases h : VecHeader14.read s.bytes p.address
    · rfl
    · rename_i v
      simp only [Option.bind_some]
      split
      · rename_i eq
        apply VecPayload14.read_congr
        intro q lo hi
        have legal := (VecHeader14.read_valid _ _ _ h).2.2.2.1
        rw [eq] at legal
        change v.len ≤ r.capacity at legal
        exact outside q (Or.inr ⟨lo,by omega⟩)
      · rfl
  · simp [NativeSet14.read,live]

theorem apart_footprint {p q a b} (sep : apart ⟨a,view p⟩ ⟨b,view q⟩)
    {i : Nat} (hit : footprint p a i) : ¬ footprint q b i := by
  obtain ⟨_,hh,hd,dh,dd⟩ := sep
  unfold footprint at hit ⊢
  unfold NativeBinary14.disjoint at hh hd dh dd
  simp only [view] at hh hd dh dd
  omega

theorem apart_address {p q a b} (sep : apart ⟨a,view p⟩ ⟨b,view q⟩) :
    p.address ≠ q.address := by
  have hh := sep.2.1
  simp [NativeBinary14.disjoint,view] at hh
  omega

def Cleared (s : State) (p : Place) (r : NativeSet14.Region) : Prop :=
  s.owners.atAddress p.address = none ∧
    ∀ i, footprint p r i → s.bytes i = none

theorem dropLocal_spec {s frame n keeps after final}
    (ran : dropLocal s frame n keeps = some (after,final)) :
    ∃ p r, ownedAt frame n = some p ∧ final = setCell frame n .moved ∧
      registered s.owners p = some r ∧ Cleared after p r ∧
      (∀ k ∈ keeps, after.read k = s.read k) ∧
      ∀ q qr, Cleared s q qr → Cleared after q qr := by
  unfold dropLocal at ran
  obtain ⟨⟨v,mid⟩,loaded,ran⟩ := Option.bind_eq_some_iff.mp ran
  cases v with
  | shared => contradiction
  | owned p =>
    obtain ⟨_,owned,rfl⟩ := NativeFrame14.fetch_move_storage loaded
    simp only [localFrame,Nat.zero_add] at owned ⊢
    simp only [localFrame,Nat.zero_add] at ran
    split at ran
    · rename_i kept
      obtain ⟨r,reg,ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨owners,freed,ran⟩ := Option.bind_eq_some_iff.mp ran
      cases ran
      obtain ⟨_,gone,_,other⟩ := NativeLoan14.free_spec freed
      refine ⟨p,r,by simp [ownedAt,owned,NativeFrame14.Cell.value],rfl,reg,
        ⟨gone,fun i h => by simp [NativeNormalize14.clear,h]⟩,?_,?_⟩
      · intro k hk
        obtain ⟨a,b,sa,sb,sep⟩ := apartFrom_spec (List.all_eq_true.mp kept k hk)
        obtain ⟨ar,areg,rfl⟩ := registered_slot sa
        obtain ⟨br,breg,rfl⟩ := registered_slot sb
        rw [reg] at breg
        cases breg
        apply read_frame areg (other k.address (apart_address sep)).symm
        intro i hit
        simp [NativeNormalize14.clear,apart_footprint sep hit]
      · intro q qr h
        constructor
        · by_cases same : q.address = p.address
          · simpa [same] using gone
          · exact (other q.address same).trans h.1
        · intro i hi
          simp [NativeNormalize14.clear,h.2 i hi]
    · contradiction

theorem finish_spec {s frame block out} (ran : finish s frame block = some out) :
    out.state = s ∧ out.frame = frame ∧ out.block = block ∧
    frame 0 = .initialized (.owned out.result) := by
  obtain ⟨p,got,ret⟩ := Option.bind_eq_some_iff.mp ran
  cases ret
  unfold ownedAt at got
  cases hf : frame 0 <;> simp [hf,NativeFrame14.Cell.value] at got
  rename_i v
  cases v <;> simp_all

theorem moveLocal_spec {f src dst t} (ran : moveLocal f src dst = some t) :
    ∃ p, ownedAt f src = some p ∧ t = setCell (setCell f src .moved) dst (.initialized (.owned p)) := by
  obtain ⟨⟨v,mid⟩,loaded,ran⟩ := Option.bind_eq_some_iff.mp ran
  cases v with
  | shared => contradiction
  | owned p =>
    obtain ⟨_,before,rfl⟩ := NativeFrame14.fetch_move_storage loaded
    obtain ⟨_,_,eq⟩ := NativeFrame14.init_storage ran
    simp only [localFrame,Nat.zero_add] at before eq
    exact ⟨p,by simp [ownedAt,before,NativeFrame14.Cell.value],eq⟩


theorem borrow_owner {m : Memory} {p ptr after}
    (ran : borrow m p.address p .shared = some (ptr,after)) :
    ptr.place = p ∧ ∀ q, registered after q = registered m q := by
  unfold borrow at ran
  obtain ⟨a,located,ran⟩ := Option.bind_eq_some_iff.mp ran
  split at ran
  · cases ran
    obtain ⟨found,same⟩ := NativeLoan14.locate_sound located
    refine ⟨same,?_⟩
    intro q
    by_cases here : q.address = p.address
    · simp [registered,NativeLoan14.locate,here,found,NativeLoan14.place,NativeLoan14.push]
      split <;> rfl
    · simp [registered,NativeLoan14.locate,here]
  · contradiction

theorem release_owner {m : Memory} {ptr after}
    (ran : release m ptr.place.address ptr = some after) :
    ∀ q, registered after q = registered m q := by
  unfold release at ran
  obtain ⟨a,located,ran⟩ := Option.bind_eq_some_iff.mp ran
  cases ran
  obtain ⟨found,_,_⟩ := NativeLoan14.locateLoan_sound located
  intro q
  by_cases here : q.address = ptr.place.address
  · simp [registered,NativeLoan14.locate,here,found,NativeLoan14.place]
    split <;> rfl
  · simp [registered,NativeLoan14.locate,here]

theorem releaseLocal_effect {s ptr after} (ran : releaseLocal s ptr = some after) :
    after.bytes = s.bytes ∧ (∀ q, after.read q = s.read q) := by
  obtain ⟨owners,released,rfl⟩ := Option.map_eq_some_iff.mp ran
  exact ⟨rfl, fun q => by simp [State.read,State.slot,release_owner released q]⟩

theorem releaseLocal_cleared {s ptr after p r}
    (ran : releaseLocal s ptr = some after) (old : Cleared s p r) : Cleared after p r := by
  obtain ⟨owners,released,rfl⟩ := Option.map_eq_some_iff.mp ran
  obtain ⟨a,located,released⟩ := Option.bind_eq_some_iff.mp
    (show NativeLoan14.release s.owners ptr.place.address ptr = some owners from released)
  cases released
  have live := (NativeLoan14.locateLoan_sound located).1
  have diff : p.address ≠ ptr.place.address := by
    intro same
    have gone := old.1
    rw [same,live] at gone
    simp at gone
  exact ⟨(NativeLoan14.store_elsewhere _ _ _ _ diff).trans old.1,old.2⟩

theorem ownLocal_frame {f n p t} (ran : ownLocal f n p = some t) :
    t = setCell f n (.initialized (.owned p)) := by
  simpa [localFrame] using (NativeFrame14.init_storage ran).2.2

theorem borrowLocalFrom_spec {s frame src dst after final ptr}
    (ran : borrowLocalFrom s frame src dst = some (after,final,ptr)) :
    ownedAt frame src = some ptr.place ∧
    final = setCell frame dst (.initialized (.shared ptr)) ∧
    (∀ q, after.read q = s.read q) ∧ after.bytes = s.bytes := by
  obtain ⟨p,owned,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨loan,m⟩,issued,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨t,stored,ran⟩ := Option.bind_eq_some_iff.mp ran
  cases ran
  obtain ⟨same,regs⟩ := borrow_owner issued
  exact ⟨same ▸ owned,by simpa [localFrame] using (NativeFrame14.init_storage stored).2.2,
    fun q => by simp [State.read,State.slot,regs q],rfl⟩

theorem receiver_read {s : State} {ptr a}
    (got : NativeTransfer14.receiver s.owners ptr = some a) :
    s.slot ptr.place = some a := by
  unfold NativeTransfer14.receiver at got
  split at got
  · obtain ⟨r,h,eq⟩ := Option.bind_eq_some_iff.mp got
    cases eq
    unfold NativeLoan14.read at h
    obtain ⟨b,loc,hp⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨found,same,_⟩ := NativeLoan14.locateLoan_sound loc
    simp [State.slot,registered,NativeLoan14.locate,found,same,hp]
  · contradiction

theorem destination_read {s : State} {p d}
    (got : NativeTransfer14.destination s.owners p = some d) :
    s.slot p = some d := by
  obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp got
  split at rest
  · obtain ⟨r,hr,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp [State.slot,registered,ha,hr]
  · contradiction

theorem reserve_reads {s t p after} (ran : reserve s t = some (p,after))
    {q : Place} {xs : List Interval} (old : s.read q = some xs) :
    after.read q = some xs := by
  obtain ⟨a,slot,_⟩ := Option.bind_eq_some_iff.mp old
  obtain ⟨r,reg,_⟩ := registered_slot slot
  obtain ⟨b,loc,_⟩ := Option.bind_eq_some_iff.mp reg
  have live : s.owners.atAddress q.address ≠ none := by simp [(NativeLoan14.locate_sound loc).1]
  obtain ⟨bytes,_,_,_,owners⟩ := reserve_spec ran
  rw [State.read,← slot_congr s after q (owners q.address live).symm,bytes]
  exact old

theorem callLocal_spec {site s frame dest after final next}
    (ran : callLocal site s frame dest = some (after,final,next))
    (program : CharsetAdmission12.Program) :
    ∃ l r p xs ys zs,
      frame site.left = .initialized (.shared l) ∧
      frame site.right = .initialized (.shared r) ∧
      final = setCell (NativeSetCall14.moved site localFrame frame) site.dst (.initialized (.owned p)) ∧
      after.read p = some zs ∧
      after.read l.place = some xs ∧ after.read r.place = some ys ∧
      (∀ vs, s.read l.place = some vs → xs = vs) ∧
      (∀ vs, s.read r.place = some vs → ys = vs) ∧
      NativeTransfer14.agrees program site.op xs ys zs ∧
      zs = NativeBinary14.projected site.op xs ys ∧ next = site.next := by
  unfold callLocal at ran
  obtain ⟨⟨dst,allocated⟩,reserved,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨out,t,k⟩,called,ran⟩ := Option.bind_eq_some_iff.mp ran
  cases ran
  obtain ⟨_,_,pc,l,r,p,hleft,hright,slot,_,wrote,exec⟩ := NativeSetCall14.storage called
  simp [localFrame] at slot
  subst p
  obtain ⟨a,b,d,xs,ys,zs,ha,hb,hd,enterL,enterR,keepL,keepR,result,sem⟩ :=
    NativeTransfer14.execution program exec
  have left := receiver_read (s := allocated) ha
  have right := receiver_read (s := allocated) hb
  have resultSlot := destination_read (s := allocated) hd
  have computedValue : values out d = some (NativeBinary14.projected site.op xs ys) := by
    unfold NativeTransfer14.run at exec
    simp only [ha,hb,hd,Bind.bind,Option.bind_some] at exec
    exact NativeDomain14.binary_result enterL enterR exec
  rw [result] at computedValue
  refine ⟨l,r,dst,xs,ys,zs,by simpa [localFrame] using hleft,by simpa [localFrame] using hright,
    by simpa [localFrame] using wrote,?_,?_,?_,?_,?_,sem,Option.some.inj computedValue,pc⟩
  · change (allocated.slot dst).bind (values out) = some zs
    simp [resultSlot,result]
  · change (allocated.slot l.place).bind (values out) = some xs
    simp [left,keepL]
  · change (allocated.slot r.place).bind (values out) = some ys
    simp [right,keepR]
  · intro vs old
    have eq := reserve_reads reserved old
    simp [State.read,left,enterL] at eq
    exact eq
  · intro vs old
    have eq := reserve_reads reserved old
    simp [State.read,right,enterR] at eq
    exact eq


theorem outside_publish {mem r p items out}
    (ran : NativeSet14.publish mem r (view p) items = some out)
    (i : Nat) (outside : ¬ footprint p r i) : out i = mem i := by
  have le := (NativeSet14.read_spec (NativeSet14.published ran)).2.2.1.1
  change items.length ≤ r.capacity at le
  unfold footprint at outside
  apply NativeSet14.frame ran i
  · change i < p.address ∨ p.address+24 ≤ i
    omega
  · omega

theorem make_spec {s layout mode keep after domain}
    (ran : make s layout mode keep = some (after,domain)) :
    after.read domain = some (RustCharsetPrimitives.alphabetIntervals mode) ∧
    (∃ scratch r, scratch.address = layout.scratch.header ∧
      after.owners.atAddress scratch.address = none ∧
      ∀ i, footprint scratch r i → after.bytes i = none) ∧
    ∀ p ∈ keep.toList, ∀ xs, s.read p = some xs → after.read p = some xs := by
  unfold make at ran
  obtain ⟨⟨src,one⟩,rs,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨dst,two⟩,rd,ran⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at ran
  split at ran
  · rename_i keeps
    obtain ⟨⟨out,m⟩,built,ran⟩ := Option.bind_eq_some_iff.mp ran
    cases ran
    obtain ⟨_,items,readback,projected⟩ := NativeConstants14.output built
    unfold NativeConstants14.run at built
    obtain ⟨sr,sreg,built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨raw,initialized,built⟩ := Option.bind_eq_some_iff.mp built
    split at built
    · obtain ⟨arr,published,normalized⟩ := Option.bind_eq_some_iff.mp built
      obtain ⟨_,_,_,dr,_,_,_,locD,_,pd,_,_,_,_,_,_,pub,freed⟩ := NativeNormalize14.run_spec normalized
      have dreg : registered two.owners domain = some dr := by simp [registered,locD,pd]
      obtain ⟨_,gone,_,others⟩ := NativeLoan14.free_spec freed
      have retirement := (NativeNormalize14.byte_effects normalized sreg dreg).1
      have srcAddr := congrArg Place.address (reserve_spec rs).2.1
      refine ⟨?_,⟨src,sr,srcAddr,gone,retirement⟩,?_⟩
      · rw [State.read_words]
        change (NativeNormalize14.read out m domain).map _ = _
        simp [readback,projected,NativeConstants14.expected]
      · intro p hp xs old
        have protects : apartFrom two p src = true ∧ apartFrom two p domain = true := by
          cases keep with
          | none => simp at hp
          | some k =>
            simp at hp
            subst k
            simpa using keeps
        obtain ⟨a,b,sa,sb,sepA⟩ := apartFrom_spec protects.1
        obtain ⟨a',c,sa',sc,sepB⟩ := apartFrom_spec protects.2
        rw [sa] at sa'
        cases sa'
        obtain ⟨r,reg,rfl⟩ := registered_slot sa
        obtain ⟨_,br,rfl⟩ := registered_slot sb
        obtain ⟨_,cr,rfl⟩ := registered_slot sc
        rw [sreg] at br
        rw [dreg] at cr
        cases br
        cases cr
        have before := reserve_reads rd (reserve_reads rs old)
        have unaffected : (⟨out,m⟩ : State).read p = two.read p := by
          apply read_frame reg (others p.address (apart_address sepA)).symm
          intro i hit
          have oa := apart_footprint sepA hit
          have ob := apart_footprint sepB hit
          exact ((NativeNormalize14.byte_effects normalized sreg dreg).2 i oa ob).trans
            (outside_publish published i oa)
        exact unaffected.trans before
    · contradiction
  · contradiction

theorem makeNewline_spec {s t domain after p xs}
    (ran : makeNewline s t domain = some (after,p)) (old : s.read domain = some xs) :
    after.read domain = some xs ∧
    after.read p = some (RustCharsetPrimitives.singleton RustCharsetAlphabet.newline) := by
  unfold makeNewline at ran
  split at ran
  · rename_i bound
    obtain ⟨⟨q,temp⟩,reserved,ran⟩ := Option.bind_eq_some_iff.mp ran
    dsimp only at ran
    split at ran
    · rename_i separated
      obtain ⟨out,built,ran⟩ := Option.bind_eq_some_iff.mp ran
      cases ran
      obtain ⟨_,identity,reg,_,_⟩ := reserve_spec reserved
      obtain ⟨u,v,hu,hv,sep⟩ := apartFrom_spec separated.1
      let t' : NativeDomain14.Temp := ⟨p.id-1,⟨t.data,bound.1⟩,view p⟩
      have sameRegion : t'.slot.region = t.region s := by
        unfold NativeDomain14.Temp.slot NativeConstruct14.allocation Storage.region
        simp only [t',identity,bound.2.2,Nat.sub_add_cancel (by omega : 1 ≤ s.owners.nextId)]
      have eq : v = t'.slot := by
        simp [State.slot,reg] at hv
        rw [← hv]
        exact Slot.mk.injEq .. |>.mpr ⟨sameRegion.symm,rfl⟩
      subst v
      have source : values temp.bytes u = some xs := by
        simpa [State.read,hu] using reserve_reads reserved old
      have valid : NativeDomain14.valid temp.bytes t' := separated.2
      obtain ⟨h,single,keep,newline⟩ := NativeDomain14.newline_exact valid sep source
      change NativeConstruct14.singleton temp.bytes t'.owner t'.address t'.target _ = some out at built
      rw [single] at built
      cases built
      exact ⟨by simpa [State.read,State.slot] using
        show (temp.slot domain).bind (values out) = some xs by simp [hu,keep],
        by simpa [State.read,State.slot] using
          show (temp.slot p).bind (values out) = some _ by simp [hv,newline]⟩
    · contradiction
  · contradiction


theorem make_address {s layout mode keep after domain}
    (ran : make s layout mode keep = some (after,domain)) :
    domain.address = layout.domain.header := by
  unfold make at ran
  obtain ⟨⟨src,one⟩,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨dst,two⟩,rd,ran⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at ran
  split at ran
  · obtain ⟨⟨out,m⟩,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    cases ran
    exact congrArg Place.address (reserve_spec rd).2.1
  · contradiction

theorem makeNewline_address {s t domain after p}
    (ran : makeNewline s t domain = some (after,p)) : p.address = t.header := by
  unfold makeNewline at ran
  split at ran
  · obtain ⟨⟨q,temp⟩,reserved,ran⟩ := Option.bind_eq_some_iff.mp ran
    dsimp only at ran
    split at ran
    · obtain ⟨out,_,ran⟩ := Option.bind_eq_some_iff.mp ran
      cases ran
      exact congrArg Place.address (reserve_spec reserved).2.1
    · contradiction
  · contradiction

theorem alphabet_exact {s input layout dest mode clip out xs}
    (ran : alphabet s input layout dest mode clip = some out)
    (entered : s.read input = some xs) (program : CharsetAdmission12.Program) :
    let u := RustCharsetPrimitives.alphabetIntervals mode
    let result := if clip then RustCharsetAlphabet.clipped mode xs
      else RustCharsetAlphabet.complement mode xs
    out.block = 5 ∧ out.frame 0 = .initialized (.owned out.result) ∧
    out.state.read input = some xs ∧ out.state.read out.result = some result ∧
    NativeTransfer14.agrees program (alphabetSite clip).op (if clip then xs else u)
      (if clip then u else xs) result ∧
    (∃ p r, p.address = layout.domain.header ∧ Cleared out.state p r) := by
  unfold alphabet at ran
  obtain ⟨⟨made,domain⟩,makeRan,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨frame,owned,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨arg,m⟩,argBorrow,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨fr,argStore,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨borrowed,operands,ptr⟩,domainBorrow,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨computed,cont,pc⟩,called,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨left,right,result,a,b,z,hl,hr,hret,hz,keepA,keepB,enteredA,enteredB,agree,computedValue,pcEq⟩ :=
    callLocal_spec called program
  have hpc : pc = 4 := pcEq.trans (by cases clip <;> rfl)
  subst pc
  have pc4 : (alphabetSite clip).next = 4 := by cases clip <;> rfl
  rw [pc4] at ran
  obtain ⟨ret,r0,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨released,releaseRan,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨dropped,frameDone⟩,dropRan,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨finished,releaseArg,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨stateEq,finalEq,pcDone,written⟩ := finish_spec ran
  obtain ⟨domainValue,_,inputValue⟩ := make_spec makeRan
  obtain ⟨argPlace,argRegs⟩ := borrow_owner argBorrow
  obtain ⟨source,opFrame,reads,_⟩ := borrowLocalFrom_spec domainBorrow
  have frEq := (NativeFrame14.init_storage argStore).2.2
  change fr = setCell frame 1 (.initialized (.shared arg)) at frEq
  have fEq := ownLocal_frame owned
  have ptrPlace : ptr.place = domain := by
    cases clip <;> simpa [frEq,fEq,domainLocal,ownedAt,setCell,NativeFrame14.Cell.value] using source.symm
  have lEq : left = if clip then arg else ptr := by
    cases clip <;> simpa [alphabetSite,complementSite,clippedSite,borrowLocal,frEq,opFrame,setCell] using hl.symm
  have rEq : right = if clip then ptr else arg := by
    cases clip <;> simpa [alphabetSite,complementSite,clippedSite,borrowLocal,frEq,opFrame,setCell] using hr.symm
  have readInput : borrowed.read input = some xs := by
    rw [reads]
    simpa [State.read,State.slot,argRegs] using
      inputValue input (by simp) xs entered
  have readDomain : borrowed.read domain = some (RustCharsetPrimitives.alphabetIntervals mode) := by
    rw [reads]
    simpa [State.read,State.slot,argRegs] using domainValue
  have retEq : ret = result := by
    cases clip <;>
      simpa [ownedAt,hret,alphabetSite,complementSite,clippedSite,setCell,
        NativeFrame14.Cell.value] using r0.symm
  subst ret
  obtain ⟨gone,r,goneAt,frameEq,_,cleared,keep,_⟩ := dropLocal_spec dropRan
  have sameGone : gone = domain := by
    cases clip <;> simpa [hret,opFrame,frEq,fEq,alphabetSite,complementSite,clippedSite,
      NativeSetCall14.moved,localFrame,domainLocal,borrowLocal,ownedAt,setCell,
      NativeFrame14.Cell.value] using goneAt.symm
  have last : out.result = result := by
    cases clip <;> simpa [hret,frameEq,alphabetSite,complementSite,clippedSite,
      borrowLocal,domainLocal,setCell] using written.symm
  have inputAfter : computed.read input = some xs := by
    cases clip
    · simpa [rEq,argPlace,enteredB xs (by simpa [rEq,argPlace] using readInput)] using keepB
    · simpa [lEq,argPlace,enteredA xs (by simpa [lEq,argPlace] using readInput)] using keepA
  have aEq : a = if clip then xs else RustCharsetPrimitives.alphabetIntervals mode := by
    apply enteredA
    cases clip
    · simpa [lEq,ptrPlace] using readDomain
    · simpa [lEq,argPlace] using readInput
  have bEq : b = if clip then RustCharsetPrimitives.alphabetIntervals mode else xs := by
    apply enteredB
    cases clip
    · simpa [rEq,argPlace] using readInput
    · simpa [rEq,ptrPlace] using readDomain
  subst a
  subst b
  have valueEq : z = (if clip then RustCharsetAlphabet.clipped mode xs
      else RustCharsetAlphabet.complement mode xs) := by
    cases clip <;> exact computedValue
  refine ⟨pcDone,finalEq.symm ▸ written,?_,?_,valueEq ▸ agree,?_⟩
  · rw [stateEq,(releaseLocal_effect releaseArg).2,keep input (by simp),(releaseLocal_effect releaseRan).2]
    exact inputAfter
  · rw [last,stateEq,(releaseLocal_effect releaseArg).2,keep result (by simp),(releaseLocal_effect releaseRan).2]
    exact valueEq ▸ hz
  · exact ⟨gone,r,(congrArg Place.address sameGone).trans (make_address makeRan),stateEq.symm ▸ releaseLocal_cleared releaseArg cleared⟩

theorem dot_exact {s layout single dest mode newline out}
    (ran : dot s layout single dest mode newline = some out)
    (program : CharsetAdmission12.Program) :
    out.block = 8 ∧ out.frame 0 = .initialized (.owned out.result) ∧
    out.state.read out.result = some (RustCharsetAlphabet.dotIntervals mode newline) ∧
    (newline = false →
      NativeTransfer14.agrees program .subtract (RustCharsetPrimitives.alphabetIntervals mode)
        (RustCharsetPrimitives.singleton RustCharsetAlphabet.newline)
        (RustCharsetAlphabet.dotIntervals mode false)) ∧
    (newline = false → ∃ p d q n, p.address = layout.domain.header ∧ q.address = single.header ∧
      Cleared out.state p d ∧ Cleared out.state q n) := by
  unfold dot at ran
  obtain ⟨⟨made,domain⟩,makeRan,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨frame,owned,ran⟩ := Option.bind_eq_some_iff.mp ran
  have fEq := ownLocal_frame owned
  have domainValue := (make_spec makeRan).1
  cases newline
  · simp only [Bool.false_eq_true,↓reduceIte] at ran
    obtain ⟨⟨both,nl⟩,madeNewline,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨fr,singleOwned,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨borrowedL,withL,l⟩,loanL,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨borrowedR,withR,r⟩,loanR,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨computed,calledFrame,pc⟩,called,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨left,right,result,a,b,z,hl,hr,hret,hz,_,_,enteredA,enteredB,agree,computedValue,pcEq⟩ :=
      callLocal_spec called program
    have hpc : pc = 6 := pcEq
    subst pc
    obtain ⟨ret,retRead,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨releasedL,returnedL,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨droppedDomain,frameDomain⟩,dropDomain,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨moved,moveResult,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨releasedR,returnedR,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨droppedNewline,frameNewline⟩,dropNewline,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨final,moveReturn,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨rfl,rfl,pcDone,written⟩ := finish_spec ran
    obtain ⟨bothD,bothN⟩ := makeNewline_spec madeNewline domainValue
    obtain ⟨lSource,lFrame,lRead,_⟩ := borrowLocalFrom_spec loanL
    obtain ⟨rSource,rFrame,rRead,_⟩ := borrowLocalFrom_spec loanR
    have bothFrame := ownLocal_frame singleOwned
    have lPlace : l.place = domain := by
      simpa [bothFrame,fEq,ownedAt,setCell,NativeFrame14.Cell.value] using lSource.symm
    have rPlace : r.place = nl := by
      simpa [lFrame,bothFrame,ownedAt,setCell,NativeFrame14.Cell.value] using rSource.symm
    have lEq : left = l := by simpa [dotSite,rFrame,lFrame,setCell] using hl.symm
    have rEq : right = r := by simpa [dotSite,rFrame,setCell] using hr.symm
    have aEq := enteredA _ (by rw [lEq,lPlace,rRead,lRead]; exact bothD)
    have bEq := enteredB _ (by rw [rEq,rPlace,rRead,lRead]; exact bothN)
    subst a
    subst b
    have retEq : ret = result := by
      simpa [hret,dotSite,ownedAt,setCell,NativeFrame14.Cell.value] using retRead.symm
    subst ret
    obtain ⟨d,dr,dAt,domainFrame,_,dCleared,keepDomain,_⟩ := dropLocal_spec dropDomain
    have dEq : d = domain := by
      simpa [hret,rFrame,lFrame,bothFrame,fEq,dotSite,NativeSetCall14.moved,localFrame,
        ownedAt,setCell,NativeFrame14.Cell.value] using dAt.symm
    obtain ⟨p,pRead,midFrame⟩ := moveLocal_spec moveResult
    have peq : p = result := by
      simpa [domainFrame,hret,dotSite,ownedAt,setCell,NativeFrame14.Cell.value] using pRead.symm
    subst p
    obtain ⟨n,nr,nAt,newlineFrame,_,nCleared,keepNewline,preserveClear⟩ := dropLocal_spec dropNewline
    have nEq : n = nl := by
      simpa [midFrame,domainFrame,hret,rFrame,lFrame,bothFrame,dotSite,NativeSetCall14.moved,
        localFrame,ownedAt,setCell,NativeFrame14.Cell.value] using nAt.symm
    obtain ⟨q,qRead,finalFrame⟩ := moveLocal_spec moveReturn
    have qeq : q = result := by
      simpa [newlineFrame,midFrame,ownedAt,setCell,NativeFrame14.Cell.value] using qRead.symm
    subst q
    have last : out.result = result := by simpa [finalFrame,setCell] using written.symm
    have valueEq : z = RustCharsetAlphabet.dotIntervals mode false := computedValue
    refine ⟨pcDone,written,?_,fun _ => valueEq ▸ agree,fun _ => ?_⟩
    · rw [last,keepNewline result (by simp),(releaseLocal_effect returnedR).2,
        keepDomain result (by simp),(releaseLocal_effect returnedL).2]
      exact valueEq ▸ hz
    · exact ⟨d,dr,n,nr,(congrArg Place.address dEq).trans (make_address makeRan),
        (congrArg Place.address nEq).trans (makeNewline_address madeNewline),
        preserveClear d dr (releaseLocal_cleared returnedR dCleared),nCleared⟩
  · simp only [↓reduceIte] at ran
    obtain ⟨final,moved,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨rfl,rfl,pcDone,written⟩ := finish_spec ran
    obtain ⟨p,pRead,finalFrame⟩ := moveLocal_spec moved
    have peq : p = domain := by simpa [fEq,ownedAt,setCell,NativeFrame14.Cell.value] using pRead.symm
    subst p
    have last : out.result = domain := by simpa [finalFrame,setCell] using written.symm
    exact ⟨pcDone,written,last.symm ▸ domainValue,by simp,by simp⟩

def alphabetBody (clip : Bool) : PublicPin.Body :=
  if clip then PublicPin.pin30701 else PublicPin.pin30663

theorem alphabet_member (clip : Bool) : alphabetSite clip ∈ NativeSetCall14.sites := by
  cases clip <;> decide

theorem Input.alphabet_correspondence (image : NativeSetCall14.Input bytes manifest)
    {s input layout dest mode clip out xs}
    (ran : alphabet s input layout dest mode clip = some out)
    (entered : s.read input = some xs) :
    let rows := image.raw.capture.image.splitOn "\n"
    let site := alphabetSite clip
    let result := if clip then RustCharsetAlphabet.clipped mode xs
      else RustCharsetAlphabet.complement mode xs
    (∃ body, MirIntervalAdmission14.select (alphabetBody clip) Fix04.PublicPin.pinBodies = some body ∧
      PublicPin.Bound body rows) ∧
    rows[site.line-1]? = some site.render ∧
    out.block = 5 ∧ out.frame 0 = .initialized (.owned out.result) ∧
    out.state.read input = some xs ∧ out.state.read out.result = some result ∧
    NativeTransfer14.agrees image.image.program site.op
      (if clip then xs else RustCharsetPrimitives.alphabetIntervals mode)
      (if clip then RustCharsetPrimitives.alphabetIntervals mode else xs) result ∧
    (∃ p r, p.address = layout.domain.header ∧ Cleared out.state p r) := by
  have bound := image.image.bound (alphabetBody clip) (by cases clip <;> simp
    [alphabetBody, NativeAdmission14.required])
  exact ⟨bound,(image.site (alphabet_member clip)).2.2,alphabet_exact ran entered image.image.program⟩

theorem Input.dot_correspondence (image : NativeSetCall14.Input bytes manifest)
    {s layout single dest mode newline out}
    (ran : dot s layout single dest mode newline = some out) (fuel : Nat) :
    let rows := image.raw.capture.image.splitOn "\n"
    (∃ body, MirIntervalAdmission14.select PublicPin.pin29880 Fix04.PublicPin.pinBodies = some body ∧
      PublicPin.Bound body rows) ∧
    rows[dotSite.line-1]? = some dotSite.render ∧
    out.block = 8 ∧ out.frame 0 = .initialized (.owned out.result) ∧
    CharsetAny13.run (CharsetAny13.linkedCalls image.image.program)
      image.image.dot.code.val mode newline (9+fuel) 0 {} = out.state.read out.result ∧
    (newline = false → ∃ p d q n, p.address = layout.domain.header ∧ q.address = single.header ∧
      Cleared out.state p d ∧ Cleared out.state q n) := by
  obtain ⟨pc,written,readback,_,cleared⟩ := dot_exact ran image.image.program
  exact ⟨image.image.bound _ (by simp [NativeAdmission14.required]),
    (image.site (show dotSite ∈ NativeSetCall14.sites by decide)).2.2,pc,written,
    by rw [image.image.dot.linked,readback],cleared⟩

end RegexRel.SourceMatch.Trust.NativeDomainOwners14
