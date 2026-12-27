module

public import RegexRel.SourceMatch.Trust.NativeSetCall14
public import RegexRel.SourceMatch.Trust.NativeMerge14

/-! The two parser class accumulator updates. The range cut assumes that
the range constructor has returned into `_91`. Its receiver borrow is
independent of that constructor. For the item cut, slot 34 represents
the CharSet field of the class item. The cuts cover the two CharSet owners
and the result move. The range's other temporary class items are outside
the footprint of this operation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassUpdate14

open NativeFrame14 (Stack Region setCell)
open NativeSetCall14 (Value Site)
open NativeLoan14 (Allocation Place Pointer)
open NativeNormalize14 (Memory view clear footprint)
open NativeDomain14 (Slot fetch apart)
open MirIntervalBytes14 (Heap)
open MirNormalization14 (WordInterval project)

inductive Kind where
  | range
  | item
  deriving DecidableEq, Repr

def Kind.site : Kind → Site
  | .range => ⟨57783,.union,88,89,true,90,66⟩
  | .item => ⟨57802,.union,92,93,true,94,70⟩

def Kind.itemOwner : Kind → Nat
  | .range => 91
  | .item => 34

def Kind.finish : Kind → Nat
  | .range => 68
  | .item => 11

theorem Kind.site_mem (k : Kind) : k.site ∈ NativeSetCall14.sites := by
  cases k <;> decide

/-- Neighbouring MIR rows identifying the receivers, drops and result move.
The range's left borrow precedes the call of the range constructor. -/
def Kind.rows : Kind → List (Nat × String)
  | .range => [
      (57742, "        _89 = &_9;"),
      (57743, "        _91 = CharSet::from_interval(copy _59, copy _60) -> [return: bb65, unwind unreachable];"),
      (57782, "        _90 = &_91;"),
      (57786, "    bb66: {"),
      (57787, "        drop(_9) -> [return: bb67, unwind unreachable];"),
      (57790, "    bb67: {"),
      (57791, "        _9 = move _88;"),
      (57792, "        drop(_91) -> [return: bb68, unwind unreachable];")]
  | .item => [
      (57800, "        _93 = &_9;"),
      (57801, "        _94 = &(_34.0: charset::CharSet);"),
      (57805, "    bb70: {"),
      (57806, "        drop(_9) -> [return: bb71, unwind unreachable];"),
      (57809, "    bb71: {"),
      (57810, "        _9 = move _92;"),
      (57811, "        goto -> bb72;"),
      (57814, "    bb72: {"),
      (57815, "        drop(_34) -> [return: bb11, unwind unreachable];")]

def checked (rows : List String) : Bool :=
  ([Kind.range, Kind.item].flatMap Kind.rows).all
    fun (line, row) => rows[line-1]? == some row

structure Input (bytes : ByteArray) (manifest : String) where
  calls : NativeSetCall14.Input bytes manifest
  continuation : checked (calls.raw.capture.image.splitOn "\n") = true

def checkContinuations (calls : NativeSetCall14.Input bytes manifest) : Option (Input bytes manifest) :=
  if h : checked (calls.raw.capture.image.splitOn "\n") = true then some ⟨calls,h⟩ else none

theorem Input.lines (im : Input bytes manifest) (k : Kind) :
    (im.calls.raw.capture.image.splitOn "\n")[k.site.line-1]? = some k.site.render ∧
    ∀ line text, (line,text) ∈ k.rows →
      (im.calls.raw.capture.image.splitOn "\n")[line-1]? = some text := by
  refine ⟨(im.calls.site k.site_mem).2.2, ?_⟩
  intro line row belongs
  apply eq_of_beq
  apply List.all_eq_true.mp im.continuation (line,row)
  exact List.mem_flatMap.mpr ⟨k, by cases k <;> simp, belongs⟩

/-- A free-pool entry describes storage, with its identity assigned by
the loan memory on allocation. Addresses are byte addresses. -/
structure Candidate where
  header : Nat
  data : Nat
  capacity : Nat
  deriving DecidableEq, Repr

def Candidate.slot (c : Candidate) (id : Nat) : Slot :=
  ⟨⟨id,0,c.data,c.capacity,true⟩, ⟨c.header,id,0⟩⟩

def Candidate.available (c : Candidate) (bytes : Heap) (m : Memory) (a b : Slot)
    (n : Nat) : Prop :=
  let d := c.slot m.nextId
  (m.atAddress c.header).isNone = true ∧ apart a d ∧ apart b d ∧
    NativeSet14.Ready bytes d.region d.place n ∧
    VecPayload14.vacant bytes c.data c.capacity = true

instance (c : Candidate) (bytes : Heap) (m : Memory) (a b : Slot) (n : Nat) :
    Decidable (c.available bytes m a b n) := by
  unfold Candidate.available
  infer_instance

def select (pool : List Candidate) (bytes : Heap) (m : Memory) (a b : Slot) (n : Nat) :
    Option Candidate :=
  pool.find? fun c => decide (c.available bytes m a b n)

def borrowedStack (k : Kind) (f : Region) (s : Stack Value) (l r : Pointer) : Stack Value :=
  setCell (setCell s (f.base+k.site.left) (.initialized (.shared l)))
    (f.base+k.site.right) (.initialized (.shared r))

def reservations (k : Kind) (f : Region) (p : Place) : NativeSetCall14.Reservation :=
  fun j => if j = f.base+k.site.dst then some p else none

/-- Reference assignments replace the previous Copy value when the same
parser block runs again. An owned value cannot occupy a reference local. -/
@[simp] def referenceLocal : NativeFrame14.Cell Value → Bool
  | .initialized (.owned _) => false
  | _ => true

def readyFrame (k : Kind) (cap : Nat) (f : Region) (s : Stack Value) : Prop :=
  f.within cap ∧ k.itemOwner < f.slots ∧ 9 < f.slots ∧
  k.site.left < f.slots ∧ k.site.right < f.slots ∧ k.site.dst < f.slots ∧
  referenceLocal (s (f.base+k.site.left)) = true ∧
  referenceLocal (s (f.base+k.site.right)) = true ∧
  (s (f.base+k.site.dst)).value = none

instance (k : Kind) (cap : Nat) (f : Region) (s : Stack Value) :
    Decidable (readyFrame k cap f s) := by
  unfold readyFrame
  infer_instance

structure Result where
  bytes : Heap
  memory : Memory
  stack : Stack Value
  owner : Place
  next : Nat

def finishCall (k : Kind) (cap : Nat) (f : Region) (returned : Stack Value)
    (old item : Place) (sr rr : NativeSet14.Region) (l r : Pointer) (merged : Heap)
    (live : Memory) : Option Result := do
  let releasedLeft ← NativeLoan14.release live old.address l
  let released ← NativeLoan14.release releasedLeft item.address r
  let retiredLeft ← NativeLoan14.free released old.address old
  let dropped := setCell returned (f.base+9) .vacant
  let (.owned out, moved) ← NativeFrame14.fetch cap f NativeSetCall14.copyable
    dropped (.move k.site.dst) | none
  let installed ← NativeFrame14.init cap f moved 9 (.owned out)
  let retired ← NativeLoan14.free retiredLeft item.address item
  return ⟨clear (clear merged old sr) item rr, retired,
    setCell installed (f.base+k.itemOwner) .vacant, out, k.finish⟩

def execute (k : Kind) (cap : Nat) (f : Region) (s : Stack Value)
    (old item : Place) (a b : Slot) (c : Candidate) (bytes : Heap) (m : Memory) :
    Option Result := do
  let (l, ml) ← NativeLoan14.borrow m old.address old .shared
  let (r, mlr) ← NativeLoan14.borrow ml item.address item .shared
  let d := c.slot mlr.nextId
  let (dst, live) ← NativeLoan14.allocate mlr c.header d.region
  let (_, returned, _) ← NativeSetCall14.call k.site cap f (borrowedStack k f s l r)
    (reservations k f dst) bytes live
  let merged ← NativeMerge14.union bytes a b d
  finishCall k cap f returned old item a.region b.region l r merged live

/-- The heap comes from the reserved, stepwise merge. The binary call
establishes the MIR argument and return transfers on the same live loans
and reservation. The left reference is moved and the right copy becomes
stale when its loan is released. -/
def run (k : Kind) (cap : Nat) (f : Region) (s : Stack Value) (pool : List Candidate)
    (bytes : Heap) (m : Memory) : Option Result := do
  if readyFrame k cap f s then
    let .owned old ← (s (f.base+9)).value | none
    let .owned item ← (s (f.base+k.itemOwner)).value | none
    let sr ← NativeNormalize14.registered m old
    let rr ← NativeNormalize14.registered m item
    let a : Slot := ⟨sr,view old⟩
    let b : Slot := ⟨rr,view item⟩
    if apart a b then
      let xs ← fetch bytes a
      let ys ← fetch bytes b
      let c ← select pool bytes m a b (xs.length+ys.length)
      execute k cap f s old item a b c bytes m
    else none
  else none

/-- Initial ownership and initialized byte contents at the cut. The model
requires both owners to be available for a fresh top-level shared borrow. -/
structure Initial (k : Kind) (cap : Nat) (f : Region) (s : Stack Value)
    (bytes : Heap) (m : Memory) where
  oldHeader : Nat
  itemHeader : Nat
  oldAllocation : Allocation NativeSet14.Region
  itemAllocation : Allocation NativeSet14.Region
  oldRegion : NativeSet14.Region
  itemRegion : NativeSet14.Region
  leftWords : List WordInterval
  rightWords : List WordInterval
  frame : readyFrame k cap f s
  oldLocal : s (f.base+9) = .initialized (.owned (NativeLoan14.place oldHeader oldAllocation))
  itemLocal : s (f.base+k.itemOwner) = .initialized (.owned (NativeLoan14.place itemHeader itemAllocation))
  oldFound : m.atAddress oldHeader = some oldAllocation
  itemFound : m.atAddress itemHeader = some itemAllocation
  oldUnborrowed : oldAllocation.stack = []
  itemUnborrowed : itemAllocation.stack = []
  oldPayload : oldAllocation.payload = some oldRegion
  itemPayload : itemAllocation.payload = some itemRegion
  sourcesApart : apart ⟨oldRegion,view (NativeLoan14.place oldHeader oldAllocation)⟩
    ⟨itemRegion,view (NativeLoan14.place itemHeader itemAllocation)⟩
  oldBytes : fetch bytes ⟨oldRegion,view (NativeLoan14.place oldHeader oldAllocation)⟩ = some leftWords
  itemBytes : fetch bytes ⟨itemRegion,view (NativeLoan14.place itemHeader itemAllocation)⟩ = some rightWords

def Initial.old (i : Initial k cap f s bytes m) : Place :=
  NativeLoan14.place i.oldHeader i.oldAllocation

def Initial.item (i : Initial k cap f s bytes m) : Place :=
  NativeLoan14.place i.itemHeader i.itemAllocation

def Initial.left (i : Initial k cap f s bytes m) : Slot := ⟨i.oldRegion,view i.old⟩

def Initial.right (i : Initial k cap f s bytes m) : Slot := ⟨i.itemRegion,view i.item⟩

def sourceLocals (k : Kind) : List Nat := [9,k.itemOwner,k.site.left,k.site.right,k.site.dst]

def outside (d : Slot) (q : Nat) : Prop :=
  (q < d.place.header ∨ d.place.header+24 ≤ q) ∧
  (q < d.region.data ∨ d.region.data+8*d.region.capacity ≤ q)

private theorem apart_headers {a b : Slot} (sep : apart a b) :
    a.place.header ≠ b.place.header := by
  have h := sep.2.1
  unfold NativeBinary14.disjoint at h
  omega

private theorem apart_symm {a b : Slot} (sep : apart a b) : apart b a := by
  obtain ⟨ids,hh,hd,dh,dd⟩ := sep
  have flip {a n b l : Nat} (h : NativeBinary14.disjoint a n b l) :
      NativeBinary14.disjoint b l a n := by
    unfold NativeBinary14.disjoint at *
    omega
  exact ⟨Ne.symm ids,flip hh,flip dh,flip hd,flip dd⟩

private theorem clear_preserves {bytes old r slot xs}
    (sep : apart slot ⟨r,view old⟩) (read : fetch bytes slot = some xs) :
    fetch (clear bytes old r) slot = some xs := by
  apply NativeBinary14.preserved (dst := r) (dp := view old) _ sep read
  intro q head data
  simp [clear,footprint,view] at head ⊢
  have no : ¬ ((old.address ≤ q ∧ q < old.address+24) ∨
      (r.data ≤ q ∧ q < r.data+8*r.capacity)) := by omega
  simp [no]

private theorem ready_prefix {bytes r p n len}
    (full : NativeSet14.Ready bytes r p n) (le : len ≤ n) :
    NativeSet14.Ready bytes r p len := by
  obtain ⟨cur,head,align,bound,legal,freehead,freedata⟩ := full
  have size : n ≤ r.capacity := legal.1
  exact ⟨cur,head,align,bound,⟨le.trans size,legal.2⟩,freehead,
    VecPayload14.vacant_prefix _ _ _ _ le freedata⟩

private theorem logical_length (xs ys : List WordInterval) :
    (NativeBinary14.projected .union (xs.map project) (ys.map project)).length ≤
      xs.length + ys.length := by
  have := MirNormalizeLookup14.fold_length (MirUnion14.selected xs ys) []
  have len := (RustCharsetUnion.selected_perm (xs.map project) (ys.map project)).length_eq
  rw [← MirUnion14.selected_project,List.length_map,List.length_append,List.length_map,List.length_map] at len
  unfold NativeBinary14.projected RustCharsetUnion.union
  have push : MatchRelA3Charset.pinnedNormalize.merge.push RustCharsetPrimitives.u32Max =
      RustCharsetNormalize.pushMerged RustCharsetPrimitives.u32Max := by
    funext accumulated item
    cases accumulated <;> simp [MatchRelA3Charset.pinnedNormalize, MatchRelA3Charset.PushProgram.push,
      MatchRelA3Charset.BoundField.read, RustCharsetNormalize.pushMerged, RustCharsetNormalize.saturatingSuccessor]
  rw [← MirUnion14.selected_project,← push]
  change ((List.map project (MirUnion14.selected xs ys)).foldl _ (List.map project [])).reverse.length ≤ _
  rw [← MirNormalizationEntry14.fold_refines]
  simp only [List.length_reverse,List.length_map]
  simpa [len] using this

theorem select_available {pool bytes m a b n c}
    (h : select pool bytes m a b n = some c) : c.available bytes m a b n := by
  have good := List.find?_some (p := fun j : Candidate => decide (j.available bytes m a b n)) h
  exact of_decide_eq_true good

theorem select_singleton {bytes m a b n c}
    (available : c.available bytes m a b n) : select [c] bytes m a b n = some c := by
  exact List.find?_cons_of_pos (decide_eq_true available)

theorem select_of_available {pool bytes m a b n}
    (space : ∃ c ∈ pool, Candidate.available c bytes m a b n) :
    ∃ c ∈ pool, select pool bytes m a b n = some c := by
  cases h : select pool bytes m a b n with
  | some c => exact ⟨c,List.mem_of_find?_eq_some h,rfl⟩
  | none =>
    obtain ⟨c,member,ready⟩ := space
    exact False.elim (List.find?_eq_none.mp h c member (decide_eq_true ready))

/-- The result is decoded from the actual merged heap, after both owners'
footprints have been cleared. Only the five modeled stack slots and three
register addresses may change. -/
structure Effect (im : Input raw manifest) (i : Initial k cap f s bytes m)
    (c : Candidate) (result : Result) : Prop where
  block : result.next = k.finish
  owner : result.owner = ⟨c.header,m.nextId,0⟩
  registered : NativeNormalize14.registered result.memory result.owner =
    some (c.slot m.nextId).region
  nextId : result.memory.nextId = m.nextId+1
  idsValid : NativeLoan14.IdsValid m → NativeLoan14.IdsValid result.memory
  decoded : ∃ zs, NativeNormalize14.read result.bytes result.memory result.owner = some zs ∧
    im.calls.image.program.union.val.run (i.leftWords.map project) (i.rightWords.map project) =
      some (.ok (zs.map project))
  accumulator : result.stack (f.base+9) = .initialized (.owned result.owner)
  movedReturn : result.stack (f.base+k.site.dst) = .moved
  movedLoan : result.stack (f.base+k.site.left) = .moved
  staleCopy : result.stack (f.base+k.site.right) =
      .initialized (.shared (NativeLoan14.issue i.itemHeader i.itemAllocation .shared))
  droppedItem : result.stack (f.base+k.itemOwner) = .vacant
  retired : result.memory.atAddress i.oldHeader = none ∧ result.memory.atAddress i.itemHeader = none
  staleRead : NativeLoan14.read result.memory i.oldHeader
      (NativeLoan14.issue i.oldHeader i.oldAllocation .shared) = none ∧
    NativeLoan14.read result.memory i.itemHeader
      (NativeLoan14.issue i.itemHeader i.itemAllocation .shared) = none
  staleOwner : NativeNormalize14.read result.bytes result.memory i.old = none ∧
    NativeNormalize14.read result.bytes result.memory i.item = none
  bytesCleared : ∀ q, footprint i.old i.oldRegion q ∨ footprint i.item i.itemRegion q →
    result.bytes q = none
  bytesFrame : ∀ q, outside (c.slot m.nextId) q → ¬ footprint i.old i.oldRegion q →
    ¬ footprint i.item i.itemRegion q → result.bytes q = bytes q
  memoryFrame : ∀ q, q ≠ c.header → q ≠ i.oldHeader → q ≠ i.itemHeader →
    result.memory.atAddress q = m.atAddress q
  stackFrame : ∀ q, (∀ j ∈ sourceLocals k, q ≠ f.base+j) → result.stack q = s q

private theorem select_stack {k cap f s} (h : readyFrame k cap f s) (l r : Pointer) :
    (borrowedStack k f s l r (f.base+k.site.left) = .initialized (.shared l)) ∧
    (borrowedStack k f s l r (f.base+k.site.right) = .initialized (.shared r)) ∧
    (borrowedStack k f s l r (f.base+k.site.dst)).value = none := by
  obtain ⟨_,_,_,_,_,_,_,_,vacant⟩ := h
  cases k <;> simp_all [borrowedStack,setCell,Kind.site]

private def callStack (k : Kind) (f : Region) (s : Stack Value) (l r : Pointer) (dst : Place) :
    Stack Value :=
  setCell (NativeSetCall14.moved k.site f (borrowedStack k f s l r))
    (f.base+k.site.dst) (.initialized (.owned dst))

private def clearedAcc (k : Kind) (f : Region) (s : Stack Value)
    (l r : Pointer) (dst : Place) : Stack Value :=
  setCell (callStack k f s l r dst) (f.base+9) .vacant

private def movedDst (k : Kind) (f : Region) (s : Stack Value)
    (l r : Pointer) (dst : Place) : Stack Value :=
  setCell (clearedAcc k f s l r dst) (f.base+k.site.dst) .moved

private def finalStack (k : Kind) (f : Region) (s : Stack Value)
    (l r : Pointer) (dst : Place) : Stack Value :=
  setCell (setCell (movedDst k f s l r dst) (f.base+9) (.initialized (.owned dst)))
    (f.base+k.itemOwner) .vacant

private theorem continue_stack {k cap f s} (h : readyFrame k cap f s) (l r : Pointer)
    (dst : Place) :
    NativeFrame14.fetch cap f NativeSetCall14.copyable (clearedAcc k f s l r dst)
      (.move k.site.dst) = some (.owned dst,movedDst k f s l r dst) ∧
    NativeFrame14.init cap f (movedDst k f s l r dst) 9 (.owned dst) =
      some (setCell (movedDst k f s l r dst) (f.base+9) (.initialized (.owned dst))) := by
  obtain ⟨fit,_,acc,_,_,target,_,_,_⟩ := h
  have atTarget := NativeFrame14.locate_of_within fit target
  have atAcc := NativeFrame14.locate_of_within fit acc
  cases k <;> simp_all [NativeFrame14.fetch,NativeFrame14.init,NativeFrame14.Cell.value,
    clearedAcc,movedDst,callStack,setCell,Kind.site]

private def reserveMemory (m : Memory) (c : Candidate) : Memory :=
  { NativeLoan14.store m c.header (some ⟨m.nextId,0,0,some (c.slot m.nextId).region,[]⟩)
    with nextId := m.nextId+1 }

private theorem register_exact {m c} (empty : m.atAddress c.header = none) :
    NativeLoan14.allocate m c.header (c.slot m.nextId).region =
      some (⟨c.header,m.nextId,0⟩, reserveMemory m c) := by
  simp [NativeLoan14.allocate,empty,reserveMemory,NativeLoan14.place]

private theorem reserve_here {m c} :
    (reserveMemory m c).atAddress c.header =
      some ⟨m.nextId,0,0,some (c.slot m.nextId).region,[]⟩ := by
  exact NativeLoan14.store_here ..

private theorem reserve_elsewhere {m c q} (different : q ≠ c.header) :
    (reserveMemory m c).atAddress q = m.atAddress q := by
  exact NativeLoan14.store_elsewhere _ _ _ _ different

/-- Execute each checked parser cut from its two owned CharSets and a
pool that contains a suitable fresh footprint. All results follow from
the initial heap and ownership state. -/
theorem succeeds (im : Input raw manifest) (i : Initial k cap f s bytes m)
    (picked : select pool bytes m i.left i.right (i.leftWords.length+i.rightWords.length) = some c) :
    ∃ result, run k cap f s pool bytes m = some result ∧ Effect im i c result := by
  let dst : Place := ⟨c.header,m.nextId,0⟩
  let d := c.slot m.nextId
  let l := NativeLoan14.issue i.oldHeader i.oldAllocation .shared
  let r := NativeLoan14.issue i.itemHeader i.itemAllocation .shared
  let la := NativeLoan14.push i.oldAllocation .shared
  let ra := NativeLoan14.push i.itemAllocation .shared
  let ml := NativeLoan14.store m i.oldHeader (some la)
  let mlr := NativeLoan14.store ml i.itemHeader (some ra)
  let live := reserveMemory mlr c
  let releasedL := NativeLoan14.store live i.oldHeader (some {la with stack := la.stack.tail})
  let released := NativeLoan14.store releasedL i.itemHeader (some {ra with stack := ra.stack.tail})
  let dropped := NativeLoan14.store released i.oldHeader none
  let retired := NativeLoan14.store dropped i.itemHeader none
  have sources : apart i.left i.right := i.sourcesApart
  have fetchL : fetch bytes i.left = some i.leftWords := i.oldBytes
  have fetchR : fetch bytes i.right = some i.rightWords := i.itemBytes
  have oi : i.oldHeader ≠ i.itemHeader := apart_headers sources
  have ⟨empty,sepL,sepR,room,_⟩ := select_available picked
  change apart i.left d at sepL
  change apart i.right d at sepR
  change NativeSet14.Ready bytes d.region d.place _ at room
  have oc : i.oldHeader ≠ c.header := apart_headers sepL
  have ic : i.itemHeader ≠ c.header := apart_headers sepR
  have empty' : m.atAddress c.header = none := Option.isNone_iff_eq_none.mp empty
  have lookupL : NativeLoan14.locate m i.oldHeader i.old = some i.oldAllocation := by
    simp [NativeLoan14.locate,i.oldFound,Initial.old]
  have lookupR : NativeLoan14.locate m i.itemHeader i.item = some i.itemAllocation := by
    simp [NativeLoan14.locate,i.itemFound,Initial.item]
  have regL : NativeNormalize14.registered m i.old = some i.oldRegion := by
    change (NativeLoan14.locate m i.oldHeader i.old).bind _ = _
    simp [lookupL,i.oldPayload]
  have regR : NativeNormalize14.registered m i.item = some i.itemRegion := by
    change (NativeLoan14.locate m i.itemHeader i.item).bind _ = _
    simp [lookupR,i.itemPayload]
  have borrowL : NativeLoan14.borrow m i.oldHeader i.old .shared = some (l,ml) := by
    simp [NativeLoan14.borrow,lookupL,i.oldUnborrowed,i.oldPayload,l,ml,la]
  have borrowR : NativeLoan14.borrow ml i.itemHeader i.item .shared = some (r,mlr) := by
    have lookup : NativeLoan14.locate ml i.itemHeader i.item = some i.itemAllocation := by
      simp [NativeLoan14.locate,ml,Ne.symm oi,i.itemFound,Initial.item]
    simp [NativeLoan14.borrow,lookup,i.itemUnborrowed,i.itemPayload,r,mlr,ra]
  have alloc : NativeLoan14.allocate mlr c.header d.region = some (dst,live) := by
    apply register_exact
    simp [mlr,ml,Ne.symm ic,Ne.symm oc,empty']
  have liveL : live.atAddress i.oldHeader = some la := by
    rw [reserve_elsewhere oc]
    simp [mlr,ml,oi]
  have liveR : live.atAddress i.itemHeader = some ra := by
    rw [reserve_elsewhere ic]
    simp [mlr]
  have locL : NativeLoan14.locateLoan live i.oldHeader l = some la := by
    simp [NativeLoan14.locateLoan,NativeLoan14.locate,liveL,NativeLoan14.issue,NativeLoan14.push,l,la,
      NativeLoan14.place]
  have locR : NativeLoan14.locateLoan live i.itemHeader r = some ra := by
    simp [NativeLoan14.locateLoan,NativeLoan14.locate,liveR,NativeLoan14.issue,NativeLoan14.push,r,ra,
      NativeLoan14.place]
  have releasedLocR : NativeLoan14.locateLoan releasedL i.itemHeader r = some ra := by
    simp [NativeLoan14.locateLoan,NativeLoan14.locate,releasedL,Ne.symm oi,liveR,
      NativeLoan14.issue,NativeLoan14.push,r,ra,NativeLoan14.place]
  have dest : NativeTransfer14.destination live dst = some d := by
    change ((do
      let a ← NativeLoan14.locate live c.header dst
      if a.stack = [] then
        let rg ← a.payload
        return (⟨rg,view dst⟩ : Slot)
      else none) : Option Slot) = _
    have liveD : live.atAddress c.header = some ⟨m.nextId,0,0,some d.region,[]⟩ :=
      reserve_here
    simp [NativeLoan14.locate,liveD,NativeLoan14.place,dst,d,Candidate.slot,view]
  have recvL : NativeTransfer14.receiver live l = some i.left := by
    change ((do
      if l.loan.kind = MirBorrow14.Kind.shared then
        let rg ← NativeLoan14.read live i.oldHeader l
        return (⟨rg,view l.place⟩ : Slot)
      else none) : Option Slot) = _
    simp [NativeLoan14.read,locL,show la.payload = some i.oldRegion from i.oldPayload,
      show l.loan.kind = MirBorrow14.Kind.shared from rfl,show l.place = i.old from rfl,Initial.left]
  have recvR : NativeTransfer14.receiver live r = some i.right := by
    change ((do
      if r.loan.kind = MirBorrow14.Kind.shared then
        let rg ← NativeLoan14.read live i.itemHeader r
        return (⟨rg,view r.place⟩ : Slot)
      else none) : Option Slot) = _
    simp [NativeLoan14.read,locR,show ra.payload = some i.itemRegion from i.itemPayload,
      show r.loan.kind = MirBorrow14.Kind.shared from rfl,show r.place = i.item from rfl,Initial.right]
  have releaseL : NativeLoan14.release live i.oldHeader l = some releasedL := by
    simp [NativeLoan14.release,locL,releasedL]
  have releaseR : NativeLoan14.release releasedL i.itemHeader r = some released := by
    simp [NativeLoan14.release,releasedLocR,released]
  have freeL : NativeLoan14.free released i.oldHeader i.old = some dropped := by
    simp [NativeLoan14.free,NativeLoan14.locate,released,releasedL,oi,la,NativeLoan14.push,
      NativeLoan14.place,Initial.old,i.oldUnborrowed,dropped]
  have freeR : NativeLoan14.free dropped i.itemHeader i.item = some retired := by
    simp [NativeLoan14.free,NativeLoan14.locate,dropped,released,Ne.symm oi,ra,NativeLoan14.push,
      NativeLoan14.place,Initial.item,i.itemUnborrowed,retired]
  have op : k.site.op = .union := by cases k <;> rfl
  obtain ⟨fit,_,_,lf,rf,df,_,_,_⟩ := i.frame
  obtain ⟨inL,inR,vacant⟩ := select_stack i.frame l r
  have exactRoom : NativeSet14.Ready bytes d.region d.place
      (NativeBinary14.projected k.site.op (i.leftWords.map project) (i.rightWords.map project)).length := by
    rw [op]
    exact ready_prefix room (logical_length _ _)
  obtain ⟨logical,post,called⟩ := NativeSetCall14.succeeds k.site_mem fit ⟨lf,rf,df⟩ inL inR vacant
    (show reservations k f dst (f.base+k.site.dst) = some dst by simp [reservations])
    recvL recvR dest (.inl sources) ⟨sepL,sepR⟩ fetchL fetchR exactRoom
  have returned : post = callStack k f s l r dst := by
    obtain ⟨_,_,_,_,_,_,left,right,slot,_,postEq,_⟩ := NativeSetCall14.storage called
    rw [inL] at left
    rw [inR] at right
    simp [reservations] at slot
    cases left
    cases right
    cases slot
    exact postEq
  obtain ⟨merged,zs,merge,readMerged,linked⟩ :=
    NativeMerge14.union_exact im.calls.image.program fetchL fetchR ⟨sepL,sepR⟩ room
  let finalBytes := clear (clear merged i.old i.oldRegion) i.item i.itemRegion
  let result : Result := ⟨finalBytes,retired,finalStack k f s l r dst,dst,k.finish⟩
  obtain ⟨move,install⟩ := continue_stack i.frame l r dst
  have updates : run k cap f s pool bytes m = some result := by
    have sourceL : (s (f.base+9)).value = some (.owned i.old) := by
      simp [i.oldLocal,Initial.old,NativeFrame14.Cell.value]
    have sourceR : (s (f.base+k.itemOwner)).value = some (.owned i.item) := by
      simp [i.itemLocal,Initial.item,NativeFrame14.Cell.value]
    have called' : NativeSetCall14.call k.site cap f (borrowedStack k f s l r)
        (reservations k f dst) bytes live = some (logical,callStack k f s l r dst,k.site.next) :=
      returned ▸ called
    have finish : finishCall k cap f (callStack k f s l r dst) i.old i.item
        i.oldRegion i.itemRegion l r merged live = some result := by
      unfold finishCall
      simp only [show i.old.address = i.oldHeader from rfl,show i.item.address = i.itemHeader from rfl]
      rw [releaseL]
      simp only [Bind.bind,Option.bind_some]
      rw [releaseR]
      simp only [Option.bind_some]
      rw [freeL]
      simp only [Option.bind_some]
      change (do
        let (.owned out, moved) ← NativeFrame14.fetch cap f NativeSetCall14.copyable
          (clearedAcc k f s l r dst) (.move k.site.dst) | none
        let installed ← NativeFrame14.init cap f moved 9 (.owned out)
        let retired' ← NativeLoan14.free dropped i.itemHeader i.item
        return ⟨clear (clear merged i.old i.oldRegion) i.item i.itemRegion, retired',
          setCell installed (f.base+k.itemOwner) .vacant, out, k.finish⟩) = some result
      rw [move]
      simp only [Bind.bind,Option.bind_some]
      rw [install]
      simp only [Option.bind_some]
      rw [freeR]
      rfl
    have perform : execute k cap f s i.old i.item i.left i.right c bytes m = some result := by
      unfold execute
      change (do
        let (l', ml') ← NativeLoan14.borrow m i.oldHeader i.old .shared
        let (r', mlr') ← NativeLoan14.borrow ml' i.itemHeader i.item .shared
        let d' := c.slot mlr'.nextId
        let (dst', live') ← NativeLoan14.allocate mlr' c.header d'.region
        let (_, returned', _) ← NativeSetCall14.call k.site cap f (borrowedStack k f s l' r')
          (reservations k f dst') bytes live'
        let merged' ← NativeMerge14.union bytes i.left i.right d'
        finishCall k cap f returned' i.old i.item i.oldRegion i.itemRegion l' r' merged' live') = _
      rw [borrowL]
      simp only [Bind.bind,Option.bind_some]
      rw [borrowR]
      simp only [Option.bind_some]
      change (do
        let (dst', live') ← NativeLoan14.allocate mlr c.header d.region
        let (_, returned', _) ← NativeSetCall14.call k.site cap f (borrowedStack k f s l r)
          (reservations k f dst') bytes live'
        let merged' ← NativeMerge14.union bytes i.left i.right d
        finishCall k cap f returned' i.old i.item i.oldRegion i.itemRegion l r merged' live') = _
      rw [alloc]
      simp only [Bind.bind,Option.bind_some]
      rw [called']
      simp only [Option.bind_some]
      rw [merge]
      exact finish
    unfold run
    rw [ite_eq_left i.frame,sourceL]
    simp only [Bind.bind,Option.bind_some]
    rw [sourceR]
    simp only [Option.bind_some]
    rw [regL]
    simp only [Option.bind_some]
    rw [regR]
    simp only [Option.bind_some]
    change (if apart i.left i.right then
      (do
        let xs ← fetch bytes i.left
        let ys ← fetch bytes i.right
        let c' ← select pool bytes m i.left i.right (xs.length+ys.length)
        execute k cap f s i.old i.item i.left i.right c' bytes m)
      else none) = _
    rw [ite_eq_left sources,fetchL]
    simp only [Bind.bind,Option.bind_some]
    rw [fetchR]
    simp only [Option.bind_some]
    rw [picked]
    exact perform
  refine ⟨result,updates,?_⟩
  have finalReg : NativeNormalize14.registered retired dst = some d.region := by
    have liveD : live.atAddress c.header = some ⟨m.nextId,0,0,some d.region,[]⟩ :=
      reserve_here
    simp [NativeNormalize14.registered,NativeLoan14.locate,retired,dropped,released,releasedL,
      Ne.symm oc,Ne.symm ic,liveD,NativeLoan14.place,dst]
  have finalRead : NativeNormalize14.read finalBytes retired dst = some zs := by
    rw [NativeNormalize14.read,finalReg]
    exact clear_preserves (apart_symm sepR) (clear_preserves (apart_symm sepL) readMerged)
  have retiredL : retired.atAddress i.oldHeader = none := by simp [retired,dropped,oi]
  have retiredR : retired.atAddress i.itemHeader = none := by simp [retired]
  have ids (h : NativeLoan14.IdsValid m) : NativeLoan14.IdsValid retired :=
    NativeLoan14.free_idsValid (NativeLoan14.free_idsValid
      (NativeLoan14.release_idsValid (NativeLoan14.release_idsValid
        (NativeLoan14.allocate_idsValid
          (NativeLoan14.borrow_idsValid (NativeLoan14.borrow_idsValid h borrowL) borrowR) alloc)
        releaseL) releaseR) freeL) freeR
  refine ⟨rfl,rfl,finalReg,rfl,ids,⟨zs,finalRead,linked⟩,?_,?_,?_,?_,?_,
    ⟨retiredL,retiredR⟩,?_,?_,?_,?_,?_,?_⟩
  all_goals try
    change finalStack k f s l r dst _ = _
    cases k <;> simp [finalStack,movedDst,clearedAcc,callStack,borrowedStack,NativeSetCall14.moved,
      setCell,Kind.site,Kind.itemOwner,r,result]
  · change NativeLoan14.read retired i.oldHeader l = none ∧ NativeLoan14.read retired i.itemHeader r = none
    simp [NativeLoan14.read,NativeLoan14.locateLoan,NativeLoan14.locate,retiredL,retiredR]
  · change NativeNormalize14.read finalBytes retired i.old = none ∧
      NativeNormalize14.read finalBytes retired i.item = none
    simp [NativeNormalize14.read,NativeNormalize14.registered,NativeLoan14.locate,Initial.old,Initial.item,
      NativeLoan14.place,retiredL,retiredR]
  · intro q changed
    change finalBytes q = none
    rcases changed with h | h <;> simp [finalBytes,clear,h]
  · intro q ⟨head,data⟩ old item
    change finalBytes q = bytes q
    simp [finalBytes,clear,old,item,NativeMerge14.union_frame merge q head data]
  · intro q nc no ni
    change retired.atAddress q = m.atAddress q
    simp only [retired,dropped,released,releasedL,NativeLoan14.store_elsewhere _ _ _ _ no,
      NativeLoan14.store_elsewhere _ _ _ _ ni]
    rw [reserve_elsewhere nc]
    simp [mlr,ml,no,ni]
  · intro q safe
    change finalStack k f s l r dst q = s q
    have acc := safe 9 (by simp [sourceLocals])
    have item := safe k.itemOwner (by simp [sourceLocals])
    have lhs := safe k.site.left (by simp [sourceLocals])
    have rhs := safe k.site.right (by simp [sourceLocals])
    have temp := safe k.site.dst (by simp [sourceLocals])
    have moved : k.site.moveLeft = true := by cases k <;> rfl
    simp [finalStack,movedDst,clearedAcc,callStack,borrowedStack,NativeSetCall14.moved,
      setCell,acc,item,lhs,rhs,temp,moved]

theorem succeeds_from_pool (im : Input raw manifest) (i : Initial k cap f s bytes m)
    (space : ∃ c ∈ pool, Candidate.available c bytes m i.left i.right
      (i.leftWords.length+i.rightWords.length)) :
    ∃ c ∈ pool, ∃ result, run k cap f s pool bytes m = some result ∧ Effect im i c result := by
  obtain ⟨c,member,picked⟩ := select_of_available space
  obtain ⟨result,ran,effect⟩ := succeeds im i picked
  exact ⟨c,member,result,ran,effect⟩

end RegexRel.SourceMatch.Trust.NativeClassUpdate14
