module

public import RegexRel.SourceMatch.Trust.NativeClassEntry14

/-! The range update returns to bb68 with both endpoint aggregates live.
The flat stack describes the CharSet call locals and has an idle slot 34.
A second frame projection represents the complete `ClassAtom` locals. Dropping
one of those slots frees its CharSet field and discards its Copy fields. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassCleanup14

open NativeClassEntry14 (Loop Owned restrict)
open NativeClassUpdate14 (Result)
open NativeFrame14 (Region Stack setCell)
open NativeLoan14 (Place free)
open NativeNormalize14 (Memory clear footprint registered separate)
open NativeHistory14 (Future Gone)
open NativeHeapGuard14 (Valid)

structure Aggregate where
  owner : Place
  literal : Option Char
  span : Nat × Nat
  deriving DecidableEq, Repr

abbrev Aggregates := Stack Aggregate

structure Bound (f : Region) (locals : Aggregates) (second first : Aggregate) : Prop where
  secondLocal : locals (f.base+53) = .initialized second
  firstLocal : locals (f.base+34) = .initialized first

def rows : List (Nat × String) :=
  [(57379, "                    let _34: parser::ClassAtom;"),
   (57394, "                            let _53: parser::ClassAtom;"),
   (57500, "    bb11: {"),
   (57501, "        _17 = &(*_1);"),
   (57502, "        _16 = Parser::<'_>::peek(move _17) -> [return: bb15, unwind unreachable];"),
   (57604, "        _34 = move _40;"),
   (57691, "        _53 = move _58;"),
   (57692, "        _63 = copy (_34.1: std::option::Option<char>);"),
   (57693, "        _64 = copy (_53.1: std::option::Option<char>);"),
   (57705, "        _71 = copy ((_53.2: ast::Span).1: usize);"),
   (57767, "        _86 = copy (_34.2: ast::Span);"),
   (57768, "        _87 = copy (_53.2: ast::Span);"),
   (57792, "        drop(_91) -> [return: bb68, unwind unreachable];"),
   (57795, "    bb68: {"),
   (57796, "        drop(_53) -> [return: bb72, unwind unreachable];"),
   (57801, "        _94 = &(_34.0: charset::CharSet);"),
   (57809, "    bb71: {"),
   (57810, "        _9 = move _92;"),
   (57811, "        goto -> bb72;"),
   (57814, "    bb72: {"),
   (57815, "        drop(_34) -> [return: bb11, unwind unreachable];"),
   (58176, "        _0 = ClassAtom { set: move _3, literal: move _4, span: copy _2 };")]

def checked (image : List String) : Bool :=
  rows.all fun (line,row) => image[line-1]? == some row

structure Image (raw : ByteArray) (manifest : String) where
  update : NativeClassUpdate14.Input raw manifest
  bound : checked (update.calls.raw.capture.image.splitOn "\n") = true

def check (update : NativeClassUpdate14.Input raw manifest) : Option (Image raw manifest) :=
  if h : checked (update.calls.raw.capture.image.splitOn "\n") then some ⟨update,h⟩ else none

theorem Image.lines (im : Image raw manifest) :
    ∀ row, ∀ (_mem : row ∈ rows),
      (im.update.calls.raw.capture.image.splitOn "\n")[row.1-1]? = some row.2 := by
  intro row mem
  exact eq_of_beq (List.all_eq_true.mp im.bound row mem)

def drop (cap : Nat) (f : Region) (localId next : Nat) (out : Result)
    (locals : Aggregates) : Option (Result × Aggregates) := do
  let addr ← f.locate cap localId
  let atom ← (locals addr).value
  let r ← registered out.memory atom.owner
  let m ← free out.memory atom.owner.address atom.owner
  return ({out with bytes := clear out.bytes atom.owner r, memory := m, next},
    setCell locals addr .vacant)

def range (cap : Nat) (f : Region) (out : Result) (locals : Aggregates) :
    Option (Result × Aggregates) := do
  if out.next = 68 then
    let (mid, remaining) ← drop cap f 53 72 out locals
    drop cap f 34 11 mid remaining
  else none

/-- A drop keeps the flat call frame and accumulator. The entire aggregate
slot becomes vacant, including its scalar projections. -/
structure Dropped (out : Result) (locals : Aggregates) (addr : Nat) (atom : Aggregate)
    (next : Nat) (after : Result) (remaining : Aggregates) (places : List Place) : Prop where
  motion : after.next = next ∧ after.owner = out.owner ∧ after.stack = out.stack
  localFrame : remaining = setCell locals addr .vacant
  retired : after.memory.atAddress atom.owner.address = none
  gone : Gone after.memory atom.owner
  nextId : after.memory.nextId = out.memory.nextId
  future : Future out.memory after.memory
  heap : Valid after.bytes after.memory places
  memoryFrame : ∀ q, q ≠ atom.owner.address → after.memory.atAddress q = out.memory.atAddress q
  allocations : ∀ q, ∀ (_mem : q ∈ places),
    after.memory.atAddress q.address = out.memory.atAddress q.address
  reserved : ∀ q, ∀ (_mem : q ∈ places), ∀ r, registered out.memory q = some r →
    ∀ j, footprint q r j → after.bytes j = out.bytes j
  reads : ∀ q, ∀ (_mem : q ∈ places),
    NativeNormalize14.read after.bytes after.memory q = NativeNormalize14.read out.bytes out.memory q
  cleared : ∃ r, registered out.memory atom.owner = some r ∧
    free out.memory atom.owner.address atom.owner = some after.memory ∧
    after.bytes = clear out.bytes atom.owner r

private theorem drop_succeeds {cap f localId next out locals addr atom places}
    (located : NativeFrame14.Region.locate f cap localId = some addr)
    (live : locals addr = .initialized atom)
    (valid : Valid out.bytes out.memory (atom.owner :: places))
    (owned : Owned out.memory atom.owner) (distinct : atom.owner ∉ places) :
    ∃ after remaining, drop cap f localId next out locals = some (after,remaining) ∧
      Dropped out locals addr atom next after remaining places := by
  obtain ⟨a,loc,unborrowed⟩ := owned
  obtain ⟨r,_,reg,_⟩ := valid.live atom.owner (by simp)
  let m := NativeLoan14.store out.memory atom.owner.address none
  have freed : free out.memory atom.owner.address atom.owner = some m := by
    simp [free,loc,unborrowed,m]
  obtain ⟨_,retired,counter,memFrame⟩ := NativeLoan14.free_spec freed
  let bytes := clear out.bytes atom.owner r
  have separated (q : Place) (mem : q ∈ places) (s : NativeSet14.Region)
      (qr : registered out.memory q = some s) : separate atom.owner q r s :=
    valid.separated atom.owner (by simp) q (List.mem_cons_of_mem _ mem)
      (fun same => distinct (same ▸ mem)) r s reg qr
  have allocations (q : Place) (mem : q ∈ places) :
      m.atAddress q.address = out.memory.atAddress q.address := by
    obtain ⟨s,_,qr,_⟩ := valid.live q (List.mem_cons_of_mem _ mem)
    exact memFrame q.address (NativeNormalize14.separate_headers (separated q mem s qr))
  have regions (q : Place) (mem : q ∈ places) :
      registered m q = registered out.memory q :=
    NativeHeapGuard14.registered_frame (allocations q mem)
  have reserved (q : Place) (mem : q ∈ places) (s : NativeSet14.Region)
      (qr : registered out.memory q = some s) (j : Nat) (hit : footprint q s j) :
      bytes j = out.bytes j := by
    have outside := NativeHeapGuard14.footprint_disjoint
      (NativeHeapGuard14.separate_symm (separated q mem s qr)) hit
    simp [bytes,clear,outside]
  have kept := NativeHeapGuard14.preserve
    (restrict valid (fun q mem => List.mem_cons_of_mem _ mem))
    (NativeRegistry14.free_valid valid.registry freed) regions reserved
  have reads (q : Place) (mem : q ∈ places) :
      NativeNormalize14.read bytes m q = NativeNormalize14.read out.bytes out.memory q := by
    obtain ⟨s,words,qr,decoded⟩ := valid.live q (List.mem_cons_of_mem _ mem)
    have readback := NativeHeapGuard14.read_frame decoded (reserved q mem s qr)
    simp [NativeNormalize14.read,regions q mem,qr,decoded,readback]
  refine ⟨{out with bytes, memory := m, next}, setCell locals addr .vacant, ?_,
    ⟨⟨rfl,rfl,rfl⟩,rfl,retired,NativeHistory14.free_gone valid.registry freed,counter,
      NativeHistory14.freed freed,kept,memFrame,allocations,reserved,reads,r,reg,freed,rfl⟩⟩
  simp [drop,located,live,NativeFrame14.Cell.value,reg,freed,bytes]

structure RangeEffect (cap : Nat) (f : Region) (out : Result) (locals : Aggregates)
    (second first : Aggregate) (kept : List Place) (after : Result) (remaining : Aggregates) : Prop where
  steps : ∃ mid middle,
    drop cap f 53 72 out locals = some (mid,middle) ∧
    Dropped out locals (f.base+53) second 72 mid middle (first.owner :: out.owner :: kept) ∧
    drop cap f 34 11 mid middle = some (after,remaining) ∧
    Dropped mid middle (f.base+34) first 11 after remaining (out.owner :: kept)
  block : after.next = 11
  owner : after.owner = out.owner
  stack : after.stack = out.stack
  loop : Loop cap f after.stack after.bytes after.memory after.owner kept
  future : Future out.memory after.memory
  nextId : after.memory.nextId = out.memory.nextId
  retired : after.memory.atAddress second.owner.address = none ∧
    after.memory.atAddress first.owner.address = none
  gone : Gone after.memory second.owner ∧ Gone after.memory first.owner
  memoryFrame : ∀ q, q ≠ second.owner.address → q ≠ first.owner.address →
    after.memory.atAddress q = out.memory.atAddress q
  byteFrame : ∃ r s, registered out.memory second.owner = some r ∧
    registered out.memory first.owner = some s ∧
    after.bytes = clear (clear out.bytes second.owner r) first.owner s
  allocations : ∀ q, ∀ (_mem : q ∈ out.owner :: kept),
    after.memory.atAddress q.address = out.memory.atAddress q.address
  reads : ∀ q, ∀ (_mem : q ∈ out.owner :: kept),
    NativeNormalize14.read after.bytes after.memory q = NativeNormalize14.read out.bytes out.memory q
  reserved : ∀ q, ∀ (_mem : q ∈ out.owner :: kept), ∀ r, registered out.memory q = some r →
    ∀ j, footprint q r j → after.bytes j = out.bytes j
  vacant : remaining (f.base+53) = .vacant ∧ remaining (f.base+34) = .vacant
  frame : ∀ j, j ≠ f.base+53 → j ≠ f.base+34 → remaining j = locals j

/-- Execute the two actual drops, retaining the accumulator and every
tracked survivor through the bb11 loop boundary. -/
theorem succeeds {cap f out locals second first kept}
    (reached : out.next = 68)
    (loop : Loop cap f out.stack out.bytes out.memory out.owner (second.owner :: first.owner :: kept))
    (bound : Bound f locals second first)
    (secondOwned : Owned out.memory second.owner) (firstOwned : Owned out.memory first.owner)
    (distinct : second.owner ≠ first.owner)
    (secondNew : second.owner ∉ kept) (firstNew : first.owner ∉ kept) :
    ∃ after remaining, range cap f out locals = some (after,remaining) ∧
      RangeEffect cap f out locals second first kept after remaining := by
  have slots := loop.idle.slots
  have locSecond := NativeFrame14.locate_of_within loop.idle.fits (show 53 < f.slots by omega)
  have locFirst := NativeFrame14.locate_of_within loop.idle.fits (show 34 < f.slots by omega)
  have ownerSecond : out.owner ≠ second.owner := fun h => loop.distinct (by simp [h])
  have ownerFirst : out.owner ≠ first.owner := fun h => loop.distinct (by simp [h])
  have secondValid : Valid out.bytes out.memory (second.owner :: first.owner :: out.owner :: kept) :=
    restrict loop.heap (by simp [or_left_comm])
  obtain ⟨mid,middle,stepSecond,droppedSecond⟩ := drop_succeeds (next := 72) locSecond bound.secondLocal
    secondValid secondOwned (by simp [distinct,Ne.symm ownerSecond,secondNew])
  have firstLocal : middle (f.base+34) = .initialized first := by
    rw [droppedSecond.localFrame]
    simpa [setCell] using bound.firstLocal
  have firstMemory := droppedSecond.allocations first.owner (by simp)
  obtain ⟨after,remaining,stepFirst,droppedFirst⟩ := drop_succeeds (next := 11) locFirst firstLocal
    droppedSecond.heap (firstOwned.frame firstMemory) (by simp [Ne.symm ownerFirst,firstNew])
  have future := droppedSecond.future.trans droppedFirst.future
  have allocations (q : Place) (mem : q ∈ out.owner :: kept) :
      after.memory.atAddress q.address = out.memory.atAddress q.address :=
    (droppedFirst.allocations q mem).trans
      (droppedSecond.allocations q (List.mem_cons_of_mem _ mem))
  have reads (q : Place) (mem : q ∈ out.owner :: kept) :
      NativeNormalize14.read after.bytes after.memory q = NativeNormalize14.read out.bytes out.memory q :=
    (droppedFirst.reads q mem).trans (droppedSecond.reads q (List.mem_cons_of_mem _ mem))
  have reserved (q : Place) (mem : q ∈ out.owner :: kept) (r : NativeSet14.Region)
      (reg : registered out.memory q = some r) (j : Nat) (hit : footprint q r j) :
      after.bytes j = out.bytes j := by
    have mem' := List.mem_cons_of_mem first.owner mem
    have frame := NativeHeapGuard14.registered_frame (droppedSecond.allocations q mem')
    exact (droppedFirst.reserved q mem r (frame.trans reg) j hit).trans
      (droppedSecond.reserved q mem' r reg j hit)
  have owner := droppedFirst.motion.2.1.trans droppedSecond.motion.2.1
  have stack := droppedFirst.motion.2.2.trans droppedSecond.motion.2.2
  have loop' : Loop cap f after.stack after.bytes after.memory after.owner kept := by
    rw [owner,stack]
    exact ⟨droppedFirst.heap,fun h => loop.distinct (by simp [h]),
      loop.owner.frame (allocations out.owner (by simp)),loop.idle.later future⟩
  obtain ⟨r,regSecond,_,clrSecond⟩ := droppedSecond.cleared
  obtain ⟨s,regFirst,_,clrFirst⟩ := droppedFirst.cleared
  have regFirst' := (NativeHeapGuard14.registered_frame firstMemory).symm.trans regFirst
  have addresses : second.owner.address ≠ first.owner.address :=
    NativeNormalize14.separate_headers
      (loop.heap.separated first.owner (by simp) second.owner (by simp)
        (Ne.symm distinct) s r regFirst' regSecond)
  have frame : remaining = setCell (setCell locals (f.base+53) .vacant) (f.base+34) .vacant := by
    rw [droppedFirst.localFrame,droppedSecond.localFrame]
  refine ⟨after,remaining,by simp [range,reached,stepSecond,stepFirst],
    ⟨⟨mid,middle,stepSecond,droppedSecond,stepFirst,droppedFirst⟩,droppedFirst.motion.1,owner,stack,
      loop',future,droppedFirst.nextId.trans droppedSecond.nextId,
      ⟨(droppedFirst.memoryFrame _ addresses).trans droppedSecond.retired,droppedFirst.retired⟩,
      ⟨droppedSecond.gone.later droppedFirst.future,droppedFirst.gone⟩,?_,
      ⟨r,s,regSecond,regFirst',by rw [clrFirst,clrSecond]⟩,allocations,reads,reserved,?_,?_⟩⟩
  · intro q hs hf
    exact (droppedFirst.memoryFrame q hf).trans (droppedSecond.memoryFrame q hs)
  · simp [frame,setCell]
  · intro j hs hf
    simp [frame,setCell,hs,hf]

theorem Image.execution (im : Image raw manifest) {cap f out locals second first kept}
    (reached : out.next = 68)
    (loop : Loop cap f out.stack out.bytes out.memory out.owner (second.owner :: first.owner :: kept))
    (bound : Bound f locals second first)
    (secondOwned : Owned out.memory second.owner) (firstOwned : Owned out.memory first.owner)
    (distinct : second.owner ≠ first.owner)
    (secondNew : second.owner ∉ kept) (firstNew : first.owner ∉ kept) :
    ∃ after remaining, range cap f out locals = some (after,remaining) ∧
      RangeEffect cap f out locals second first kept after remaining ∧
      ∀ row, ∀ (_mem : row ∈ rows),
        (im.update.calls.raw.capture.image.splitOn "\n")[row.1-1]? = some row.2 := by
  obtain ⟨after,remaining,ran,effect⟩ :=
    succeeds reached loop bound secondOwned firstOwned distinct secondNew firstNew
  exact ⟨after,remaining,ran,effect,im.lines⟩

/-- The item update already executes bb72 on the CharSet field. Reflect the
same drop in the aggregate projection by discarding the already-retired
owner handle and both Copy fields. -/
def item (cap : Nat) (f : Region) (out : Result) (locals : Aggregates) :
    Option Aggregates := do
  if out.next = 11 then
    let addr ← f.locate cap 34
    let atom ← (locals addr).value
    if (out.memory.atAddress atom.owner.address).isNone then
      return setCell locals addr .vacant
    else none
  else none

theorem item_finished {im : NativeClassUpdate14.Input raw manifest}
    {cap f s bytes m c out locals first}
    {i : NativeClassUpdate14.Initial .item cap f s bytes m}
    (effect : NativeClassUpdate14.Effect im i c out)
    (localFirst : locals (f.base+34) = .initialized first) (projection : first.owner = i.item) :
    ∃ remaining, item cap f out locals = some remaining ∧
      out.next = 11 ∧ out.stack (f.base+34) = .vacant ∧ remaining (f.base+34) = .vacant ∧
      ∀ j, j ≠ f.base+34 → remaining j = locals j := by
  have located := NativeFrame14.locate_of_within i.frame.1
    (show 34 < f.slots from i.frame.2.1)
  have next : out.next = 11 := effect.block
  refine ⟨setCell locals (f.base+34) .vacant,?_,next,effect.droppedItem,by simp [setCell],?_⟩
  · simp [item,next,located,localFirst,NativeFrame14.Cell.value,projection,
      NativeClassUpdate14.Initial.item,NativeLoan14.place,effect.retired.2]
  · intro j away
    simp [setCell,away]

end RegexRel.SourceMatch.Trust.NativeClassCleanup14
