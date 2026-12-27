module

public import RegexRel.SourceMatch.Trust.NativeClassRequests14
public import RegexRel.SourceMatch.Trust.NativeClassCleanup14
public import RegexRel.RustDebugChar

/-! Prepare two literal ClassAtom locals on the incoming class heap.
The first and second allocations extend the same registry and fence. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassEndpoints14

open NativeClassEntry14 (Loop Owned)
open NativeClassCleanup14 (Aggregate Aggregates Bound)
open NativeClassCost14 (physical)
open NativeClassRequests14 (itemMark)
open NativeFrame14 (Region Stack setCell)
open NativeSetCall14 (Value)
open NativeLoan14 (Place)
open NativeNormalize14 (Memory registered footprint)
open NativeSuffix14 (Fence Space nextIndex header endAddress)
open MirIntervalBytes14 (Heap)
open MirNormalization14 (WordInterval project)
open MirCharsetConstruct14 (endpoints)
open RustDebugChar (ofChar toChar)

def markAfter (mark : Nat) : Nat := endAddress (nextIndex mark) 1

def words (ch : Scalar) : List WordInterval := [endpoints ch ch]

def atom (p : Place) (ch : Scalar) (span : Nat × Nat) : Aggregate :=
  ⟨p,some (toChar ch),span⟩

def install (f : Region) (locals : Aggregates) (second first : Aggregate) : Aggregates :=
  setCell (setCell locals (f.base+34) (.initialized first)) (f.base+53) (.initialized second)

structure Result where
  bytes : Heap
  memory : Memory
  first : Aggregate
  second : Aggregate
  locals : Aggregates

def prepare (mark : Nat) (f : Region) (locals : Aggregates) (lo hi : Scalar)
    (loSpan hiSpan : Nat × Nat) (bytes : Heap) (m : Memory) (p : Place)
    (kept : List Place) : Option Result := do
  let (a,mid,one) ← NativeClassRequests14.prepare mark (.raw (toChar lo)) (words lo) bytes m p kept
  let (b,out,two) ← NativeClassRequests14.prepare (markAfter mark) (.raw (toChar hi))
    (words hi) mid one p (a :: kept)
  let first := atom a lo loSpan
  let second := atom b hi hiSpan
  return ⟨out,two,first,second,install f locals second first⟩

variable {cap mark : Nat} {f : Region} {s : Stack Value}
  {bytes : Heap} {m : Memory} {p : Place} {kept : List Place}

structure Prepared (cap : Nat) (f : Region) (s : Stack Value) (mark : Nat)
    (locals : Aggregates) (lo hi : Scalar) (loSpan hiSpan : Nat × Nat)
    (bytes : Heap) (m : Memory) (p : Place) (kept : List Place) (out : Result) : Prop where
  ran : prepare mark f locals lo hi loSpan hiSpan bytes m p kept = some out
  loop : Loop cap f s out.bytes out.memory p (out.second.owner :: out.first.owner :: kept)
  fence : Fence out.bytes out.memory (p :: out.second.owner :: out.first.owner :: kept)
    (markAfter (markAfter mark))
  bound : Bound f out.locals out.second out.first
  firstOwned : Owned out.memory out.first.owner
  secondOwned : Owned out.memory out.second.owner
  firstNew : out.first.owner ∉ kept
  secondNew : out.second.owner ∉ kept
  distinct : out.second.owner ≠ out.first.owner
  counter : out.memory.nextId = m.nextId + 2
  future : NativeHistory14.Future m out.memory
  firstPhysical : physical out.bytes out.memory out.first.owner = some ⟨words lo,1⟩
  secondPhysical : physical out.bytes out.memory out.second.owner = some ⟨words hi,1⟩
  oldPhysical : ∀ q ∈ p :: kept, physical out.bytes out.memory q = physical bytes m q
  allocations : ∀ q ∈ p :: kept, out.memory.atAddress q.address = m.atAddress q.address
  reads : ∀ q ∈ p :: kept, NativeNormalize14.read out.bytes out.memory q = NativeNormalize14.read bytes m q
  reserved : ∀ q ∈ p :: kept, ∀ r, registered m q = some r →
    ∀ j, footprint q r j → out.bytes j = bytes j
  firstPlace : out.first.owner = ⟨header (nextIndex mark), m.nextId, 0⟩
  secondPlace : out.second.owner = ⟨header (nextIndex (markAfter mark)), m.nextId+1, 0⟩
  firstLiteral : out.first.literal = some (toChar lo)
  secondLiteral : out.second.literal = some (toChar hi)
  firstSpan : out.first.span = loSpan
  secondSpan : out.second.span = hiSpan
  localsEq : out.locals = install f locals out.second out.first

@[simp] theorem word_projection (ch : Scalar) :
    (words ch).map project = RustCharsetPrimitives.singleton ch := by
  simp [words,endpoints,project,MirInterval14.scalarWord,RustCharsetPrimitives.singleton]

private theorem atom_bound (f : Region) (locals : Aggregates) (second first : Aggregate) :
    Bound f (install f locals second first) second first := by
  exact ⟨by simp [install,setCell],
    by simp [install,setCell]⟩

private theorem preserved {a mid one ch}
    (loop : Loop cap f s bytes m p kept)
    (fence : Fence bytes m (p :: kept) mark)
    (ready : NativeClassRequests14.Prepared cap f s mark (.raw (toChar ch)) (words ch)
      bytes m p kept a mid one) :
    (∀ q ∈ p :: kept, one.atAddress q.address = m.atAddress q.address) ∧
    (∀ q ∈ p :: kept, NativeNormalize14.read mid one q = NativeNormalize14.read bytes m q) ∧
    ∀ q ∈ p :: kept, ∀ r, registered m q = some r → ∀ j, footprint q r j → mid j = bytes j := by
  have ran := ready.ran
  unfold NativeClassRequests14.prepare at ran
  obtain ⟨valid,_,_,retained,frame⟩ := NativeHeapGuard14.checked_extend loop.heap ran
  obtain ⟨_,allocated⟩ := NativeHeapGuard14.checked_allocatePublish_spec ran
  unfold NativeHeapGuard14.allocatePublish at allocated
  obtain ⟨⟨new,memory⟩,step,tail⟩ := Option.bind_eq_some_iff.mp allocated
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  have newReg := NativeHeapGuard14.allocate_registered step
  refine ⟨?_,fun q mem => (retained q mem).2,?_⟩
  · intro q mem
    obtain ⟨r,_,reg,_⟩ := loop.heap.live q mem
    have below := (fence.bounds q mem r reg).1
    have above := NativeSuffix14.nextIndex_above mark
    exact (NativeLoan14.allocate_spec step).2.2.2.2 q.address (by omega)
  · intro q mem r reg j inside
    have h : q ≠ a := by
      intro eq
      have below := (fence.bounds q mem r reg).1
      rw [eq,ready.itemPlace] at below
      have above := NativeSuffix14.nextIndex_above mark
      change header (nextIndex mark)+24 ≤ mark at below
      omega
    have sep := valid.separated q (List.mem_cons_of_mem _ mem) a (by simp) h
      r _ ((retained q mem).1.trans reg) newReg
    exact frame j (NativeHeapGuard14.footprint_disjoint sep inside)

theorem prepare_exact (loop : Loop cap f s bytes m p kept)
    (fence : Fence bytes m (p :: kept) mark) (lo hi : Scalar)
    (loSpan hiSpan : Nat × Nat) (locals : Aggregates)
    (firstRoom : Space mark (nextIndex mark) 1)
    (secondRoom : Space (markAfter mark) (nextIndex (markAfter mark)) 1) :
    ∃ out, Prepared cap f s mark locals lo hi loSpan hiSpan bytes m p kept out := by
  obtain ⟨a,mid,one,left⟩ :=
    NativeClassRequests14.prepare_exact loop fence (.raw (toChar lo)) (words lo) firstRoom
  have fenceOne : Fence mid one (p :: a :: kept) (markAfter mark) :=
    left.fence.restrict (by simp [or_left_comm])
  obtain ⟨b,bytes',two,right⟩ :=
    NativeClassRequests14.prepare_exact left.loop fenceOne (.raw (toChar hi)) (words hi) secondRoom
  obtain ⟨alloc1,read1,bytes1⟩ := preserved loop fence left
  obtain ⟨alloc2,read2,bytes2⟩ := preserved left.loop fenceOne right
  have protect (q : Place) (mem : q ∈ p :: kept) : q ∈ p :: a :: kept := by
    rcases List.mem_cons.mp mem with rfl | prior
    · simp
    · simp [prior]
  have allocations (q : Place) (mem : q ∈ p :: kept) :
      two.atAddress q.address = m.atAddress q.address :=
    (alloc2 q (protect q mem)).trans (alloc1 q mem)
  have reads (q : Place) (mem : q ∈ p :: kept) :
      NativeNormalize14.read bytes' two q = NativeNormalize14.read bytes m q :=
    (read2 q (protect q mem)).trans (read1 q mem)
  have phys2 (q : Place) (mem : q ∈ p :: a :: kept) :
      physical bytes' two q = physical mid one q := by
    simp only [physical,NativeHeapGuard14.registered_frame (alloc2 q mem),read2 q mem]
  let first := atom a lo loSpan
  let second := atom b hi hiSpan
  let out : Result := ⟨bytes',two,first,second,install f locals second first⟩
  refine ⟨out,⟨?_,right.loop,?_,atom_bound f locals second first,left.item.frame (alloc2 a (by simp)),
    right.item,left.fresh,?_,?_,?_,left.future.trans right.future,?_,right.itemProjection,
    ?_,allocations,reads,?_,left.itemPlace,?_,rfl,rfl,rfl,rfl,rfl⟩⟩
  · simp [prepare,left.ran,right.ran,out,first,second]
  · change Fence bytes' two (p :: b :: a :: kept) (markAfter (markAfter mark))
    exact right.fence.restrict (by simp [or_left_comm])
  · exact fun mem => right.fresh (List.mem_cons_of_mem _ mem)
  · change b ≠ a
    exact fun eq => right.fresh (by simp [eq])
  · rw [right.counter,left.counter]
  · exact (phys2 a (by simp)).trans left.itemProjection
  · intro q mem
    change physical bytes' two q = physical bytes m q
    simp only [physical,NativeHeapGuard14.registered_frame (allocations q mem),reads q mem]
  · intro q mem r reg j inside
    have reg1 := (NativeHeapGuard14.registered_frame (alloc1 q mem)).trans reg
    exact (bytes2 q (protect q mem) r reg1 j inside).trans (bytes1 q mem r reg j inside)
  · change b = ⟨header (nextIndex (markAfter mark)),m.nextId+1,0⟩
    rw [right.itemPlace,left.counter]

theorem Prepared.literalProjections {locals lo hi loSpan hiSpan out}
    (ready : Prepared cap f s mark locals lo hi loSpan hiSpan bytes m p kept out) :
    out.first.literal.map ofChar = some lo ∧ out.second.literal.map ofChar = some hi := by
  simp [ready.firstLiteral,ready.secondLiteral]

theorem Prepared.localsFrame {locals lo hi loSpan hiSpan out}
    (ready : Prepared cap f s mark locals lo hi loSpan hiSpan bytes m p kept out)
    {j : Nat} (first : j ≠ f.base+34) (second : j ≠ f.base+53) :
    out.locals j = locals j := by
  simp [ready.localsEq,install,setCell,first,second]

theorem prepare_bounded (loop : Loop cap f s bytes m p kept)
    (fence : Fence bytes m (p :: kept) mark) (lo hi : Scalar)
    (loSpan hiSpan : Nat × Nat) (locals : Aggregates)
    (bounded : markAfter (markAfter mark) ≤ 2^64) :
    ∃ out, Prepared cap f s mark locals lo hi loSpan hiSpan bytes m p kept out := by
  have room (limit : Nat) (endFits : markAfter limit ≤ 2^64) :
      Space limit (nextIndex limit) 1 :=
    NativeSuffix14.Space.of_positive_capacity (NativeSuffix14.nextIndex_above limit)
      (NativeSuffix14.nextIndex_positive limit) (by decide) endFits (by decide)
  have second := room (markAfter mark) bounded
  exact prepare_exact loop fence lo hi loSpan hiSpan locals
    (room mark (second.forward.trans bounded)) second

private theorem physical_words {bytes : Heap} {m : Memory} {owner : Place} {ch : Scalar}
    (got : physical bytes m owner = some ⟨words ch,1⟩) :
    ∃ r, registered m owner = some r ∧ r.capacity = 1 ∧
      NativeNormalize14.read bytes m owner = some (words ch) := by
  obtain ⟨r,reg,got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨items,load,eq⟩ := Option.bind_eq_some_iff.mp got
  have same := Option.some.inj eq
  exact ⟨r,reg,congrArg MirPaidClassUnion14.State.capacity same,
    load.trans (congrArg (fun state : MirPaidClassUnion14.State => some state.words) same)⟩

theorem Prepared.decoded {locals lo hi loSpan hiSpan out}
    (ready : Prepared cap f s mark locals lo hi loSpan hiSpan bytes m p kept out) :
    (∃ r, registered out.memory out.first.owner = some r ∧ r.capacity = 1 ∧
      NativeNormalize14.read out.bytes out.memory out.first.owner = some (words lo)) ∧
    (∃ r, registered out.memory out.second.owner = some r ∧ r.capacity = 1 ∧
      NativeNormalize14.read out.bytes out.memory out.second.owner = some (words hi)) :=
  ⟨physical_words ready.firstPhysical,physical_words ready.secondPhysical⟩

theorem Prepared.installation {locals lo hi loSpan hiSpan out}
    (ready : Prepared cap f s mark locals lo hi loSpan hiSpan bytes m p kept out)
    (firstVacant : locals (f.base+34) = .vacant)
    (secondVacant : locals (f.base+53) = .vacant) :
    ∃ mid, NativeFrame14.init cap f locals 34 out.first = some mid ∧
      NativeFrame14.init cap f mid 53 out.second = some out.locals := by
  have slots := ready.loop.idle.slots
  have first := NativeFrame14.locate_of_within ready.loop.idle.fits (show 34 < f.slots by omega)
  have second := NativeFrame14.locate_of_within ready.loop.idle.fits (show 53 < f.slots by omega)
  let mid := setCell locals (f.base+34) (.initialized out.first)
  refine ⟨mid,?_,?_⟩
  · simp [NativeFrame14.init,first,firstVacant,NativeFrame14.Cell.value,mid]
  · simp [NativeFrame14.init,second,secondVacant,NativeFrame14.Cell.value,
      mid,ready.localsEq,install,setCell]

end RegexRel.SourceMatch.Trust.NativeClassEndpoints14
