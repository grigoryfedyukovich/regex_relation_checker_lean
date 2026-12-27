module

public import RegexRel.SourceMatch.Trust.NativeClassEntry14
public import RegexRel.SourceMatch.Trust.NativeClassPool14
public import RegexRel.SourceMatch.Trust.NativeClassCost14

/-! A unit member publishes its operand on the incoming heap before the
union reservation is issued. A permitted union reserves a second vector
above that operand. The next cut keeps the same heap and registry. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassRequests14

open MirIntervalBytes14 (Heap)
open MirNormalization14 (WordInterval)
open NativeFrame14 (Region Stack)
open NativeSetCall14 (Value)
open NativeLoan14 (Place)
open NativeNormalize14 (Memory registered)
open NativeClassEntry14 (Loop Owned)
open NativeClassLocals14 (install)
open NativeClassUpdate14 (Initial Result)
open NativeClassCost14 (physical oldState itemState paidRun)
open NativeHeapGuard14 (checkedAllocatePublish)
open NativeSuffix14 (Fence Space header data endAddress nextIndex)
open MirPaidClassUnion14 (State)
open MirPaid14 (Meter Exec)
open RegexSourceLanguage (ClassToken)

variable {cap mark : Nat} {f : Region} {s : Stack Value} {bytes : Heap}
  {m : Memory} {p : Place} {kept : List Place}

def itemCapacity (u : ClassToken) (incoming : List WordInterval) : Nat :=
  ClassUnionBudget.operandCapacity (.unit u) incoming.length

def itemMark (mark : Nat) (u : ClassToken) (incoming : List WordInterval) : Nat :=
  endAddress (nextIndex mark) (itemCapacity u incoming)

def prepare (mark : Nat) (u : ClassToken) (incoming : List WordInterval)
    (bytes : Heap) (m : Memory) (p : Place) (kept : List Place) : Option (Place × Heap × Memory) :=
  checkedAllocatePublish bytes m (p :: kept) (header (nextIndex mark)) (data (nextIndex mark))
    (itemCapacity u incoming) incoming

def destination (mark : Nat) (u : ClassToken) (incoming : List WordInterval) (old : State) :
    NativeClassUpdate14.Candidate :=
  NativeClassPool14.candidate (nextIndex (itemMark mark u incoming)) (old.words.length + incoming.length)

def resultMark (mark : Nat) (u : ClassToken) (incoming : List WordInterval) (old : State) : Nat :=
  endAddress (nextIndex (itemMark mark u incoming)) (old.words.length + incoming.length)

/-- Read the installed operand and accumulator before constructing the
singleton pool. The destination exists as a proposal until the journal
admits the actual checked update. -/
def run (meter : Meter) (cursor cap : Nat) (f : Region) (s : Stack Value) (mark : Nat)
    (u : ClassToken) (incoming : List WordInterval) (bytes : Heap) (m : Memory)
    (p : Place) (kept : List Place) : Exec Result :=
  match prepare mark u incoming bytes m p kept with
  | none => MirPaid14.lift none
  | some (q, next, after) =>
    let started := install .item f s q
    match NativeClassCost14.operands .item f started next after with
    | none => MirPaid14.lift none
    | some (old, operand) =>
      paidRun meter cursor .item 0 cap f started kept
        [destination mark u operand.words old] next after

theorem itemCapacity_covers (u : ClassToken) (incoming : List WordInterval) :
    incoming.length ≤ itemCapacity u incoming := by
  cases u <;> simp only [itemCapacity, ClassUnionBudget.operandCapacity]
  · exact Nat.le_refl _
  · split
    · exact ClassUnionStorage.push_capacity_covers _
    · exact Nat.le_refl _

/-- Prepared state before the unit union. The published owner is tracked
even though its local is installed by the subsequent call. -/
structure Prepared (cap : Nat) (f : Region) (s : Stack Value) (mark : Nat) (u : ClassToken)
    (incoming : List WordInterval) (bytes : Heap) (m : Memory) (p : Place) (kept : List Place)
    (q : Place) (next : Heap) (after : Memory) : Prop where
  ran : prepare mark u incoming bytes m p kept = some (q, next, after)
  loop : Loop cap f s next after p (q :: kept)
  item : Owned after q
  fresh : q ∉ kept
  oldProjection : physical next after p = physical bytes m p
  itemProjection : physical next after q = some ⟨incoming, itemCapacity u incoming⟩
  itemPlace : q = ⟨header (nextIndex mark), m.nextId, 0⟩
  counter : after.nextId = m.nextId + 1
  future : NativeHistory14.Future m after
  fence : Fence next after (q :: p :: kept) (itemMark mark u incoming)

theorem prepare_exact (loop : Loop cap f s bytes m p kept) (fence : Fence bytes m (p :: kept) mark)
    (u : ClassToken) (incoming : List WordInterval)
    (room : Space mark (nextIndex mark) (itemCapacity u incoming)) :
    ∃ (q : Place) (next : Heap) (after : Memory),
      Prepared cap f s mark u incoming bytes m p kept q next after := by
  let index := nextIndex mark
  let capacity := itemCapacity u incoming
  obtain ⟨q, next, after, ran, valid, _⟩ := NativeHeapGuard14.checked_extend_ready
    (items := incoming) loop.heap (NativeSuffix14.fence_fits fence room.above)
    (fence.memory _ room.above)
    (NativeSuffix14.ready fence room (itemCapacity_covers u incoming))
  obtain ⟨placeEq, counter, advanced⟩ := NativeSuffix14.allocate_fence loop.heap fence room ran
  obtain ⟨_, located, itemRead, retained, _⟩ := NativeHeapGuard14.checked_extend loop.heap ran
  obtain ⟨_, rawRan⟩ := NativeHeapGuard14.checked_allocatePublish_spec ran
  unfold NativeHeapGuard14.allocatePublish at rawRan
  obtain ⟨⟨q', after'⟩, allocated, tail⟩ := Option.bind_eq_some_iff.mp rawRan
  obtain ⟨_, _, pairEq⟩ := Option.bind_eq_some_iff.mp tail
  cases pairEq
  have future := NativeHistory14.allocated allocated
  have fresh : q ∉ p :: kept := by
    intro member
    obtain ⟨r, _, reg, _⟩ := loop.heap.live q member
    have below := (fence.bounds q member r reg).1
    have above := room.above
    rw [placeEq] at below
    change mark ≤ header index at above
    change header index + 24 ≤ mark at below
    omega
  have oldAddress : p.address ≠ header index := by
    obtain ⟨r, _, reg, _⟩ := loop.heap.live p (by simp)
    have below := (fence.bounds p (by simp) r reg).1
    have above := room.above
    change mark ≤ header index at above
    omega
  have same := (NativeLoan14.allocate_spec allocated).2.2.2.2 p.address oldAddress
  have itemReg := NativeHeapGuard14.allocate_registered allocated
  refine ⟨q, next, after, ran, loop.frame valid fresh same future, ⟨_, located, rfl⟩, ?_, ?_, ?_,
    placeEq, counter, future, advanced⟩
  · exact fun member => fresh (List.mem_cons_of_mem _ member)
  · obtain ⟨regionEq, readEq⟩ := retained p (by simp)
    simp only [physical, regionEq, readEq]
  · exact NativeClassCost14.physical_eq itemReg itemRead

variable {u : ClassToken} {incoming : List WordInterval}
  {q : Place} {next : Heap} {after : Memory}

theorem Prepared.initial
    (ready : Prepared cap f s mark u incoming bytes m p kept q next after)
    {old : State} (oldRead : physical bytes m p = some old) :
    ∃ i : Initial .item cap f (install .item f s q) next after,
      NativeClassGuard14.Tracking i kept ∧
      Fence next after (i.old :: i.item :: kept) (itemMark mark u incoming) ∧
      oldState i = old ∧ itemState i = ⟨incoming, itemCapacity u incoming⟩ := by
  obtain ⟨i, iOld, iItem, tracking⟩ := NativeClassEntry14.derive ready.loop ready.item ready.fresh .item
  refine ⟨i, tracking, ?_, ?_, ?_⟩
  · rw [iOld, iItem]
    exact ready.fence.restrict (by simp [or_left_comm])
  · have read := NativeClassCost14.old_physical i
    rw [iOld, ready.oldProjection, oldRead] at read
    exact Option.some.inj read.symm
  · have read := NativeClassCost14.item_physical i
    rw [iItem, ready.itemProjection] at read
    exact Option.some.inj read.symm

theorem Prepared.run_eq (meter : Meter) (cursor : Nat)
    (ready : Prepared cap f s mark u incoming bytes m p kept q next after)
    {i : Initial .item cap f (install .item f s q) next after}
    {old : State} (oldEq : oldState i = old) (itemEq : itemState i = ⟨incoming, itemCapacity u incoming⟩) :
    run meter cursor cap f s mark u incoming bytes m p kept =
      paidRun meter cursor .item 0 cap f (install .item f s q) kept
        [destination mark u incoming old] next after := by
  rw [run, ready.ran]
  simp only [NativeClassCost14.operands_eq i, oldEq, itemEq]

/-- One successful unit member. Both footprints follow from the incoming
fence and numeric address bounds. The output is read from the returned
native owner and becomes the typed accumulator for the next member. -/
theorem succeeds {raw : ByteArray} {manifest mir : String}
    (im : NativeClassUpdate14.Input raw manifest) (code : ClassCompilation.Image mir)
    (meter : Meter) (cursor owner : Nat) (u : ClassToken) (incoming : List WordInterval)
    (loop : Loop cap f s bytes m p kept) (fence : Fence bytes m (p :: kept) mark)
    {old : State} (oldRead : physical bytes m p = some old)
    (itemRoom : Space mark (nextIndex mark) (itemCapacity u incoming))
    (destRoom : Space (itemMark mark u incoming) (nextIndex (itemMark mark u incoming))
      (old.words.length + incoming.length))
    (fits : MirPaidClassUnion14.peak (.unit u) old incoming ≤ meter.bytes) :
    ∃ out typed,
      run meter cursor cap f s mark u incoming bytes m p kept =
        ⟨[MirPaidClassUnion14.cut cursor (.unit u) old incoming], .ok (some out)⟩ ∧
      MirClassFold14.step code.program owner old.words (.unit u) incoming = some typed ∧
      MirPaidClassUnion14.step meter code.program cursor owner old (.unit u) incoming =
        ⟨[MirPaidClassUnion14.cut cursor (.unit u) old incoming],
          .ok (some (MirPaidClassUnion14.after (.unit u) old incoming typed))⟩ ∧
      physical out.bytes out.memory out.owner = some (MirPaidClassUnion14.after (.unit u) old incoming typed) ∧
      Loop cap f out.stack out.bytes out.memory out.owner kept ∧
      Fence out.bytes out.memory (out.owner :: kept) (resultMark mark u incoming old) ∧
      NativeHistory14.Future m out.memory ∧ out.memory.nextId = m.nextId + 2 ∧
      out.owner = ⟨(destination mark u incoming old).header, m.nextId + 1, 0⟩ := by
  obtain ⟨q, next, after, prepared⟩ := prepare_exact loop fence u incoming itemRoom
  obtain ⟨i, tracking, cutFence, oldEq, itemEq⟩ := prepared.initial oldRead
  have itemCap : (itemState i).capacity =
      ClassUnionBudget.operandCapacity (.unit u) (itemState i).words.length := by
    rw [itemEq]
    rfl
  have widthEq : i.leftWords.length + i.rightWords.length = old.words.length + incoming.length := by
    change (oldState i).words.length + (itemState i).words.length = _
    rw [oldEq, itemEq]
  have room : Space (itemMark mark u incoming) (nextIndex (itemMark mark u incoming))
      (i.leftWords.length + i.rightWords.length) := by
    rw [widthEq]
    exact destRoom
  let c := destination mark u incoming old
  have candidateEq : NativeClassPool14.candidate (nextIndex (itemMark mark u incoming))
      (i.leftWords.length + i.rightWords.length) = c := by
    rw [widthEq]
    rfl
  obtain ⟨safe, available⟩ := NativeClassPool14.available i tracking cutFence room
  rw [candidateEq] at safe available
  have space : ∃ candidate, candidate ∈ [c] ∧
      candidate.capacity = i.leftWords.length + i.rightWords.length ∧
      NativeHeapGuard14.Fits after kept candidate.header candidate.data candidate.capacity ∧
      candidate.available next after i.left i.right (i.leftWords.length + i.rightWords.length) := by
    refine ⟨c, by simp, widthEq.symm, ?_, available⟩
    intro saved member r reg
    exact safe saved (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member)) r reg
  have paidFits : NativeClassCost14.peak 0 (oldState i) (itemState i) ≤ meter.bytes := by
    rw [NativeClassCost14.peak_eq (.unit u) 0 (oldState i) (itemState i) itemCap rfl, oldEq, itemEq]
    exact fits
  obtain ⟨selected, out, typed, member, paid, effect, guarded, step, typedPaid, projection⟩ :=
    NativeClassCost14.succeeds code meter cursor owner 0 (.unit u) im i tracking itemCap rfl paidFits space
  have selectedEq : selected = c := List.mem_singleton.mp member
  subst selected
  have event := NativeClassCost14.cut_eq cursor (.unit u) 0 (oldState i) (itemState i) itemCap rfl
  have postFence := NativeClassPool14.post_fence cutFence destRoom effect guarded
  have nextLoop := NativeClassEntry14.resume prepared.loop effect guarded
  dsimp only [NativeClassCost14.kind] at event paid typedPaid step projection effect guarded
  rw [event, oldEq, itemEq] at paid typedPaid
  rw [oldEq, itemEq] at step projection
  have later := prepared.future.trans (NativeClassLocals14.future effect)
  refine ⟨out, typed, ?_, step, typedPaid, projection, nextLoop, postFence, later, ?_, ?_⟩
  · rw [prepared.run_eq meter cursor oldEq itemEq]
    exact paid
  · rw [effect.nextId, prepared.counter]
  · rw [effect.owner, prepared.counter]

/-- Refusal still observes the allocated operand. At the proposed output
address the registry and bytes remain vacant. No output reservation or
destination-space premise is needed to reach this denial. -/
theorem denied (meter : Meter) (code : ClassCompilation.Program) (cursor owner : Nat)
    (u : ClassToken) (incoming : List WordInterval)
    (loop : Loop cap f s bytes m p kept) (fence : Fence bytes m (p :: kept) mark)
    {old : State} (oldRead : physical bytes m p = some old)
    (itemRoom : Space mark (nextIndex mark) (itemCapacity u incoming))
    (layout : 8 * (old.words.length + incoming.length) < 2^63)
    (short : meter.bytes < MirPaidClassUnion14.peak (.unit u) old incoming) :
    let event := MirPaidClassUnion14.cut cursor (.unit u) old incoming
    let halt : Journal.Halt := ⟨event, .member cursor :: meter.parents⟩
    ∃ (q : Place) (next : Heap) (after : Memory),
      Prepared cap f s mark u incoming bytes m p kept q next after ∧
      run meter cursor cap f s mark u incoming bytes m p kept = ⟨[], .error halt⟩ ∧
      MirPaidClassUnion14.step meter code cursor owner old (.unit u) incoming = ⟨[], .error halt⟩ ∧
      after.atAddress (destination mark u incoming old).header = none ∧
      next (destination mark u incoming old).header = none := by
  obtain ⟨q, next, after, prepared⟩ := prepare_exact loop fence u incoming itemRoom
  obtain ⟨i, _, _, oldEq, itemEq⟩ := prepared.initial oldRead
  have itemCap : (itemState i).capacity =
      ClassUnionBudget.operandCapacity (.unit u) (itemState i).words.length := by
    rw [itemEq]
    rfl
  have physLayout : 8 * (i.leftWords.length + i.rightWords.length) < 2^63 := by
    change 8 * ((oldState i).words.length + (itemState i).words.length) < 2^63
    rw [oldEq, itemEq]
    exact layout
  have physShort : meter.bytes < NativeClassCost14.peak 0 (oldState i) (itemState i) := by
    rw [NativeClassCost14.peak_eq (.unit u) 0 (oldState i) (itemState i) itemCap rfl, oldEq, itemEq]
    exact short
  obtain ⟨nativeStop, paidStop⟩ :=
    NativeClassCost14.denied_exact meter code cursor owner 0 (.unit u) i kept
      (pool := [destination mark u incoming old]) itemCap rfl physLayout physShort
  have event := NativeClassCost14.cut_eq cursor (.unit u) 0 (oldState i) (itemState i) itemCap rfl
  dsimp only [NativeClassCost14.kind] at event nativeStop paidStop
  rw [event, oldEq, itemEq] at nativeStop paidStop
  have vacant := NativeSuffix14.nextIndex_above (itemMark mark u incoming)
  refine ⟨q, next, after, prepared, ?_, paidStop, prepared.fence.memory _ vacant, prepared.fence.bytes _ vacant⟩
  rw [prepared.run_eq meter cursor oldEq itemEq]
  exact nativeStop

end RegexRel.SourceMatch.Trust.NativeClassRequests14
