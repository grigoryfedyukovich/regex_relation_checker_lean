module

public import RegexRel.SourceMatch.Trust.NativeIntervalCall14
public import RegexRel.SourceMatch.Trust.MirIntervalBytes14

/-! The selected range call keeps the typed caller stack through the
store: the interval consumed by the byte pack is the value moved from
the caller's return local. The Box and Vec use the existing ownership
model, with a byte heap for the one-element allocation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.IntervalPack14

open NativeFrame14 (Cell Stack Region fetch setCell)
open MirInterval14 (Value scalarWord)
open MirIntervalBytes14 (Heap layout pack readInterval writeInterval)
open MirBox14 (Box Usize)
open MirNormalization14 (Vector WordInterval)

structure Packed where
  stack : Stack Value
  heap : Heap
  box : Box
  vector : Vector

inductive Outcome where
  | packed (result : Packed) (trace : List Nat)
  | panicked (stack : Stack Value) (trace : List Nat)

/-- The pointer assertions precede the move in the capture. The byte pack
checks the complete byte region and reads the actual payload on transfer. -/
def packReturned (capacity : Nat) (caller : Region) (s : Stack Value)
    (mem : Heap) (b : Box) : Option Packed := do
  if !MirBox14.admissible layout (MirBox14.pointer b) then none else
    let (.interval lo hi,moved) ← fetch capacity caller MirInterval14.copyable s (.move 5)
      | none
    let (after,dead,vec) ← pack mem b ⟨lo,hi⟩
    return ⟨moved,after,dead,vec⟩

/-- The native call's panic propagates without running the continuation. -/
def range (capacity : Nat) (caller callee : Region) (s : Stack Value)
    (mem : Heap) (owner : Nat) (address : Usize) : Option Outcome := do
  let (status,t,trace) ← NativeIntervalCall14.fromInterval capacity caller callee s
  match status with
  | .panicked => return .panicked t trace
  | .returned =>
    return .packed (← packReturned capacity caller t mem (MirBox14.fresh owner address)) trace

structure AllocationReady (mem : Heap) (owner : Nat) (address : Usize) : Prop where
  admitted : MirBox14.admissible layout (MirBox14.pointer (MirBox14.fresh owner address)) = true
  bounded : address.val+8 ≤ 2^64
  uninitialized : MirIntervalBytes14.vacant mem address.val = true

theorem moveReturn_exact {capacity caller callee s lo hi}
    (h : NativeIntervalCall14.Ready capacity caller callee s lo hi) :
    let returned := NativeIntervalCall14.returnState caller callee s lo hi
    fetch capacity caller MirInterval14.copyable returned (.move 5) =
      some (.interval (scalarWord lo) (scalarWord hi),
        setCell returned (caller.base+5) .moved) := by
  have location := NativeFrame14.locate_of_within h.callerBound
    (show 5 < caller.slots by have := h.callerSlots; omega)
  simp [fetch,location,(NativeIntervalCall14.physical_slots h).2.2.2.1,Cell.value]

theorem packFresh_exact {mem owner address} (h : AllocationReady mem owner address)
    (x : WordInterval) :
    pack mem (MirBox14.fresh owner address) x =
      some (writeInterval mem address.val x,MirBox14.dead (MirBox14.fresh owner address),
        MirBorrow14.fresh (owner+1) [x]) := by
  rw [MirIntervalBytes14.pack_refines mem owner address x h.admitted h.bounded h.uninitialized,
    MirCharsetConstruct14.pack_exact layout owner address x h.admitted]
  rfl

theorem range_exact {capacity caller callee s lo hi mem owner address}
    (h : NativeIntervalCall14.Ready capacity caller callee s lo hi)
    (alloc : AllocationReady mem owner address) :
    let returned := NativeIntervalCall14.returnState caller callee s lo hi
    let x := MirCharsetConstruct14.endpoints lo hi
    range capacity caller callee s mem owner address =
      if lo.val ≤ hi.val then
        some (.packed ⟨setCell returned (caller.base+5) .moved,writeInterval mem address.val x,
          MirBox14.dead (MirBox14.fresh owner address),MirBorrow14.fresh (owner+1) [x]⟩ [0,2])
      else some (.panicked (NativeIntervalCall14.panicState caller callee s lo hi) [0,1]) := by
  dsimp only
  by_cases ordered : lo.val ≤ hi.val
  · simp [range,NativeIntervalCall14.fromInterval_exact h,ordered,packReturned,alloc.admitted,
      moveReturn_exact h,MirCharsetConstruct14.endpoints,packFresh_exact alloc]
  · simp [range,NativeIntervalCall14.fromInterval_exact h,ordered]

theorem range_reversed {capacity caller callee s lo hi mem owner address}
    (h : NativeIntervalCall14.Ready capacity caller callee s lo hi)
    (reversed : hi.val < lo.val) :
    range capacity caller callee s mem owner address =
      some (.panicked (NativeIntervalCall14.panicState caller callee s lo hi) [0,1]) ∧
    NativeIntervalCall14.panicState caller callee s lo hi (caller.base+5) = .vacant := by
  exact ⟨by simp [range,NativeIntervalCall14.fromInterval_exact h,Nat.not_le_of_gt reversed],
    (NativeIntervalCall14.physical_slots h).1⟩

theorem range_call_refused {capacity caller callee s mem owner address}
    (failed : NativeIntervalCall14.fromInterval capacity caller callee s = none) :
    range capacity caller callee s mem owner address = none := by simp [range,failed]

theorem range_pack_refused {capacity caller callee s lo hi mem owner address}
    (h : NativeIntervalCall14.Ready capacity caller callee s lo hi)
    (ordered : lo.val ≤ hi.val) (failed : ¬ AllocationReady mem owner address) :
    range capacity caller callee s mem owner address = none := by
  have refused :
      MirBox14.admissible layout (MirBox14.pointer (MirBox14.fresh owner address)) = false ∨
      2^64 < address.val+8 ∨ MirIntervalBytes14.vacant mem address.val = false := by
    by_cases admitted :
      MirBox14.admissible layout (MirBox14.pointer (MirBox14.fresh owner address)) = true
    · by_cases bounded : address.val+8 ≤ 2^64
      · right
        right
        cases vacant : MirIntervalBytes14.vacant mem address.val
        · rfl
        · exact False.elim (failed ⟨admitted,bounded,vacant⟩)
      · exact Or.inr (Or.inl (Nat.lt_of_not_ge bounded))
    · exact Or.inl (Bool.eq_false_iff.mpr admitted)
  rcases refused with failedGuard | oversize | occupied
  · simp [range,NativeIntervalCall14.fromInterval_exact h,ordered,packReturned,failedGuard]
  · have bounds := MirIntervalBytes14.store_bounds_refusal mem (MirBox14.fresh owner address)
      (MirBox14.pointer (MirBox14.fresh owner address)) (MirCharsetConstruct14.endpoints lo hi) oversize
    simp only [MirCharsetConstruct14.endpoints] at bounds
    simp [range,NativeIntervalCall14.fromInterval_exact h,ordered,packReturned,moveReturn_exact h,
      pack,MirBox14.fresh_pointer,bounds]
  · have vacant := MirIntervalBytes14.store_initialized_refusal mem (MirBox14.fresh owner address)
      (MirBox14.pointer (MirBox14.fresh owner address)) (MirCharsetConstruct14.endpoints lo hi) occupied
    simp only [MirCharsetConstruct14.endpoints] at vacant
    simp [range,NativeIntervalCall14.fromInterval_exact h,ordered,packReturned,moveReturn_exact h,
      pack,MirBox14.fresh_pointer,vacant]

/-- The successful result relates the native move, exact eight-byte write,
actual readback and lifetime change of the original allocation owner. -/
theorem range_physical {capacity caller callee s lo hi mem owner address}
    (h : NativeIntervalCall14.Ready capacity caller callee s lo hi)
    (alloc : AllocationReady mem owner address) (ordered : lo.val ≤ hi.val) :
    let x := MirCharsetConstruct14.endpoints lo hi
    let b := MirBox14.fresh owner address
    let returned := NativeIntervalCall14.returnState caller callee s lo hi
    ∃ out, range capacity caller callee s mem owner address = some (.packed out [0,2]) ∧
      returned (caller.base+5) = .initialized (.interval x.lo x.hi) ∧
      out.stack (caller.base+5) = .moved ∧ out.stack (caller.base+6) = .moved ∧
      out.stack (caller.base+7) = .moved ∧ out.stack callee.base = .moved ∧
      (∀ q, q ≠ caller.base+5 → out.stack q = returned q) ∧
      MirIntervalBytes14.store mem b (MirBox14.pointer b) x = some (out.heap,MirBox14.filled b x) ∧
      MirIntervalBytes14.readBytes out.heap address.val 8 = some (MirIntervalBytes14.encode x) ∧
      readInterval out.heap address.val = some x ∧
      MirIntervalBytes14.intoVec out.heap (MirBox14.filled b x) = some (out.box,out.vector) ∧
      out.box.live = false ∧ out.box.epoch = b.epoch+1 ∧
      MirBox14.livePointer out.box (MirBox14.pointer b) = false ∧
      out.vector.owner = owner+1 ∧ out.vector.contents = some [x] ∧
      ∀ q, q < address.val ∨ address.val+8 ≤ q → out.heap q = mem q := by
  dsimp only
  let x := MirCharsetConstruct14.endpoints lo hi
  let b := MirBox14.fresh owner address
  let returned := NativeIntervalCall14.returnState caller callee s lo hi
  obtain ⟨_,_,_,five,six,seven,zero⟩ := NativeIntervalCall14.physical_slots h
  have outside : callee.base ≠ caller.base+5 := by
    intro same
    have inCaller := NativeFrame14.address_contains (r := caller) (k := 5)
      (show 5 < caller.slots by have := h.callerSlots; omega)
    have inCallee : callee.contains callee.base := by
      simpa using NativeFrame14.address_contains (r := callee) (k := 0)
        (show 0 < callee.slots by have := h.calleeSlots; omega)
    exact NativeFrame14.separate_excludes h.separate inCaller (same ▸ inCallee)
  have loaded := MirIntervalBytes14.read_write_interval mem address.val x
  refine ⟨⟨setCell returned (caller.base+5) .moved,writeInterval mem address.val x,
      MirBox14.dead b,MirBorrow14.fresh (owner+1) [x]⟩,
    by simpa [ordered,x,b,returned] using range_exact h alloc,five,?_,?_,?_,?_,?_,?_,?_,loaded,
    ?_,rfl,rfl,rfl,rfl,rfl,?_⟩
  · simp [setCell]
  · simp [setCell,returned,six]
  · simp [setCell,returned,seven]
  · simp [setCell,returned,outside,zero]
  · intro q other
    simp [setCell,other,returned]
  · exact MirIntervalBytes14.store_exact mem owner address x alloc.admitted alloc.bounded alloc.uninitialized
  · simpa only [MirIntervalBytes14.writeInterval,MirIntervalBytes14.interval_size] using
      MirIntervalBytes14.read_written mem address.val (MirIntervalBytes14.encode x)
  · exact MirIntervalBytes14.transfer_exact _ _ x rfl alloc.bounded loaded
  · exact fun q outside => MirIntervalBytes14.interval_noninterference mem address.val q x outside

theorem pinned_range {rows} (image : MirCharsetAdmission14.Image rows)
    {capacity caller callee s lo hi mem owner address}
    (h : NativeIntervalCall14.Ready capacity caller callee s lo hi)
    (alloc : AllocationReady mem owner address) :
    let x := MirCharsetConstruct14.endpoints lo hi
    MirCursorAdmission14.BoundTemplate rows MirCharsetAdmission14.rangeBody ∧
    image.interval.ctor.codeAt rows = image.interval.ctor.program ∧
    image.interval.ctor.blocks.map MirIntervalAdmission14.blockShape = MirIntervalAdmission14.rendered ∧
    image.interval.parent.blocks[1]?.map MirIntervalAdmission14.blockShape =
      some MirIntervalAdmission14.parentShape ∧
    range capacity caller callee s mem owner address =
      if lo.val ≤ hi.val then some (.packed ⟨setCell
        (NativeIntervalCall14.returnState caller callee s lo hi) (caller.base+5) .moved,
        writeInterval mem address.val x,MirBox14.dead (MirBox14.fresh owner address),
        MirBorrow14.fresh (owner+1) [x]⟩ [0,2])
      else some (.panicked (NativeIntervalCall14.panicState caller callee s lo hi) [0,1]) :=
  ⟨image.bound _ (by simp [MirCharsetAdmission14.templates]),image.interval.code_exact.1,
    image.interval.code_exact.2,image.interval.caller_exact.2,range_exact h alloc⟩

end RegexRel.SourceMatch.Trust.IntervalPack14
