module

public import RegexRel.SourceMatch.Trust.NativeReceiverBytesLayout14

/-! The deque in the selected search iteration supplies _23 through its
physical front word. The returned descriptor represents the advanced
cursor; the allocator's concrete VecDeque layout is a caller contract. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchQueue14

open MirIntervalBytes14 (Heap readBytes)
open NativeReceiverBytesLayout14 (readWord)

structure Layout where
  base : Nat
  dataOffset : Nat
  capOffset : Nat
  headOffset : Nat
  lenOffset : Nat

structure Descriptor where
  data : Nat
  capacity : Nat
  head : Nat
  len : Nat
  deriving DecidableEq, Repr

def Legal (q : Descriptor) : Prop :=
  q.len ≤ q.capacity ∧ q.data % 8 = 0 ∧ q.data+8*q.capacity ≤ 2^64 ∧
    (q.len > 0 → q.head < q.capacity)

instance (q : Descriptor) : Decidable (Legal q) := by
  unfold Legal
  infer_instance

def read (bytes : Heap) (l : Layout) : Option Descriptor := do
  let data ← readWord bytes (l.base+l.dataOffset)
  let cap ← readWord bytes (l.base+l.capOffset)
  let first ← readWord bytes (l.base+l.headOffset)
  let len ← readWord bytes (l.base+l.lenOffset)
  let q : Descriptor := ⟨data,cap,first,len⟩
  if Legal q then some q else none

def Descriptor.position (q : Descriptor) (i : Nat) : Nat :=
  q.data+8*((q.head+i)%q.capacity)

def Descriptor.after (q : Descriptor) : Descriptor :=
  {q with head := (q.head+1)%q.capacity, len := q.len-1}

def pop (bytes : Heap) (q : Descriptor) : Option (Option (Nat × Descriptor)) := do
  if q.len = 0 then return none
  else
    guard (q.head < q.capacity)
    let first ← readWord bytes (q.position 0)
    return some (first,q.after)

structure WordAt (bytes : Heap) (address value : Nat) : Prop where
  word : readBytes bytes address 8 = some (VecHeader14.encodeWord value)
  within : value < 2^64

theorem WordAt.loaded {bytes address value} (known : WordAt bytes address value) :
    readWord bytes address = some value := by
  simp [readWord,known.word,VecHeader14.word_roundtrip value known.within]

structure At (bytes : Heap) (l : Layout) (q : Descriptor) (pending : List Nat) : Prop where
  data : WordAt bytes (l.base+l.dataOffset) q.data
  capacity : WordAt bytes (l.base+l.capOffset) q.capacity
  head : WordAt bytes (l.base+l.headOffset) q.head
  len : WordAt bytes (l.base+l.lenOffset) q.len
  legal : Legal q
  length : q.len = pending.length
  entries : ∀ i node, pending[i]? = some node → WordAt bytes (q.position i) node

theorem read_exact {bytes l q pending} (held : At bytes l q pending) :
    read bytes l = some q := by
  simpa [read,held.data.loaded,held.capacity.loaded,held.head.loaded,held.len.loaded] using held.legal

theorem pop_empty {bytes l q} (held : At bytes l q []) :
    pop bytes q = some none := by
  simp [pop,held.length]

theorem pop_some {bytes l q node pending} (held : At bytes l q (node::pending)) :
    pop bytes q = some (some (node,q.after)) ∧
      Legal q.after ∧ q.after.len = pending.length ∧
      ∀ i next, pending[i]? = some next → WordAt bytes (q.after.position i) next := by
  have first := (held.entries 0 node rfl).loaded
  have occupied : q.len ≠ 0 := by simp [held.length]
  have before : q.head < q.capacity := held.legal.2.2.2 (Nat.pos_of_ne_zero occupied)
  have cap : 0 < q.capacity := Nat.zero_lt_of_lt before
  refine ⟨by simp [pop,occupied,guard,before,first],?_,by simp [Descriptor.after,held.length],?_⟩
  · exact ⟨(Nat.sub_le _ _).trans held.legal.1,held.legal.2.1,held.legal.2.2.1,
      fun _ => Nat.mod_lt _ cap⟩
  · intro i next found
    have atTail := held.entries (i+1) next found
    have location : q.after.position i = q.position (i+1) := by
      simp [Descriptor.after,Descriptor.position,Nat.mod_add_mod,Nat.add_assoc,Nat.add_comm 1 i]
    rw [location]
    exact atTail

end RegexRel.SourceMatch.Trust.NativeUseSearchQueue14
