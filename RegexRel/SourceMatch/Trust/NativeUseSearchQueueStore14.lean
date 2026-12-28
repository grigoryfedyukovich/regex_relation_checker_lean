module

public import RegexRel.SourceMatch.Trust.NativeUseSearchQueue14
public import RegexRel.SourceMatch.Trust.NativeNormalize14

/-! The selected `VecDeque::pop_front` reads a node word and writes the
updated head and length to the same heap. The deque field offsets and
storage separation are supplied by the caller model. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchQueueStore14

open MirIntervalBytes14 (Heap writeBytes readBytes)
open NativeNormalize14 (disjoint)
open NativeUseSearchQueue14 (Layout Descriptor Legal WordAt At)

def headAddress (l : Layout) : Nat := l.base + l.headOffset
def lenAddress (l : Layout) : Nat := l.base + l.lenOffset

/-- Observed offsets of `VecDeque<usize>` in the pinned x86-64 debug toolchain. -/
def layout64 (base : Nat) : Layout := ⟨base,8,0,16,24⟩

/-- The mutable words are separate from the immutable header fields and
the complete ring reservation, including uninitialized capacity. -/
def Writable (l : Layout) (q : Descriptor) : Prop :=
  headAddress l % 8 = 0 ∧ lenAddress l % 8 = 0 ∧
    headAddress l + 8 ≤ 2^64 ∧ lenAddress l + 8 ≤ 2^64 ∧
    disjoint (headAddress l) 8 (lenAddress l) 8 ∧
    disjoint (headAddress l) 8 (l.base+l.dataOffset) 8 ∧
    disjoint (headAddress l) 8 (l.base+l.capOffset) 8 ∧
    disjoint (lenAddress l) 8 (l.base+l.dataOffset) 8 ∧
    disjoint (lenAddress l) 8 (l.base+l.capOffset) 8 ∧
    disjoint (headAddress l) 8 q.data (8*q.capacity) ∧
    disjoint (lenAddress l) 8 q.data (8*q.capacity)

instance (l : Layout) (q : Descriptor) : Decidable (Writable l q) := by
  unfold Writable
  infer_instance

theorem layout64_writable {base : Nat} {q : Descriptor}
    (aligned : base % 8 = 0) (fits : base+32 ≤ 2^64)
    (separate : disjoint base 32 q.data (8*q.capacity)) :
    Writable (layout64 base) q := by
  unfold Writable headAddress lenAddress layout64 disjoint at *
  dsimp at *
  omega

def Outside (l : Layout) (address : Nat) : Prop :=
  (address < headAddress l ∨ headAddress l+8 ≤ address) ∧
    (address < lenAddress l ∨ lenAddress l+8 ≤ address)

def store (bytes : Heap) (l : Layout) (q : Descriptor) : Heap :=
  writeBytes (writeBytes bytes (headAddress l) (VecHeader14.encodeWord q.head))
    (lenAddress l) (VecHeader14.encodeWord q.len)

theorem store_frame {bytes : Heap} {l : Layout} {q : Descriptor} {address : Nat}
    (apart : Outside l address) : store bytes l q address = bytes address := by
  unfold store
  rw [MirIntervalBytes14.write_noninterference _ _ _ _ (by simpa [VecHeader14.encodeWord] using apart.2)]
  exact MirIntervalBytes14.write_noninterference _ _ _ _ (by simpa [VecHeader14.encodeWord] using apart.1)

theorem word_frame {bytes out : Heap} {address value : Nat}
    (word : WordAt bytes address value)
    (same : ∀ p, address ≤ p → p < address+8 → out p = bytes p) :
    WordAt out address value :=
  ⟨(VecPayload14.read_bytes_congr out bytes address 8 same).trans word.word, word.within⟩

theorem outside_disjoint {l : Layout} {address size p : Nat}
    (head : disjoint (headAddress l) 8 address size)
    (len : disjoint (lenAddress l) 8 address size)
    (lo : address ≤ p) (hi : p < address+size) :
    Outside l p := by
  unfold Outside disjoint at *
  omega

theorem slot_inside {q : Descriptor} (cap : 0 < q.capacity) (i : Nat) :
    q.data ≤ q.position i ∧ q.position i + 8 ≤ q.data+8*q.capacity := by
  have index := Nat.mod_lt (q.head+i) cap
  unfold NativeUseSearchQueue14.Descriptor.position
  omega

structure Popped where
  node : Nat
  queue : Descriptor
  bytes : Heap

def nextHead (q : Descriptor) : Nat :=
  if q.capacity ≤ q.head+1 then q.head+1-q.capacity else q.head+1

theorem nextHead_eq {q : Descriptor} (inside : q.head < q.capacity) :
    nextHead q = q.after.head := by
  unfold nextHead NativeUseSearchQueue14.Descriptor.after
  split
  · have exactEnd : q.head+1 = q.capacity := by omega
    simp [exactEnd]
  · rw [Nat.mod_eq_of_lt (by omega)]

def pop (bytes : Heap) (l : Layout) : Option (Option Popped) := do
  let q ← NativeUseSearchQueue14.read bytes l
  if q.len = 0 then return none
  else
    guard (Writable l q ∧ q.head < q.capacity)
    let next := {q with head := nextHead q, len := q.len-1}
    let out := store bytes l next
    let node ← NativeReceiverBytesLayout14.readWord out (q.data+8*q.head)
    return some ⟨node,next,out⟩

theorem pop_empty {bytes l q} (held : At bytes l q []) :
    pop bytes l = some none := by
  simp [pop,NativeUseSearchQueue14.read_exact held,held.length]

theorem pop_some {bytes l q node pending} (held : At bytes l q (node::pending))
    (space : Writable l q) :
    pop bytes l = some (some ⟨node,q.after,store bytes l q.after⟩) ∧
    At (store bytes l q.after) l q.after pending := by
  obtain ⟨_, legal, length, entries⟩ := NativeUseSearchQueue14.pop_some held
  have occupied : q.len ≠ 0 := by simp [held.length]
  have inside : q.head < q.capacity := held.legal.2.2.2 (Nat.pos_of_ne_zero occupied)
  have cap : 0 < q.capacity := Nat.zero_lt_of_lt inside
  have update : {q with head := nextHead q, len := q.len-1} = q.after := by
    rw [nextHead_eq inside]
    rfl
  have ⟨_,_,_,_,headLen,headData,headCap,lenData,lenCap,headBuffer,lenBuffer⟩ := space
  have newHead : q.after.head < 2^64 := (Nat.mod_lt _ cap).trans held.capacity.within
  have newLen : q.after.len < 2^64 := (Nat.sub_le _ _).trans_lt held.len.within
  have lenWritten : WordAt (store bytes l q.after) (lenAddress l) q.after.len :=
    ⟨MirIntervalBytes14.read_written _ _ _,newLen⟩
  have headWritten : WordAt
      (writeBytes bytes (headAddress l) (VecHeader14.encodeWord q.after.head))
      (headAddress l) q.after.head :=
    ⟨MirIntervalBytes14.read_written _ _ _,newHead⟩
  have front : q.position 0 = q.data+8*q.head := by
    simp [NativeUseSearchQueue14.Descriptor.position,Nat.mod_eq_of_lt inside]
  have ⟨lo,hi⟩ := slot_inside cap 0
  have loaded : WordAt (store bytes l q.after) (q.position 0) node :=
    word_frame (held.entries 0 node rfl)
      (fun _ a b => store_frame (outside_disjoint headBuffer lenBuffer (lo.trans a) (b.trans_le hi)))
  have ran : pop bytes l = some (some ⟨node,q.after,store bytes l q.after⟩) := by
    simp [pop,NativeUseSearchQueue14.read_exact held,occupied,guard,space,inside,update,← front,loaded.loaded]
  refine ⟨ran,⟨?_,?_,?_,lenWritten,legal,length,?_⟩⟩
  · exact word_frame held.data (fun _ lo hi => store_frame (outside_disjoint headData lenData lo hi))
  · exact word_frame held.capacity (fun _ lo hi => store_frame (outside_disjoint headCap lenCap lo hi))
  · apply word_frame headWritten
    intro p lo hi
    apply MirIntervalBytes14.write_noninterference
    change p < lenAddress l ∨ lenAddress l+8 ≤ p
    unfold disjoint at headLen
    omega
  · intro i next found
    have word := entries i next found
    have ⟨lo,hi⟩ := slot_inside (q := q.after) cap i
    exact word_frame word (fun _ a b =>
      store_frame (outside_disjoint headBuffer lenBuffer (lo.trans a) (b.trans_le hi)))

end RegexRel.SourceMatch.Trust.NativeUseSearchQueueStore14
