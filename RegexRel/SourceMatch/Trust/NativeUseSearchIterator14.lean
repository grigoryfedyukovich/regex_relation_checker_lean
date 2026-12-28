module

public import RegexRel.SourceMatch.Trust.NativeUseSearchSupply14
public import RegexRel.SourceMatch.Trust.NativeUseSearchMemory14

/-! The reached `IntoIter<char>::next` compares its current and end
pointers, advances the current pointer by four bytes, and returns the
scalar at the old pointer. The exhausted path leaves both pointers
and the bytes at the end untouched. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchIterator14

open MirIntervalBytes14 (Heap readBytes writeBytes encode32)
open NativeDomainOwners14 (State)
open NativeNormalize14 (disjoint)
open NativeUseSearchMemory14 (SameBytes)
open NativeUseSearchQueue14 (WordAt)
open NativeUseSearchSupply14 (LettersAt scalar scalar_exact)
open VecHeader14 (encodeWord)

def currentAddress (base : Nat) : Nat := base+8

def endAddress (base : Nat) : Nat := base+24

def Outside (base address : Nat) : Prop :=
  address < currentAddress base ∨ currentAddress base+8 ≤ address

def update (s : State) (base next : Nat) : State :=
  ⟨writeBytes s.bytes (currentAddress base) (encodeWord next),s.owners⟩

theorem update_frame {s : State} {base next p : Nat} (outside : Outside base p) :
    (update s base next).bytes p = s.bytes p :=
  MirIntervalBytes14.write_noninterference _ _ _ _ outside

structure Yield where
  state : State
  letter : Scalar
  source : Nat

def next (s : State) (base : Nat) : Option (Option Yield) := do
  let current ← NativeReceiverBytesLayout14.readWord s.bytes (currentAddress base)
  let stop ← NativeReceiverBytesLayout14.readWord s.bytes (endAddress base)
  if current = stop then return none
  else
    guard (current % 4 = 0 ∧ current+4 ≤ stop ∧ disjoint (currentAddress base) 8 current (stop-current))
    let next := update s base (current+4)
    let letter ← scalar next.bytes current
    return some ⟨next,letter,current⟩

structure At (s : State) (base : Nat) (letters : List Scalar) : Prop where
  remaining : ∃ current stop,
    WordAt s.bytes (currentAddress base) current ∧ WordAt s.bytes (endAddress base) stop ∧
    stop = current+4*letters.length ∧ current % 4 = 0 ∧
    disjoint (currentAddress base) 8 current (4*letters.length) ∧
    ∀ i c, letters[i]? = some c →
      readBytes s.bytes (current+4*i) 4 = some (encode32 (MirInterval14.scalarWord c))

def ByteAt (s : State) (base p : Nat) : Prop :=
  (currentAddress base ≤ p ∧ p < currentAddress base+8) ∨
    (endAddress base ≤ p ∧ p < endAddress base+8) ∨
    ∃ current stop, WordAt s.bytes (currentAddress base) current ∧
      WordAt s.bytes (endAddress base) stop ∧ current ≤ p ∧ p < stop

theorem frame {s t : State} {base : Nat} {letters : List Scalar} (held : At s base letters)
    (same : ∀ p, ByteAt s base p → t.bytes p = s.bytes p) : At t base letters := by
  obtain ⟨current,stop,ptr,limit,size,aligned,apart,items⟩ := held.remaining
  have currentSame : SameBytes s.bytes t.bytes (currentAddress base) 8 :=
    fun p lo hi => same p (Or.inl ⟨lo,hi⟩)
  have endSame : SameBytes s.bytes t.bytes (endAddress base) 8 :=
    fun p lo hi => same p (Or.inr (Or.inl ⟨lo,hi⟩))
  refine ⟨⟨current,stop,currentSame.word ptr,endSame.word limit,size,aligned,apart,?_⟩⟩
  intro i c selected
  have inside := (List.getElem?_eq_some_iff.mp selected).1
  have scalarSame : SameBytes s.bytes t.bytes (current+4*i) 4 := by
    intro p lo hi
    exact same p (Or.inr (Or.inr ⟨current,stop,ptr,limit,by omega,by omega⟩))
  exact scalarSame.read_bytes.trans (items i c selected)

theorem next_empty {s : State} {base : Nat} (held : At s base []) :
    next s base = some none := by
  obtain ⟨current,stop,ptr,limit,size,_,_,_⟩ := held.remaining
  have same : stop = current := by simpa using size
  simp [next,ptr.loaded,limit.loaded,same]

theorem next_some {s : State} {base : Nat} {letter : Scalar} {tail : List Scalar}
    (held : At s base (letter::tail)) :
    ∃ out, next s base = some (some out) ∧ out.letter = letter ∧
      At out.state base tail ∧ out.state.owners = s.owners ∧
      (∀ p, Outside base p → out.state.bytes p = s.bytes p) := by
  obtain ⟨current,stop,ptr,limit,size,aligned,apart,items⟩ := held.remaining
  have advance : current+4 ≤ stop := by simp at size; omega
  have distinct : current ≠ stop := by omega
  have span : stop-current = 4*(letter::tail).length := by omega
  let out := update s base (current+4)
  have frame (p : Nat) (lo : current ≤ p) (hi : p < stop) : out.bytes p = s.bytes p := by
    apply update_frame
    unfold Outside disjoint at *
    omega
  have currentRead : readBytes out.bytes current 4 = some (encode32 (MirInterval14.scalarWord letter)) := by
    have same : SameBytes s.bytes out.bytes current 4 := fun p lo hi => frame p lo (hi.trans_le advance)
    exact same.read_bytes.trans (by simpa using items 0 letter rfl)
  have consumed : next s base = some (some ⟨out,letter,current⟩) := by
    have ready : disjoint (currentAddress base) 8 current (stop-current) := span.symm ▸ apart
    simp [next,ptr.loaded,limit.loaded,distinct,guard,aligned,advance,ready,out,
      scalar_exact (show readBytes (update s base (current+4)).bytes current 4 = _ from currentRead)]
  have nextWord : WordAt out.bytes (currentAddress base) (current+4) :=
    ⟨MirIntervalBytes14.read_written _ _ _,advance.trans_lt limit.within⟩
  have endFrame : SameBytes s.bytes out.bytes (endAddress base) 8 := by
    intro p lo _
    apply update_frame
    unfold Outside currentAddress endAddress at *
    omega
  have restSize : stop = current+4+4*tail.length := by simp at size; omega
  have restAligned : (current+4)%4 = 0 := by omega
  have restApart : disjoint (currentAddress base) 8 (current+4) (4*tail.length) := by
    unfold disjoint at *
    simp at apart
    omega
  refine ⟨_,consumed,rfl,⟨⟨current+4,stop,nextWord,endFrame.word limit,
    restSize,restAligned,restApart,?_⟩⟩,rfl,fun _ away => update_frame away⟩
  intro i c selected
  have index : i < tail.length := (List.getElem?_eq_some_iff.mp selected).1
  have same : SameBytes s.bytes out.bytes (current+4+4*i) 4 :=
    fun p lo hi => frame p (by omega) (by omega)
  have before : readBytes s.bytes (current+4+4*i) 4 =
      some (encode32 (MirInterval14.scalarWord c)) := by
    simpa [show current+4*(i+1) = current+4+4*i by omega] using items (i+1) c selected
  exact same.read_bytes.trans before

def descriptor (data capacity length : Nat) : List MirIntervalBytes14.Byte :=
  encodeWord data ++ encodeWord data ++ encodeWord capacity ++ encodeWord (data+4*length)

def Space (base data capacity length : Nat) : Prop :=
  base % 8 = 0 ∧ base+32 ≤ 2^64 ∧ data+4*length < 2^64 ∧
    disjoint base 32 data (4*capacity)

instance (base data capacity length : Nat) : Decidable (Space base data capacity length) := by
  unfold Space disjoint
  infer_instance

def enter (s : State) (vec base : Nat) : Option State := do
  let h ← VecHeader14.read s.bytes vec
  guard (Space base h.data h.capacity h.len)
  return ⟨writeBytes s.bytes base (descriptor h.data h.capacity h.len),s.owners⟩

theorem enter_exact {s : State} {vec base : Nat} {letters : List Scalar} {h : VecHeader14.Header}
    (held : LettersAt s vec letters) (loaded : VecHeader14.read s.bytes vec = some h)
    (room : Space base h.data h.capacity h.len) :
    ∃ out, enter s vec base = some out ∧ At out base letters ∧ out.owners = s.owners ∧
      ∀ p, p < base ∨ base+32 ≤ p → out.bytes p = s.bytes p := by
  obtain ⟨v,readV,size,items⟩ := held.image
  cases Option.some.inj (loaded.symm.trans readV)
  obtain ⟨_,_,_,legal⟩ := VecHeader14.read_valid _ _ _ loaded
  let capWord := writeBytes s.bytes base (encodeWord h.data)
  let ptrWord := writeBytes capWord (currentAddress base) (encodeWord h.data)
  let capacityWord := writeBytes ptrWord (base+16) (encodeWord h.capacity)
  let endWord := writeBytes capacityWord (endAddress base) (encodeWord (h.data+4*h.len))
  let out : State := ⟨endWord,s.owners⟩
  have written : writeBytes s.bytes base (descriptor h.data h.capacity h.len) = endWord := by
    rw [descriptor,NativeUseSearchMemory14.write_split,NativeUseSearchMemory14.write_split,
      NativeUseSearchMemory14.write_split]
    rfl
  have frame (p : Nat) (outside : p < base ∨ base+32 ≤ p) : out.bytes p = s.bytes p := by
    change endWord p = s.bytes p
    rw [← written]
    exact MirIntervalBytes14.write_noninterference _ _ _ _ (by simpa [descriptor,encodeWord] using outside)
  have currentSeen : WordAt out.bytes (currentAddress base) h.data := by
    have before : WordAt ptrWord (currentAddress base) h.data :=
      ⟨MirIntervalBytes14.read_written _ _ _,legal.2.2.2.2.1⟩
    have same : SameBytes ptrWord out.bytes (currentAddress base) 8 := by
      intro p _ hi
      change endWord p = ptrWord p
      unfold endWord capacityWord
      rw [MirIntervalBytes14.write_noninterference _ _ _ _ (Or.inl (by
        unfold currentAddress endAddress at *; omega))]
      exact MirIntervalBytes14.write_noninterference _ _ _ _ (Or.inl (by
        unfold currentAddress at *; omega))
    exact same.word before
  have finalSeen : WordAt out.bytes (endAddress base) (h.data+4*h.len) :=
    ⟨MirIntervalBytes14.read_written _ _ _,room.2.2.1⟩
  have apart : disjoint (currentAddress base) 8 h.data (4*letters.length) := by
    have reserved := room.2.2.2
    have fit := legal.1
    unfold disjoint currentAddress at *
    omega
  refine ⟨out,by simp [enter,loaded,room,guard,written,out],
    ⟨⟨h.data,h.data+4*h.len,currentSeen,finalSeen,by rw [size],legal.2.2.1,apart,?_⟩⟩,rfl,frame⟩
  intro i c selected
  have index := (List.getElem?_eq_some_iff.mp selected).1
  have same : SameBytes s.bytes out.bytes (h.data+4*i) 4 := by
    intro p lo hi
    apply frame
    have reserved := room.2.2.2
    have fit := legal.1
    unfold disjoint at reserved
    omega
  exact same.read_bytes.trans (items i c selected)

end RegexRel.SourceMatch.Trust.NativeUseSearchIterator14
