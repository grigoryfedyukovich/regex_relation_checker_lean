module

public import RegexRel.SourceMatch.Trust.NativeNormalize14
public import RegexRel.SourceMatch.Trust.NativeUseSearchQueue14

/-! Byte reads and writes used when a native vector service copies an
initialized prefix. The source is fully read before publication of
the destination. Each copied byte retains its source value. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchMemory14

open MirIntervalBytes14 (Byte Heap readBytes writeBytes)
open NativeNormalize14 (disjoint)

def SameBytes (old next : Heap) (base width : Nat) : Prop :=
  ∀ p, base ≤ p → p < base+width → next p = old p

theorem SameBytes.read_bytes {old next : Heap} {base width : Nat}
    (same : SameBytes old next base width) :
    readBytes next base width = readBytes old base width :=
  VecPayload14.read_bytes_congr next old base width same

theorem SameBytes.read_header {old next : Heap} {base : Nat}
    (same : SameBytes old next base 24) :
    VecHeader14.read next base = VecHeader14.read old base := by
  unfold VecHeader14.read
  rw [same.read_bytes]

theorem SameBytes.word {old next : Heap} {base value : Nat}
    (same : SameBytes old next base 8) (word : NativeUseSearchQueue14.WordAt old base value) :
    NativeUseSearchQueue14.WordAt next base value :=
  ⟨same.read_bytes.trans word.word,word.within⟩

theorem SameBytes.part {old next : Heap} {base width field size : Nat}
    (same : SameBytes old next base width) (lower : base ≤ field) (upper : field+size ≤ base+width) :
    SameBytes old next field size :=
  fun p lo hi => same p (lower.trans lo) (hi.trans_le upper)

theorem SameBytes.trans {old middle next : Heap} {base width : Nat}
    (first : SameBytes old middle base width) (second : SameBytes middle next base width) :
    SameBytes old next base width :=
  fun p lo hi => (second p lo hi).trans (first p lo hi)

theorem read_split (bytes : Heap) (address n m : Nat) :
    readBytes bytes address (n+m) = (do
      let front ← readBytes bytes address n
      let suffix ← readBytes bytes (address+n) m
      return front++suffix) := by
  induction n generalizing address with
  | zero => simp [readBytes,Bind.bind,Pure.pure]
  | succ n ih =>
    rw [show n+1+m = n+m+1 by omega,MirIntervalBytes14.readBytes,ih,MirIntervalBytes14.readBytes]
    cases bytes address <;>
      simp [Bind.bind,Pure.pure,Option.bind_assoc,List.cons_append,Nat.add_left_comm,Nat.add_comm]

theorem write_split (bytes : Heap) (address : Nat) (a b : List Byte) :
    writeBytes bytes address (a++b) = writeBytes (writeBytes bytes address a) (address+a.length) b := by
  induction a generalizing bytes address with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,MirIntervalBytes14.writeBytes,MirIntervalBytes14.writeBytes,ih]
    simp [Nat.add_assoc,Nat.add_comm]

theorem read_length {bytes : Heap} {address size : Nat} {value : List Byte}
    (loaded : readBytes bytes address size = some value) : value.length = size := by
  induction size generalizing address value with
  | zero =>
    have eq : value = [] := (Option.some.inj loaded).symm
    simp [eq]
  | succ n ih =>
    cases first : bytes address with
    | none => simp [readBytes,first] at loaded
    | some b =>
      cases rest : readBytes bytes (address+1) n with
      | none => simp [readBytes,first,rest] at loaded
      | some xs =>
        have eq : b :: xs = value := by simpa [readBytes,first,rest] using loaded
        simp [← eq,ih rest]

theorem read_byte {bytes : Heap} {address size : Nat} {value : List Byte}
    (loaded : readBytes bytes address size = some value) (i : Nat) (inside : i < size) :
    bytes (address+i) = value[i]? := by
  induction size generalizing address value i with
  | zero => omega
  | succ n ih =>
    cases first : bytes address with
    | none => simp [readBytes,first] at loaded
    | some b =>
      cases rest : readBytes bytes (address+1) n with
      | none => simp [readBytes,first,rest] at loaded
      | some xs =>
        have eq : b :: xs = value := by simpa [readBytes,first,rest] using loaded
        subst value
        cases i with
        | zero => simpa using first
        | succ i =>
          have within : i < n := by omega
          simpa [Nat.add_left_comm,Nat.add_assoc,Nat.add_comm] using ih rest i within

theorem write_byte {bytes : Heap} {address : Nat} {value : List Byte}
    (i : Nat) (inside : i < value.length) :
    writeBytes bytes address value (address+i) = value[i]? :=
  read_byte (MirIntervalBytes14.read_written bytes address value) i inside

theorem write_frame {bytes : Heap} {address base width : Nat} {value : List Byte}
    (apart : disjoint address value.length base width) :
    SameBytes bytes (writeBytes bytes address value) base width := by
  intro p lo hi
  apply MirIntervalBytes14.write_noninterference
  unfold disjoint at apart
  omega

/-- A successful read determines the complete copied range, including
    the last byte. Source and destination can overlap. -/
theorem copied_byte {src dst : Heap} {srcBase dstBase size i : Nat} {data : List Byte}
    (loaded : readBytes src srcBase size = some data) (inside : i < size) :
    writeBytes dst dstBase data (dstBase+i) = src (srcBase+i) := by
  rw [write_byte i (by rwa [read_length loaded]),read_byte loaded i inside]

theorem copied_read {src dst : Heap} {srcBase dstBase size off width : Nat} {data : List Byte}
    (loaded : readBytes src srcBase size = some data) (inside : off+width ≤ size) :
    readBytes (writeBytes dst dstBase data) (dstBase+off) width = readBytes src (srcBase+off) width := by
  let unshifted : Heap := fun p => src (srcBase+p)
  let shifted : Heap := fun p => writeBytes dst dstBase data (dstBase+p)
  have same : SameBytes unshifted shifted off width := fun p _ hi => copied_byte loaded (hi.trans_le inside)
  have translate (h : Heap) (base p n : Nat) :
      readBytes (fun j => h (base+j)) p n = readBytes h (base+p) n := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => simp [readBytes,ih,Nat.add_assoc]
  have read := same.read_bytes
  simpa only [unshifted,shifted,translate] using read

/-- Snapshot relocation copies initialized bytes and holes. Rust vector
     publication can move records whose padding or unused fields have no
     value. -/
def relocate (src dst : Heap) (old new width : Nat) : Heap :=
  fun p => if new ≤ p ∧ p < new+width then src (old+(p-new)) else dst p

def Copied (src dst : Heap) (old new width : Nat) : Prop :=
  ∀ i, i < width → dst (new+i) = src (old+i)

theorem relocate_exact (src dst : Heap) (old new width : Nat) :
    Copied src (relocate src dst old new width) old new width := by
  intro i inside
  have within : new ≤ new+i ∧ new+i < new+width := by omega
  simp [relocate,within]

theorem relocate_outside {src dst : Heap} {old new width p : Nat}
    (outside : p < new ∨ new+width ≤ p) :
    relocate src dst old new width p = dst p := by
  simp [relocate,show ¬(new ≤ p ∧ p < new+width) by omega]

theorem Copied.read_bytes {src dst : Heap} {old new size offset width : Nat}
    (copied : Copied src dst old new size) (inside : offset+width ≤ size) :
    readBytes dst (new+offset) width = readBytes src (old+offset) width := by
  induction width generalizing offset with
  | zero => rfl
  | succ n ih =>
    have first := copied offset (by omega)
    have tail := ih (offset := offset+1) (by omega)
    simpa [readBytes,Nat.add_assoc,first,tail]

def clear (bytes : Heap) (base width : Nat) : Heap :=
  fun p => if base ≤ p ∧ p < base+width then none else bytes p

theorem clear_outside {bytes : Heap} {base width p : Nat}
    (outside : p < base ∨ base+width ≤ p) :
    clear bytes base width p = bytes p := by
  simp [clear,show ¬(base ≤ p ∧ p < base+width) by omega]

theorem clear_inside {bytes : Heap} {base width p : Nat}
    (inside : base ≤ p ∧ p < base+width) : clear bytes base width p = none := by
  simp [clear,inside]

end RegexRel.SourceMatch.Trust.NativeUseSearchMemory14
