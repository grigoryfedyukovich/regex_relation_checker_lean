module

public import RegexRel.SourceMatch.Trust.MirCharsetAdmission14

/-! A concrete byte-level representation for the selected Interval
payload, separate from the logical allocation proof. The pinned
little-endian layout contract is two adjacent u32 fields (offsets 0,4,
size 8, alignment 4). A byte-addressed heap initializes exactly those
eight bytes, checks owner and pointer guards, reads back the actual
words and transfers the payload without changing unrelated bytes.
The relation is conditional on layout/allocated-region validity;
it does not assert that arbitrary native allocations implement it. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirIntervalBytes14

open MirInterval14 (U32)
open MirNormalization14 (WordInterval Vector)
open MirBox14 (Usize Layout Box Pointer)

abbrev Byte := Fin 256
abbrev Heap := Nat → Option Byte

def byteAt (w : U32) (i : Nat) : Byte :=
  ⟨(w.val / 256^i) % 256,Nat.mod_lt _ (by decide)⟩

def encode32 (w : U32) : List Byte :=
  [byteAt w 0,byteAt w 1,byteAt w 2,byteAt w 3]

def decode32 : List Byte → Option U32
  | [a,b,c,d] =>
    let n := a.val + 256*b.val + 65536*c.val + 16777216*d.val
    some ⟨n,by
      have ha := a.isLt; have hb := b.isLt
      have hc := c.isLt; have hd := d.isLt
      change a.val + 256*b.val + 65536*c.val + 16777216*d.val < 4294967296
      omega⟩
  | _ => none

theorem word_roundtrip (w : U32) : decode32 (encode32 w) = some w := by
  cases w with
  | mk w bound =>
    simp only [decode32,encode32,byteAt,Option.some.injEq,Fin.mk.injEq]
    simp only [Nat.pow_zero,Nat.pow_one,Nat.div_one]
    change w % 256 + 256 * (w / 256 % 256) + 65536 * (w / 65536 % 256) +
      16777216 * (w / 16777216 % 256) = w
    change w < 4294967296 at bound
    omega

theorem word_size (w : U32) : (encode32 w).length = 4 := rfl

def encode (x : WordInterval) : List Byte := encode32 x.lo ++ encode32 x.hi

def decode (bs : List Byte) : Option WordInterval := do
  if bs.length != 8 then none else
    let lo ← decode32 (bs.take 4)
    let hi ← decode32 (bs.drop 4)
    return ⟨lo,hi⟩

theorem interval_size (x : WordInterval) : (encode x).length = 8 := rfl

theorem interval_roundtrip (x : WordInterval) : decode (encode x) = some x := by
  cases x with
  | mk lo hi =>
    have l := word_roundtrip lo
    have h := word_roundtrip hi
    simp only [encode,decode,OfNat.ofNat]
    change (decode32 (encode32 lo)).bind (fun a =>
      (decode32 (encode32 hi)).bind (fun b => some (⟨a,b⟩ : WordInterval))) = _
    rw [l,h]
    rfl

def putByte (mem : Heap) (p : Nat) (b : Byte) : Heap :=
  fun q => if q = p then some b else mem q

def writeBytes (mem : Heap) (p : Nat) : List Byte → Heap
  | [] => mem
  | b::bs => writeBytes (putByte mem p b) (p+1) bs

def readBytes (mem : Heap) (p : Nat) : Nat → Option (List Byte)
  | 0 => some []
  | n+1 => do
    let b ← mem p
    let bs ← readBytes mem (p+1) n
    return b::bs

theorem write_noninterference (mem : Heap) (p q : Nat) (bs : List Byte)
    (outside : q < p ∨ p+bs.length ≤ q) :
    writeBytes mem p bs q = mem q := by
  induction bs generalizing mem p with
  | nil => rfl
  | cons b bs ih =>
    have outsideTail : q < p+1 ∨ p+1+bs.length ≤ q := by
      simp only [List.length_cons] at outside
      omega
    have neq : q ≠ p := by
      simp only [List.length_cons] at outside
      omega
    rw [writeBytes,ih (putByte mem p b) (p+1) outsideTail]
    simp [putByte,neq]

theorem read_written (mem : Heap) (p : Nat) (bs : List Byte) :
    readBytes (writeBytes mem p bs) p bs.length = some bs := by
  induction bs generalizing mem p with
  | nil => rfl
  | cons b bs ih =>
    have head : writeBytes (putByte mem p b) (p+1) bs p = some b := by
      rw [write_noninterference _ _ _ _ (Or.inl (by omega))]
      simp [putByte]
    have tail := ih (putByte mem p b) (p+1)
    simp [writeBytes,readBytes,head,tail]

def readInterval (mem : Heap) (p : Nat) : Option WordInterval :=
  (readBytes mem p 8).bind decode

def writeInterval (mem : Heap) (p : Nat) (x : WordInterval) : Heap :=
  writeBytes mem p (encode x)

theorem read_write_interval (mem : Heap) (p : Nat) (x : WordInterval) :
    readInterval (writeInterval mem p x) p = some x := by
  unfold readInterval writeInterval
  have h := read_written mem p (encode x)
  rw [interval_size] at h
  rw [h]
  exact interval_roundtrip x

theorem interval_noninterference (mem : Heap) (p q : Nat) (x : WordInterval)
    (outside : q < p ∨ p+8 ≤ q) :
    writeInterval mem p x q = mem q := by
  apply write_noninterference
  simpa [interval_size] using outside

def layout : Layout := ⟨4,8⟩

def fits (p : Pointer) : Bool := decide (p.address.val + 8 ≤ 2^64)

def vacant (mem : Heap) (p : Nat) : Bool :=
  (List.range 8).all fun i => (mem (p+i)).isNone

theorem vacant_iff (mem : Heap) (p : Nat) :
    vacant mem p = true ↔ ∀ i, i < 8 → mem (p+i) = none := by
  simp [vacant,List.all_eq_true]

/-- The logical guard is necessary but not sufficient for a byte write:
the complete region must fit the native word and be uninitialized. -/
def store (mem : Heap) (b : Box) (p : Pointer) (x : WordInterval) :
    Option (Heap × Box) := do
  if !fits p || !vacant mem p.address.val then none else
    let filled ← MirBox14.storeItem layout b p x
    return (writeInterval mem p.address.val x,filled)

theorem store_exact (mem : Heap) (owner : Nat) (address : Usize) (x : WordInterval)
    (admitted : MirBox14.admissible layout (MirBox14.pointer (MirBox14.fresh owner address)) = true)
    (bounded : address.val+8 ≤ 2^64) (uninitialized : vacant mem address.val = true) :
    store mem (MirBox14.fresh owner address) (MirBox14.pointer (MirBox14.fresh owner address)) x =
      some (writeInterval mem address.val x,MirBox14.filled (MirBox14.fresh owner address) x) := by
  have h := MirBox14.initialized_exact layout owner address x admitted
  simp [MirBox14.pointer,MirBox14.fresh] at h
  have hb : address.val ≤ 18446744073709551608 := by omega
  simp [store,fits,MirBox14.pointer,MirBox14.fresh,hb,uninitialized,h]

theorem store_bounds_refusal (mem : Heap) (b : Box) (p : Pointer) (x : WordInterval)
    (oversize : 2^64 < p.address.val+8) : store mem b p x = none := by
  have hb : ¬p.address.val ≤ 18446744073709551608 := by omega
  simp [store,fits,hb]

theorem store_initialized_refusal (mem : Heap) (b : Box) (p : Pointer) (x : WordInterval)
    (initialized : vacant mem p.address.val = false) : store mem b p x = none := by
  simp [store,initialized]

theorem store_provenance (mem after : Heap) (b out : Box) (p : Pointer) (x : WordInterval)
    (stored : store mem b p x = some (after,out)) :
    MirBox14.storeItem layout b p x = some out ∧
    fits p = true ∧ vacant mem p.address.val = true ∧
    readInterval after p.address.val = some x ∧
    ∀ q, q < p.address.val ∨ p.address.val+8 ≤ q → after q = mem q := by
  unfold store at stored
  split at stored
  · contradiction
  · rename_i ok
    simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at ok
    obtain ⟨filled,ran,done⟩ := Option.bind_eq_some_iff.mp stored
    simp at done
    rcases done with ⟨rfl,rfl⟩
    exact ⟨ran,by simpa using ok.1,by simpa using ok.2,read_write_interval _ _ _,fun q h => interval_noninterference _ _ _ _ h⟩

/-- Transfer the representation by reading actual initialized bytes.
The bytes stay in the allocation; the old Box is dead and the vector
owner receives the interval loaded from those bytes. Vec metadata and
native allocation ownership are separate contracts. -/
def intoVec (mem : Heap) (b : Box) : Option (Box × Vector) := do
  if !b.live || !(fits (MirBox14.pointer b)) then none else
    let x ← readInterval mem b.address.val
    return (MirBox14.dead b,MirBorrow14.fresh (b.owner+1) [x])

theorem transfer_exact (mem : Heap) (b : Box) (x : WordInterval)
    (live : b.live = true) (bounded : b.address.val+8 ≤ 2^64)
    (loaded : readInterval mem b.address.val = some x) :
    intoVec mem b = some (MirBox14.dead b,MirBorrow14.fresh (b.owner+1) [x]) := by
  have hb : b.address.val ≤ 18446744073709551608 := by omega
  simp [intoVec,live,fits,MirBox14.pointer,hb,loaded]

theorem transfer_refines (mem : Heap) (b : Box) (x : WordInterval)
    (live : b.live = true) (bounded : b.address.val+8 ≤ 2^64)
    (logical : b.payload = some x) (physical : readInterval mem b.address.val = some x) :
    intoVec mem b = MirBox14.intoVec b := by
  rw [transfer_exact mem b x live bounded physical]
  simp [MirBox14.intoVec,live,logical]

theorem transfer_old_pointer_dead (mem : Heap) (b : Box) (out : Box) (vec : Vector)
    (done : intoVec mem b = some (out,vec)) :
    ∀ p, MirBox14.livePointer out p = false := by
  unfold intoVec at done
  split at done
  · contradiction
  · obtain ⟨x,_,eq⟩ := Option.bind_eq_some_iff.mp done
    simp at eq
    rcases eq with ⟨rfl,rfl⟩
    exact MirBox14.converted_pointer_stale b

/-- End-to-end initialization and logical owner transfer for the
selected one-element Box under concrete byte-region validity. -/
theorem initialize_transfer (mem : Heap) (owner : Nat) (address : Usize) (x : WordInterval)
    (admitted : MirBox14.admissible layout (MirBox14.pointer (MirBox14.fresh owner address)) = true)
    (bounded : address.val+8 ≤ 2^64) (uninitialized : vacant mem address.val = true) :
    let b := MirBox14.fresh owner address
    let h := writeInterval mem address.val x
    let out := MirBox14.filled b x
    store mem b (MirBox14.pointer b) x = some (h,out) ∧
    readInterval h address.val = some x ∧
    intoVec h out = MirBox14.intoVec out ∧
    intoVec h out = some (MirBox14.dead out,MirBorrow14.fresh (owner+1) [x]) ∧
    ∀ q, q < address.val ∨ address.val+8 ≤ q → h q = mem q := by
  dsimp only
  have physical := read_write_interval mem address.val x
  exact ⟨store_exact mem owner address x admitted bounded uninitialized,physical,
    transfer_refines _ _ x rfl bounded rfl physical,
    transfer_exact _ _ x rfl bounded physical,
    fun q outside => interval_noninterference _ _ _ _ outside⟩

/-- Byte-aware replacement for the selected Box pack. The returned
logical vector is constructed from the bytes read from the allocation. -/
def pack (mem : Heap) (b : Box) (x : WordInterval) : Option (Heap × Box × Vector) := do
  let ptr ← MirBox14.exposePointer b
  let (h,filled) ← store mem b ptr x
  let (dead,vec) ← intoVec h filled
  return (h,dead,vec)

theorem pack_refines (mem : Heap) (owner : Nat) (address : Usize) (x : WordInterval)
    (admitted : MirBox14.admissible layout (MirBox14.pointer (MirBox14.fresh owner address)) = true)
    (bounded : address.val+8 ≤ 2^64) (uninitialized : vacant mem address.val = true) :
    pack mem (MirBox14.fresh owner address) x =
      (MirCharsetConstruct14.pack layout (MirBox14.fresh owner address) x).map
        (fun (dead,vec) => (writeInterval mem address.val x,dead,vec)) := by
  rw [MirCharsetConstruct14.pack_exact layout owner address x admitted]
  unfold pack
  rw [MirBox14.fresh_pointer]
  change (store mem (MirBox14.fresh owner address) (MirBox14.pointer (MirBox14.fresh owner address)) x).bind
    (fun (h,b) => (intoVec h b).bind (fun (dead,vec) => some (h,dead,vec))) = _
  rw [store_exact mem owner address x admitted bounded uninitialized]
  change (intoVec (writeInterval mem address.val x) (MirBox14.filled (MirBox14.fresh owner address) x)).bind
    (fun (dead,vec) => some (writeInterval mem address.val x,dead,vec)) = _
  rw [transfer_exact _ _ x rfl bounded (read_write_interval mem address.val x)]
  rfl

def rangePack (mem : Heap) (owner : Nat) (address : Usize) (lo hi : Scalar) : Option (Heap × Box × Vector) := do
  let f ← MirInterval14.fromCall (MirInterval14.charEntry lo hi)
  let (.interval a z,_) ← MirFrame14.fetch MirInterval14.copyable f (.move 5) | none
  pack mem (MirBox14.fresh owner address) ⟨a,z⟩

theorem rangePack_exact (mem : Heap) (owner : Nat) (address : Usize) (lo hi : Scalar)
    (admitted : MirBox14.admissible layout (MirBox14.pointer (MirBox14.fresh owner address)) = true)
    (bounded : address.val+8 ≤ 2^64) (uninitialized : vacant mem address.val = true) :
    rangePack mem owner address lo hi =
      if lo.val ≤ hi.val then
        some (writeInterval mem address.val (MirCharsetConstruct14.endpoints lo hi),
          MirBox14.dead (MirBox14.fresh owner address),
          MirBorrow14.fresh (owner+1) [MirCharsetConstruct14.endpoints lo hi])
      else none := by
  unfold rangePack
  rw [MirInterval14.child_call_exact lo hi]
  by_cases ordered : lo.val ≤ hi.val
  · rw [ite_eq_left ordered,ite_eq_left ordered]
    change (do
      let (.interval a z,_) ← MirFrame14.fetch MirInterval14.copyable (MirInterval14.callFrame lo hi) (.move 5) | none
      pack mem (MirBox14.fresh owner address) ⟨a,z⟩) = _
    rw [MirCharsetConstruct14.actual_returned_interval]
    change pack mem (MirBox14.fresh owner address) (MirCharsetConstruct14.endpoints lo hi) = _
    rw [pack_refines mem owner address _ admitted bounded uninitialized,
      MirCharsetConstruct14.pack_exact layout owner address _ admitted]
    rfl
  · simp [ordered]

theorem captured_range_initialization (im : MirCharsetAdmission14.Image rows)
    (mem : Heap) (owner : Nat) (address : Usize) (lo hi : Scalar)
    (admitted : MirBox14.admissible layout (MirBox14.pointer (MirBox14.fresh owner address)) = true)
    (bounded : address.val+8 ≤ 2^64) (uninitialized : vacant mem address.val = true)
    (ordered : lo.val ≤ hi.val) :
    MirCursorAdmission14.BoundTemplate rows MirCharsetAdmission14.rangeBody ∧
    ∃ h b v, rangePack mem owner address lo hi = some (h,b,v) ∧
      readInterval h address.val = some (MirCharsetConstruct14.endpoints lo hi) ∧
      b.live = false ∧ v.contents = some [MirCharsetConstruct14.endpoints lo hi] ∧
      ∀ q, q < address.val ∨ address.val+8 ≤ q → h q = mem q := by
  refine ⟨im.bound _ (by simp [MirCharsetAdmission14.templates]),
    writeInterval mem address.val (MirCharsetConstruct14.endpoints lo hi),
    MirBox14.dead (MirBox14.fresh owner address),
    MirBorrow14.fresh (owner+1) [MirCharsetConstruct14.endpoints lo hi],?_,?_,rfl,rfl,?_⟩
  · rw [rangePack_exact mem owner address lo hi admitted bounded uninitialized,ite_eq_left ordered]
  · exact read_write_interval _ _ _
  · exact fun q outside => interval_noninterference _ _ _ _ outside

def singletonPack (mem : Heap) (owner : Nat) (address : Usize) (letter : Scalar) : Option (Heap × Box × Vector) := do
  let f ← MirCharsetConstruct14.singletonCall letter
  let (.interval a z,_) ← MirFrame14.fetch MirInterval14.copyable f (.move 5) | none
  pack mem (MirBox14.fresh owner address) ⟨a,z⟩

theorem singletonPack_exact (mem : Heap) (owner : Nat) (address : Usize) (letter : Scalar)
    (admitted : MirBox14.admissible layout (MirBox14.pointer (MirBox14.fresh owner address)) = true)
    (bounded : address.val+8 ≤ 2^64) (uninitialized : vacant mem address.val = true) :
    singletonPack mem owner address letter =
      some (writeInterval mem address.val (MirCharsetConstruct14.endpoints letter letter),
        MirBox14.dead (MirBox14.fresh owner address),
        MirBorrow14.fresh (owner+1) [MirCharsetConstruct14.endpoints letter letter]) := by
  unfold singletonPack
  rw [MirCharsetConstruct14.singleton_call_exact letter]
  have loaded :
      MirFrame14.fetch MirInterval14.copyable (MirCharsetConstruct14.singletonFrame letter) (.move 5) =
        some (.interval (MirInterval14.scalarWord letter) (MirInterval14.scalarWord letter),
          MirFrame14.put (MirCharsetConstruct14.singletonFrame letter) 5 none) := by
    simp [MirCharsetConstruct14.singletonFrame,MirFrame14.fetch]
  change (do
    let (.interval a z,_) ← MirFrame14.fetch MirInterval14.copyable (MirCharsetConstruct14.singletonFrame letter) (.move 5) | none
    pack mem (MirBox14.fresh owner address) ⟨a,z⟩) = _
  rw [loaded]
  change pack mem (MirBox14.fresh owner address) (MirCharsetConstruct14.endpoints letter letter) = _
  rw [pack_refines mem owner address _ admitted bounded uninitialized,
    MirCharsetConstruct14.pack_exact layout owner address _ admitted]
  rfl

theorem captured_singleton_initialization (im : MirCharsetAdmission14.Image rows)
    (mem : Heap) (owner : Nat) (address : Usize) (letter : Scalar)
    (admitted : MirBox14.admissible layout (MirBox14.pointer (MirBox14.fresh owner address)) = true)
    (bounded : address.val+8 ≤ 2^64) (uninitialized : vacant mem address.val = true) :
    MirCursorAdmission14.BoundTemplate rows MirCharsetAdmission14.singletonBody ∧
    ∃ h b v, singletonPack mem owner address letter = some (h,b,v) ∧
      readInterval h address.val = some (MirCharsetConstruct14.endpoints letter letter) ∧
      b.live = false ∧ v.contents = some [MirCharsetConstruct14.endpoints letter letter] ∧
      ∀ q, q < address.val ∨ address.val+8 ≤ q → h q = mem q := by
  refine ⟨im.bound _ (by simp [MirCharsetAdmission14.templates]),
    writeInterval mem address.val (MirCharsetConstruct14.endpoints letter letter),
    MirBox14.dead (MirBox14.fresh owner address),
    MirBorrow14.fresh (owner+1) [MirCharsetConstruct14.endpoints letter letter],?_,?_,rfl,rfl,?_⟩
  · exact singletonPack_exact mem owner address letter admitted bounded uninitialized
  · exact read_write_interval _ _ _
  · exact fun q outside => interval_noninterference _ _ _ _ outside

end RegexRel.SourceMatch.Trust.MirIntervalBytes14
