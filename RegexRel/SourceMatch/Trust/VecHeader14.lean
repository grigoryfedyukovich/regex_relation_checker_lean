module

public import RegexRel.SourceMatch.Trust.MirIntervalBytes14

/-! Byte layout for the pinned x86_64 `Vec<Interval>` header.
The capacity, data address, and length are little-endian native words
at offsets 0, 8, and 16. The address checks concern the representation.
Allocation ownership and initialization of the elements are separate. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.VecHeader14

open MirIntervalBytes14 (Byte Heap writeBytes readBytes)

structure Header where
  capacity : Nat
  data : Nat
  len : Nat
  deriving DecidableEq, Repr

/-- An empty buffer can use an aligned, nonzero dangling address.
For nonempty buffers the entire capacity must fit in the address space,
and the byte size must be representable by a signed address offset. -/
def Header.legal (v : Header) : Prop :=
  v.len ≤ v.capacity ∧
  0 < v.data ∧
  v.data % 4 = 0 ∧
  8 * v.capacity < 2^63 ∧
  v.data < 2^64 ∧
  v.data + 8 * v.capacity ≤ 2^64

instance (v : Header) : Decidable v.legal := by
  unfold Header.legal
  infer_instance

theorem empty_legal (data : Nat) (nonzero : 0 < data) (aligned : data % 4 = 0)
    (bounded : data < 2^64) : (Header.mk 0 data 0).legal := by
  exact ⟨Nat.le_refl 0, nonzero, aligned, by change 0 < (2 : Nat)^63; decide,
    bounded, Nat.le_of_lt bounded⟩

def wordByte (w i : Nat) : Byte :=
  ⟨(w / 256^i) % 256, Nat.mod_lt _ (by decide)⟩

def encodeWord (w : Nat) : List Byte :=
  [wordByte w 0, wordByte w 1, wordByte w 2, wordByte w 3,
   wordByte w 4, wordByte w 5, wordByte w 6, wordByte w 7]

def decodeWord : List Byte → Option Nat
  | [a, b, c, d, e, f, g, h] =>
    some (a.val + 256 * b.val + 65536 * c.val + 16777216 * d.val +
      4294967296 * e.val + 1099511627776 * f.val + 281474976710656 * g.val +
      72057594037927936 * h.val)
  | _ => none

theorem word_roundtrip (w : Nat) (bounded : w < 2^64) :
    decodeWord (encodeWord w) = some w := by
  simp only [decodeWord, encodeWord, wordByte, Option.some.injEq,
    Nat.pow_zero, Nat.pow_one, Nat.div_one]
  change w % 256 + 256 * (w / 256 % 256) + 65536 * (w / 65536 % 256) +
    16777216 * (w / 16777216 % 256) + 4294967296 * (w / 4294967296 % 256) +
    1099511627776 * (w / 1099511627776 % 256) +
    281474976710656 * (w / 281474976710656 % 256) +
    72057594037927936 * (w / 72057594037927936 % 256) = w
  change w < 18446744073709551616 at bounded
  omega

def encode (v : Header) : List Byte :=
  encodeWord v.capacity ++ encodeWord v.data ++ encodeWord v.len

def decode (bs : List Byte) : Option Header := do
  let capacity ← decodeWord (bs.take 8)
  let data ← decodeWord ((bs.drop 8).take 8)
  let len ← decodeWord (bs.drop 16)
  let v : Header := ⟨capacity, data, len⟩
  if v.legal then some v else none

theorem encode_size (v : Header) : (encode v).length = 24 := rfl

theorem header_roundtrip (v : Header) (valid : v.legal) : decode (encode v) = some v := by
  have capacityBound : v.capacity < 2^64 := by
    have size := valid.2.2.2.1
    omega
  have lenBound : v.len < 2^64 := Nat.lt_of_le_of_lt valid.1 capacityBound
  change (decodeWord (encodeWord v.capacity)).bind (fun capacity =>
    (decodeWord (encodeWord v.data)).bind (fun data =>
      (decodeWord (encodeWord v.len)).bind (fun len =>
        let out : Header := ⟨capacity, data, len⟩
        if out.legal then some out else none))) = some v
  rw [word_roundtrip _ capacityBound, word_roundtrip _ valid.2.2.2.2.1,
    word_roundtrip _ lenBound]
  change (if v.legal then some v else none) = some v
  simp [valid]

def read (mem : Heap) (h : Nat) : Option Header :=
  if 0 < h ∧ h % 8 = 0 ∧ h + 24 ≤ 2^64 then
    (readBytes mem h 24).bind decode
  else none

def write (mem : Heap) (h : Nat) (v : Header) : Heap :=
  writeBytes mem h (encode v)

theorem read_write (mem : Heap) (h : Nat) (v : Header)
    (live : 0 < h) (align : h % 8 = 0) (bound : h+24 ≤ 2^64)
    (valid : v.legal) : read (write mem h v) h = some v := by
  rw [read, ite_eq_left ⟨live, align, bound⟩]
  have written := MirIntervalBytes14.read_written mem h (encode v)
  rw [encode_size] at written
  rw [write, written]
  exact header_roundtrip v valid

theorem write_outside (mem : Heap) (h : Nat) (v : Header) (q : Nat)
    (outside : q < h ∨ h+24 ≤ q) : write mem h v q = mem q := by
  apply MirIntervalBytes14.write_noninterference
  simpa only [encode_size] using outside

theorem decode_valid (bs : List Byte) (v : Header) (loaded : decode bs = some v) :
    v.legal := by
  unfold decode at loaded
  obtain ⟨capacity, _, step⟩ := Option.bind_eq_some_iff.mp loaded
  obtain ⟨data, _, step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨len, _, step⟩ := Option.bind_eq_some_iff.mp step
  dsimp only at step
  split at step
  · have eq := Option.some.inj step
    subst v
    assumption
  · contradiction

theorem read_valid (mem : Heap) (h : Nat) (v : Header) (loaded : read mem h = some v) :
    0 < h ∧ h % 8 = 0 ∧ h+24 ≤ 2^64 ∧ v.legal := by
  unfold read at loaded
  split at loaded
  · rename_i address
    obtain ⟨bs, _, decoded⟩ := Option.bind_eq_some_iff.mp loaded
    exact ⟨address.1, address.2.1, address.2.2, decode_valid bs v decoded⟩
  · contradiction

end RegexRel.SourceMatch.Trust.VecHeader14
