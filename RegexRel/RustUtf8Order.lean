module

public import Mathlib.Data.String.Basic
public import Mathlib.Order.Monotone.Basic
public import Init.Data.ByteArray.Lemmas

@[expose] public section

/-!
# Unsigned UTF-8 byte order

Rust's `str` comparison orders unsigned UTF-8 bytes lexicographically. Lean's
`String` order is specified by Unicode scalar lists. This module proves the
equivalence for every Lean string, using the actual `String.toByteArray`
encoding. The finite-width bytes are viewed through `UInt8.toNat`, so the
comparison cannot accidentally use signed eight-bit values.

The character proof includes arbitrary byte suffixes. Thus a first unequal
scalar determines the comparison before either subsequent string is read;
equal scalar prefixes can then be removed inductively. This establishes the
order bridge independently of the Debug renderer and its escape policy.

The theorem concerns the source semantics of unsigned byte comparison. It
does not identify a compiled Rust binary, allocator, or platform intrinsic.
-/

namespace RegexRel.RustUtf8Order

/-- The numerical UTF-8 spelling of a Unicode code point. Leading-byte
remainders are redundant under the scalar bound and are omitted here. -/
def encodeCodepoint (n : Nat) : List Nat :=
  if n ≤ 0x7f then [n]
  else if n ≤ 0x7ff then [n / 64 + 0xc0, n % 64 + 0x80]
  else if n ≤ 0xffff then
    [n / 4096 + 0xe0, n / 64 % 64 + 0x80, n % 64 + 0x80]
  else
    [n / 262144 + 0xf0, n / 4096 % 64 + 0x80,
      n / 64 % 64 + 0x80, n % 64 + 0x80]

/-- The actual Lean scalar encoder, observed as unsigned byte values. -/
def charBytes (c : Char) : List Nat :=
  (String.utf8EncodeChar c).map UInt8.toNat

theorem char_toNat_lt (c : Char) : c.toNat < 0x110000 := by
  have h := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar] at h
  change c.val.toNat < 0x110000
  omega

/-- The arithmetic view is proved equal to the actual encoder, rather than
being an assumed specification of it. -/
theorem charBytes_eq_encodeCodepoint (c : Char) :
    charBytes c = encodeCodepoint c.toNat := by
  have hc := char_toNat_lt c
  change c.val.toNat < 0x110000 at hc
  unfold charBytes encodeCodepoint
  simp only [String.utf8EncodeChar, Char.toNat]
  split_ifs <;>
    simp only [List.map_cons, List.map_nil, UInt8.toNat_ofNat', Nat.reducePow,
      List.cons.injEq, and_true] <;>
    omega

theorem encodeCodepoint_ne_nil (n : Nat) : encodeCodepoint n ≠ [] := by
  unfold encodeCodepoint
  split_ifs <;> simp

theorem charBytes_ne_nil (c : Char) : charBytes c ≠ [] := by
  rw [charBytes_eq_encodeCodepoint]
  exact encodeCodepoint_ne_nil _

/-- A strict code-point comparison survives arbitrary following byte lists.
This covers both equal-width UTF-8 encodings and the four width boundaries. -/
theorem encodeCodepoint_append_lt {n m : Nat}
    (hn : n < 0x110000) (hm : m < 0x110000) (h : n < m)
    (left right : List Nat) :
    encodeCodepoint n ++ left < encodeCodepoint m ++ right := by
  unfold encodeCodepoint
  split_ifs <;>
    simp only [List.cons_append, List.nil_append, List.cons_lt_cons_iff] <;>
    omega

theorem charBytes_append_lt {a b : Char} (h : a < b)
    (left right : List Nat) :
    charBytes a ++ left < charBytes b ++ right := by
  rw [charBytes_eq_encodeCodepoint, charBytes_eq_encodeCodepoint]
  apply encodeCodepoint_append_lt (char_toNat_lt a) (char_toNat_lt b)
  exact (UInt32.lt_iff_toNat_lt.mp (Char.lt_def.mp h))

/-- UTF-8 bytes of a scalar sequence. -/
def encodeChars (cs : List Char) : List Nat := cs.flatMap charBytes

@[simp] theorem encodeChars_nil : encodeChars [] = [] := rfl

@[simp] theorem encodeChars_cons (c : Char) (cs : List Char) :
    encodeChars (c :: cs) = charBytes c ++ encodeChars cs := rfl

theorem encodeChars_strictMono : StrictMono encodeChars := by
  intro left right h
  change List.Lex (· < ·) left right at h
  induction h with
  | @nil c cs =>
      rw [encodeChars_nil, encodeChars_cons]
      cases hb : charBytes c with
      | nil => exact False.elim (charBytes_ne_nil c hb)
      | cons b bs => exact List.Lex.nil
  | @rel a left b right hab =>
      simpa only [encodeChars_cons] using
        charBytes_append_lt hab (encodeChars left) (encodeChars right)
  | @cons c left right h ih =>
      simpa only [encodeChars_cons] using
        List.append_left_lt (l₁ := charBytes c) ih

theorem encodeChars_lt_iff (left right : List Char) :
    encodeChars left < encodeChars right ↔ left < right :=
  encodeChars_strictMono.lt_iff_lt

theorem encodeChars_injective : Function.Injective encodeChars :=
  encodeChars_strictMono.injective

/-- A string's actual UTF-8 byte array, viewed as unsigned numbers. -/
def bytes (s : String) : List Nat := s.toByteArray.data.toList.map UInt8.toNat

theorem bytes_eq_toUTF8 (s : String) :
    bytes s = s.toUTF8.data.toList.map UInt8.toNat := by
  rw [String.toUTF8_eq_toByteArray]
  rfl

theorem mem_bytes_lt_256 (s : String) {n : Nat} (h : n ∈ bytes s) : n < 256 := by
  obtain ⟨byte, _, rfl⟩ := List.mem_map.mp h
  exact UInt8.toNat_lt byte

theorem bytes_eq_encodeChars (s : String) : bytes s = encodeChars s.toList := by
  unfold bytes
  rw [← String.utf8Encode_toList]
  simp only [List.utf8Encode, List.data_toByteArray, List.toList_toArray,
    List.map_flatMap, encodeChars]
  rfl

@[simp] theorem bytes_ofList (cs : List Char) :
    bytes (String.ofList cs) = encodeChars cs := by
  rw [bytes_eq_encodeChars, String.toList_ofList]

/-- Lean scalar-list order and unsigned UTF-8 byte order agree on all strings. -/
theorem bytes_lt_iff (left right : String) :
    bytes left < bytes right ↔ left < right := by
  rw [bytes_eq_encodeChars, bytes_eq_encodeChars, encodeChars_lt_iff,
    String.lt_iff_toList_lt]

theorem bytes_strictMono : StrictMono bytes := by
  intro left right h
  exact (bytes_lt_iff left right).mpr h

theorem bytes_injective : Function.Injective bytes := bytes_strictMono.injective

theorem bytes_eq_iff (left right : String) : bytes left = bytes right ↔ left = right :=
  ⟨fun h => bytes_injective h, congrArg bytes⟩

theorem bytes_le_iff (left right : String) :
    bytes left ≤ bytes right ↔ left ≤ right :=
  bytes_strictMono.le_iff_le

/-- Source-level unsigned-byte comparison used by Rust strings. -/
def compareUtf8 (left right : String) : Ordering := compare (bytes left) (bytes right)

/-- The executable list comparator agrees with lexicographic order. Its
`Ord` instance is distinct from the order instance's default comparator. -/
theorem compareByteLists_eq_compareOfLessAndEq (left right : List Nat) :
    compare left right = compareOfLessAndEq left right := by
  induction left generalizing right with
  | nil => cases right <;> simp [compareOfLessAndEq]
  | cons a left ih =>
      cases right with
      | nil => simp [compareOfLessAndEq]
      | cons b right =>
          rw [List.compare_cons_cons, ih]
          by_cases hab : a < b
          · simp [LinearOrder.compare_eq_compareOfLessAndEq, compareOfLessAndEq,
              List.cons_lt_cons_iff, hab, Nat.ne_of_lt hab]
          · by_cases heq : a = b
            · subst b
              simp [compareOfLessAndEq]
            · simp [LinearOrder.compare_eq_compareOfLessAndEq, compareOfLessAndEq,
                List.cons_lt_cons_iff, hab, heq]

theorem compareUtf8_eq_compare (left right : String) :
    compareUtf8 left right = compare left right := by
  simp only [compareUtf8, compareByteLists_eq_compareOfLessAndEq,
    LinearOrder.compare_eq_compareOfLessAndEq,
    compareOfLessAndEq, bytes_lt_iff, bytes_eq_iff]

def ltUtf8 (left right : String) : Bool := decide (bytes left < bytes right)

def leUtf8 (left right : String) : Bool := decide (bytes left ≤ bytes right)

theorem ltUtf8_eq_decide (left right : String) :
    ltUtf8 left right = decide (left < right) := by
  simp only [ltUtf8, bytes_lt_iff]

theorem leUtf8_eq_decide (left right : String) :
    leUtf8 left right = decide (left ≤ right) := by
  simp only [leUtf8, bytes_le_iff]

end RegexRel.RustUtf8Order
