module

public import Init.Data.UInt.Bitwise
public import Init.Data.List.Lemmas
public import Init.Data.List.Sublist

@[expose] public section

/-!
# Packed Unicode run headers

Rust 1.99.1 stores an eleven-bit offset index and a twenty-one-bit absolute
boundary in one `u32`. Its lookup shifts the entire word left by eleven bits
before comparing it with the shifted query. These definitions use actual
`UInt32` shifts, masks and bitwise OR; the proofs identify their natural-number
meaning, including the intentional truncation of the offset-index bits.

The list partition below specifies the index after a header equal to the
query. It does not claim an instruction-level refinement of Rust's binary
search implementation. Concrete table order and sentinel checks can use the
same boundary values without treating packed-word order as boundary order.
-/

namespace RegexRel.RustUnicodeHeader

def pack (start boundary : Nat) : UInt32 :=
  (UInt32.ofNat start <<< (21 : UInt32)) ||| UInt32.ofNat boundary

def startIndex (header : UInt32) : Nat :=
  (header >>> (21 : UInt32)).toNat

def prefixSum (header : UInt32) : Nat :=
  (header &&& (0x1FFFFF : UInt32)).toNat

def searchKey (header : UInt32) : UInt32 := header <<< (11 : UInt32)

def queryKey (needle : Nat) : UInt32 := UInt32.ofNat needle <<< (11 : UInt32)

theorem pack_toNat (start boundary : Nat)
    (hstart : start < 2048) (hprefix : boundary < 2097152) :
    (pack start boundary).toNat = start * 2097152 + boundary := by
  unfold pack
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft]
  simp only [UInt32.toNat_ofNat', UInt32.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod, Nat.shiftLeft_eq, Nat.reducePow]
  have hs : start < 4294967296 := by omega
  have hp : boundary < 4294967296 := by omega
  have hm : start * 2097152 < 4294967296 := by omega
  rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hm]
  have hor := Nat.two_pow_add_eq_or_of_lt (i := 21) hprefix start
  simp only [Nat.reducePow] at hor
  rw [Nat.mul_comm start 2097152, ← hor]

theorem startIndex_eq_div (header : UInt32) :
    startIndex header = header.toNat / 2097152 := by
  simp only [startIndex, UInt32.toNat_shiftRight, UInt32.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow]

theorem prefixSum_eq_mod (header : UInt32) :
    prefixSum header = header.toNat % 2097152 := by
  unfold prefixSum
  rw [UInt32.toNat_and]
  change header.toNat &&& (2 ^ 21 - 1) = header.toNat % 2 ^ 21
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem startIndex_lt (header : UInt32) : startIndex header < 2048 := by
  rw [startIndex_eq_div]
  have h := UInt32.toNat_lt header
  change header.toNat < 4294967296 at h
  omega

theorem prefixSum_lt (header : UInt32) : prefixSum header < 2097152 := by
  rw [prefixSum_eq_mod]
  omega

theorem startIndex_pack (start boundary : Nat)
    (hstart : start < 2048) (hprefix : boundary < 2097152) :
    startIndex (pack start boundary) = start := by
  rw [startIndex_eq_div, pack_toNat _ _ hstart hprefix]
  omega

theorem prefixSum_pack (start boundary : Nat)
    (hstart : start < 2048) (hprefix : boundary < 2097152) :
    prefixSum (pack start boundary) = boundary := by
  rw [prefixSum_eq_mod, pack_toNat _ _ hstart hprefix]
  omega

theorem header_decompose (header : UInt32) :
    header.toNat = startIndex header * 2097152 + prefixSum header := by
  rw [startIndex_eq_div, prefixSum_eq_mod]
  omega

theorem pack_unpack (header : UInt32) :
    pack (startIndex header) (prefixSum header) = header := by
  apply UInt32.toNat_inj.mp
  rw [pack_toNat _ _ (startIndex_lt header) (prefixSum_lt header)]
  exact (header_decompose header).symm

/-- The left shift intentionally discards all eleven offset-index bits. -/
theorem searchKey_toNat (header : UInt32) :
    (searchKey header).toNat = prefixSum header * 2048 := by
  simp only [searchKey, UInt32.toNat_shiftLeft, UInt32.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod, Nat.shiftLeft_eq, Nat.reducePow]
  rw [prefixSum_eq_mod]
  omega

theorem queryKey_toNat (needle : Nat) (hneedle : needle < 2097152) :
    (queryKey needle).toNat = needle * 2048 := by
  simp only [queryKey, UInt32.toNat_shiftLeft, UInt32.toNat_ofNat',
    UInt32.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.shiftLeft_eq,
    Nat.reducePow]
  omega

theorem searchKey_pack_toNat (start boundary : Nat)
    (hstart : start < 2048) (hprefix : boundary < 2097152) :
    (searchKey (pack start boundary)).toNat = boundary * 2048 := by
  rw [searchKey_toNat, prefixSum_pack _ _ hstart hprefix]

theorem searchKey_eq_iff (left right : UInt32) :
    searchKey left = searchKey right ↔ prefixSum left = prefixSum right := by
  rw [← UInt32.toNat_inj, searchKey_toNat, searchKey_toNat]
  omega

theorem searchKey_lt_iff (left right : UInt32) :
    searchKey left < searchKey right ↔ prefixSum left < prefixSum right := by
  rw [UInt32.lt_iff_toNat_lt, searchKey_toNat, searchKey_toNat]
  omega

theorem searchKey_le_iff (left right : UInt32) :
    searchKey left ≤ searchKey right ↔ prefixSum left ≤ prefixSum right := by
  rw [UInt32.le_iff_toNat_le, searchKey_toNat, searchKey_toNat]
  omega

theorem searchKey_eq_query_iff (header : UInt32) (needle : Nat)
    (hneedle : needle < 2097152) :
    searchKey header = queryKey needle ↔ prefixSum header = needle := by
  rw [← UInt32.toNat_inj, searchKey_toNat, queryKey_toNat _ hneedle]
  omega

theorem searchKey_lt_query_iff (header : UInt32) (needle : Nat)
    (hneedle : needle < 2097152) :
    searchKey header < queryKey needle ↔ prefixSum header < needle := by
  rw [UInt32.lt_iff_toNat_lt, searchKey_toNat, queryKey_toNat _ hneedle]
  omega

theorem searchKey_le_query_iff (header : UInt32) (needle : Nat)
    (hneedle : needle < 2097152) :
    searchKey header ≤ queryKey needle ↔ prefixSum header ≤ needle := by
  rw [UInt32.le_iff_toNat_le, searchKey_toNat, queryKey_toNat _ hneedle]
  omega

def partitionByKey (headers : List UInt32) (needle : Nat) : Nat :=
  (headers.takeWhile (fun header => decide (searchKey header ≤ queryKey needle))).length

def partitionByPrefix (headers : List UInt32) (needle : Nat) : Nat :=
  (headers.takeWhile (fun header => decide (prefixSum header ≤ needle))).length

/-- Executable partition agreement for every list; sortedness is not needed
to identify the transformed predicate. It is needed for binary-search use. -/
theorem partitionByKey_eq (headers : List UInt32) (needle : Nat)
    (hneedle : needle < 2097152) :
    partitionByKey headers needle = partitionByPrefix headers needle := by
  simp only [partitionByKey, partitionByPrefix,
    searchKey_le_query_iff _ _ hneedle]

theorem partitionByPrefix_le_length (headers : List UInt32) (needle : Nat) :
    partitionByPrefix headers needle ≤ headers.length := by
  exact (List.takeWhile_sublist _).length_le

theorem partitionByPrefix_nil (needle : Nat) : partitionByPrefix [] needle = 0 := rfl

theorem partitionByPrefix_cons_le (header : UInt32) (headers : List UInt32)
    (needle : Nat) (h : prefixSum header ≤ needle) :
    partitionByPrefix (header :: headers) needle =
      partitionByPrefix headers needle + 1 := by
  simp [partitionByPrefix, h]

theorem partitionByPrefix_cons_gt (header : UInt32) (headers : List UInt32)
    (needle : Nat) (h : needle < prefixSum header) :
    partitionByPrefix (header :: headers) needle = 0 := by
  simp [partitionByPrefix, Nat.not_le.mpr h]

/-- A genuine boundary sentinel prevents the partition index passing the end.
No condition on the packed word alone is substituted for this premise. -/
theorem partitionByPrefix_lt_of_sentinel (headers : List UInt32) (needle : Nat)
    (hsentinel : ∃ header ∈ headers, needle < prefixSum header) :
    partitionByPrefix headers needle < headers.length := by
  induction headers with
  | nil => simp at hsentinel
  | cons header rest ih =>
      by_cases h : prefixSum header ≤ needle
      · rw [partitionByPrefix_cons_le _ _ _ h]
        have hs : ∃ next ∈ rest, needle < prefixSum next := by
          obtain ⟨next, hmem, hnext⟩ := hsentinel
          rcases List.mem_cons.mp hmem with rfl | hmem
          · omega
          · exact ⟨next, hmem, hnext⟩
        have hi := ih hs
        simp only [List.length_cons]
        omega
      · rw [partitionByPrefix_cons_gt _ _ _ (by omega)]
        simp

theorem packed_prefix_sentinel (start boundary needle : Nat)
    (hstart : start < 2048) (hprefix : boundary < 2097152)
    (hgreater : needle < boundary) : needle < prefixSum (pack start boundary) := by
  rw [prefixSum_pack _ _ hstart hprefix]
  exact hgreater

/-- Every header skipped by the partition lies at or below the query. -/
theorem getD_prefix_le_of_lt_partition (headers : List UInt32) (needle index : Nat)
    (hindex : index < partitionByPrefix headers needle) :
    prefixSum (headers[index]?.getD 0) ≤ needle := by
  induction headers generalizing index with
  | nil => simp [partitionByPrefix] at hindex
  | cons header rest ih =>
      by_cases h : prefixSum header ≤ needle
      · rw [partitionByPrefix_cons_le _ _ _ h] at hindex
        cases index with
        | zero => simpa using h
        | succ index =>
            have hi : index < partitionByPrefix rest needle := by omega
            simpa using ih index hi
      · rw [partitionByPrefix_cons_gt _ _ _ (by omega)] at hindex
        omega

def previousPrefix (headers : List UInt32) (needle : Nat) : Nat :=
  let index := partitionByPrefix headers needle
  if index = 0 then 0 else prefixSum (headers[index - 1]?.getD 0)

theorem previousPrefix_le (headers : List UInt32) (needle : Nat) :
    previousPrefix headers needle ≤ needle := by
  unfold previousPrefix
  dsimp only
  split
  · omega
  · apply getD_prefix_le_of_lt_partition
    omega

/-- When a sentinel supplies an in-bounds selected header, its decoded
boundary is strictly greater than the query. Equality was skipped. -/
theorem selectedPrefix_gt (headers : List UInt32) (needle : Nat)
    (hindex : partitionByPrefix headers needle < headers.length) :
    needle < prefixSum (headers[partitionByPrefix headers needle]?.getD 0) := by
  induction headers with
  | nil => simp at hindex
  | cons header rest ih =>
      by_cases h : prefixSum header ≤ needle
      · have hi : partitionByPrefix rest needle < rest.length := by
          rw [partitionByPrefix_cons_le _ _ _ h] at hindex
          simp only [List.length_cons] at hindex
          omega
        rw [partitionByPrefix_cons_le _ _ _ h]
        simpa using ih hi
      · rw [partitionByPrefix_cons_gt _ _ _ (by omega)]
        simpa using Nat.lt_of_not_le h

end RegexRel.RustUnicodeHeader
