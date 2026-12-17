module

public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.List.TakeDrop
public import Init.Data.UInt.Lemmas

@[expose] public section

/-!
# Compressed Unicode offset-run lookup

Rust 1.99.1's `skip_search` selects a short-offset run, subtracts the preceding
absolute header from the query, and scans exactly `length - 1` byte offsets.
It accumulates each offset before testing `prefix_sum > total`; the global
offset index advances only when that test is false. The result is the oddness
of that index. The run's final slot is therefore not part of this scan.

This module proves the accumulation, early-stop and parity calculation equal
to a direct count of the expanded cumulative boundaries. The count examines
every boundary independently. Nonnegative offsets suffice: zero offsets and
equal successive boundaries are admitted, and a boundary equal to the query
is counted. The caller supplies the finite list of offsets actually scanned.
An additional theorem relates actual `UInt32` accumulation and `USize` index
increments to the arithmetic loop under explicit bounds. Header selection
and extraction of the finite offset slice remain separate obligations.
-/

namespace RegexRel.RustUnicodeLookup

/-- Expand relative offsets into their absolute cumulative boundaries. -/
def prefixSums (base : Nat) : List Nat → List Nat
  | [] => []
  | offset :: rest => (base + offset) :: prefixSums (base + offset) rest

/-- Number of boundaries at or before the query, independently of their order. -/
def crossedCount (needle : Nat) : List Nat → Nat
  | [] => 0
  | boundary :: rest =>
      (if boundary ≤ needle then 1 else 0) + crossedCount needle rest

/-- The source loop state: accumulated sum, global offset index, and the
remaining bounded offset slice. A successful comparison advances the index;
an offset beyond the query stops immediately. -/
def scanIndex (total : Nat) (accum index : Nat) : List Nat → Nat
  | [] => index
  | offset :: rest =>
      if accum + offset > total then index
      else scanIndex total (accum + offset) (index + 1) rest

/-- Source return expression after scanning the selected `length - 1` offsets. -/
def runLookup (total index : Nat) (offsets : List Nat) : Bool :=
  decide (scanIndex total 0 index offsets % 2 = 1)

@[simp] theorem prefixSums_length (base : Nat) (offsets : List Nat) :
    (prefixSums base offsets).length = offsets.length := by
  induction offsets generalizing base with
  | nil => rfl
  | cons offset rest ih => simp [prefixSums, ih]

theorem prefixSums_lower (base : Nat) (offsets : List Nat) :
    ∀ boundary ∈ prefixSums base offsets, base ≤ boundary := by
  induction offsets generalizing base with
  | nil => simp [prefixSums]
  | cons offset rest ih =>
      intro boundary hboundary
      rcases List.mem_cons.mp hboundary with rfl | hboundary
      · omega
      · have h := ih (base + offset) boundary hboundary
        omega

/-- Decoding preserves order even when some offsets are zero. -/
theorem prefixSums_sorted (base : Nat) (offsets : List Nat) :
    (prefixSums base offsets).Pairwise (· ≤ ·) := by
  induction offsets generalizing base with
  | nil => simp [prefixSums]
  | cons offset rest ih =>
      simp only [prefixSums, List.pairwise_cons]
      exact ⟨prefixSums_lower (base + offset) rest, ih (base + offset)⟩

/-- Every visited cumulative sum is bounded by the sum of the complete run. -/
theorem prefixSums_upper (base : Nat) (offsets : List Nat) :
    ∀ boundary ∈ prefixSums base offsets, boundary ≤ base + offsets.sum := by
  induction offsets generalizing base with
  | nil => simp [prefixSums]
  | cons offset rest ih =>
      intro boundary hboundary
      rcases List.mem_cons.mp hboundary with rfl | hboundary
      · simp only [List.sum_cons]
        omega
      · have h := ih (base + offset) boundary hboundary
        simp only [List.sum_cons]
        omega

theorem sum_offsets_le (bound : Nat) (offsets : List Nat)
    (h : ∀ offset ∈ offsets, offset ≤ bound) :
    offsets.sum ≤ bound * offsets.length := by
  induction offsets with
  | nil => simp
  | cons offset rest ih =>
      have hfirst := h offset (by simp)
      have hrest := ih (fun value hvalue => h value (by simp [hvalue]))
      simp only [List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

/-- The source accumulator cannot wrap on a run of at most 2048 bytes.
This is a numeric bound; identifying individual Rust additions with natural
addition additionally uses their unsigned-word semantics. -/
theorem prefixSums_byte_lt_uint32 (offsets : List Nat)
    (hbyte : ∀ offset ∈ offsets, offset ≤ 255)
    (hlength : offsets.length ≤ 2048) :
    ∀ boundary ∈ prefixSums 0 offsets, boundary < 2 ^ 32 := by
  intro boundary hboundary
  have h := prefixSums_upper 0 offsets boundary hboundary
  have hsum := sum_offsets_le 255 offsets hbyte
  simp only [Nat.zero_add, Nat.reducePow] at h ⊢
  omega

theorem crossedCount_eq_filter_length (needle : Nat) (boundaries : List Nat) :
    crossedCount needle boundaries =
      (boundaries.filter (fun boundary => decide (boundary ≤ needle))).length := by
  induction boundaries with
  | nil => rfl
  | cons boundary rest ih =>
      by_cases h : boundary ≤ needle <;> simp [crossedCount, h, ih, Nat.add_comm]

theorem crossedCount_le_length (needle : Nat) (boundaries : List Nat) :
    crossedCount needle boundaries ≤ boundaries.length := by
  induction boundaries with
  | nil => simp [crossedCount]
  | cons boundary rest ih =>
      by_cases h : boundary ≤ needle <;> simp [crossedCount, h] <;> omega

theorem crossedCount_append (needle : Nat) (left right : List Nat) :
    crossedCount needle (left ++ right) =
      crossedCount needle left + crossedCount needle right := by
  induction left with
  | nil => simp [crossedCount]
  | cons boundary rest ih => simp [crossedCount, ih, Nat.add_assoc]

/-- Once a cumulative boundary exceeds the query, no later boundary can be
counted, including when later increments are zero. -/
theorem crossedCount_prefixSums_zero (needle base : Nat) (offsets : List Nat)
    (h : needle < base) : crossedCount needle (prefixSums base offsets) = 0 := by
  induction offsets generalizing base with
  | nil => rfl
  | cons offset rest ih =>
      have hnext : needle < base + offset := by omega
      simp [prefixSums, crossedCount, Nat.not_le_of_gt hnext, ih _ hnext]

/-- The source's early-stopping loop equals a count over all decoded
boundaries. There is no strictly-positive-offset premise. -/
theorem scanIndex_eq_crossedCount (total accum index : Nat) (offsets : List Nat) :
    scanIndex total accum index offsets =
      index + crossedCount total (prefixSums accum offsets) := by
  induction offsets generalizing accum index with
  | nil => simp [scanIndex, prefixSums, crossedCount]
  | cons offset rest ih =>
      by_cases h : total < accum + offset
      · have hzero := crossedCount_prefixSums_zero total (accum + offset) rest h
        simp [scanIndex, prefixSums, crossedCount, h, Nat.not_le_of_gt h, hzero]
      · have hle : accum + offset ≤ total := by omega
        simp only [scanIndex, ite_eq_right h, prefixSums, crossedCount, ite_eq_left hle, ih]
        omega

theorem scanIndex_lower (total accum index : Nat) (offsets : List Nat) :
    index ≤ scanIndex total accum index offsets := by
  rw [scanIndex_eq_crossedCount]
  omega

theorem scanIndex_upper (total accum index : Nat) (offsets : List Nat) :
    scanIndex total accum index offsets ≤ index + offsets.length := by
  rw [scanIndex_eq_crossedCount]
  have h := crossedCount_le_length total (prefixSums accum offsets)
  rw [prefixSums_length] at h
  omega

/-- A strict storage bound for the original run also bounds the final index. -/
theorem scanIndex_lt_storage (total accum index storageLength : Nat)
    (offsets : List Nat) (h : index + offsets.length < storageLength) :
    scanIndex total accum index offsets < storageLength := by
  have hupper := scanIndex_upper total accum index offsets
  omega

/-- The same loop with the actual unsigned word operations used by the Rust
source: byte-to-`u32` conversion, `u32` accumulation, and `usize` increment. -/
def scanIndexWord (total accum : UInt32) (index : USize) : List UInt8 → USize
  | [] => index
  | offset :: rest =>
      let next := accum + offset.toUInt32
      if next > total then index
      else scanIndexWord total next (index + 1) rest

/-- Word operations refine the natural-number loop when the entire remaining
run fits. The index bound is valid on both 32-bit and 64-bit platforms. -/
theorem scanIndexWord_toNat (total accum : UInt32) (index : USize)
    (offsets : List UInt8)
    (hprefix : accum.toNat + (offsets.map UInt8.toNat).sum < 2 ^ 32)
    (hindex : index.toNat + offsets.length < 2 ^ 32) :
    (scanIndexWord total accum index offsets).toNat =
      scanIndex total.toNat accum.toNat index.toNat (offsets.map UInt8.toNat) := by
  induction offsets generalizing accum index with
  | nil => rfl
  | cons offset rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons] at hprefix hindex
      have hnextBound : accum.toNat + offset.toNat < 2 ^ 32 := by omega
      have hnext : (accum + offset.toUInt32).toNat = accum.toNat + offset.toNat := by
        rw [UInt32.toNat_add, UInt8.toNat_toUInt32, Nat.mod_eq_of_lt hnextBound]
      have hincrementBound : index.toNat + 1 < USize.size := by
        have hsize := USize.le_size
        omega
      have hincrement : (index + 1).toNat = index.toNat + 1 := by
        rw [USize.toNat_add, USize.toNat_one]
        exact Nat.mod_eq_of_lt hincrementBound
      have hprefixRest : (accum + offset.toUInt32).toNat +
          (rest.map UInt8.toNat).sum < 2 ^ 32 := by
        rw [hnext]
        omega
      have hindexRest : (index + 1).toNat + rest.length < 2 ^ 32 := by
        rw [hincrement]
        omega
      have hcomparison : total < accum + offset.toUInt32 ↔
          total.toNat < accum.toNat + offset.toNat := by
        rw [UInt32.lt_iff_toNat_lt, hnext]
      simp only [scanIndexWord, List.map_cons, scanIndex, hcomparison]
      split_ifs with h
      · rfl
      · rw [ih _ _ hprefixRest hindexRest, hnext, hincrement]

def runLookupWord (total : UInt32) (index : USize) (offsets : List UInt8) : Bool :=
  decide (scanIndexWord total 0 index offsets % 2 = 1)

/-- The complete bounded-run result, including unsigned remainder and
equality, agrees with the arithmetic model for every short byte run. -/
theorem runLookupWord_eq (total : UInt32) (index : USize) (offsets : List UInt8)
    (hlength : offsets.length ≤ 2048)
    (hindex : index.toNat + offsets.length < 2 ^ 32) :
    runLookupWord total index offsets =
      runLookup total.toNat index.toNat (offsets.map UInt8.toNat) := by
  have hbyte : ∀ value ∈ offsets.map UInt8.toNat, value ≤ 255 := by
    intro value hvalue
    obtain ⟨byte, _, rfl⟩ := List.mem_map.mp hvalue
    have h := UInt8.toNat_lt byte
    change byte.toNat < 256 at h
    omega
  have hsum := sum_offsets_le 255 (offsets.map UInt8.toNat) hbyte
  simp only [List.length_map] at hsum
  have hprefix : (0 : UInt32).toNat + (offsets.map UInt8.toNat).sum < 2 ^ 32 := by
    simp only [UInt32.toNat_zero, Nat.zero_add, Nat.reducePow]
    omega
  have hscan := scanIndexWord_toNat total 0 index offsets hprefix hindex
  have htwo : (2 : USize).toNat = 2 := by simp
  simp only [runLookupWord, runLookup, ← USize.toNat_inj, USize.toNat_mod,
    USize.toNat_one, htwo, hscan, UInt32.toNat_zero]

/-- Exact cumulative-boundary semantics of the source parity expression. -/
theorem runLookup_eq_crossedCount (total index : Nat) (offsets : List Nat) :
    runLookup total index offsets =
      decide ((index + crossedCount total (prefixSums 0 offsets)) % 2 = 1) := by
  simp only [runLookup, scanIndex_eq_crossedCount]

/-- Shifting the base and query equally preserves every boundary comparison. -/
theorem crossedCount_prefixSums_shift (total accum shift : Nat) (offsets : List Nat) :
    crossedCount (total + shift) (prefixSums (accum + shift) offsets) =
      crossedCount total (prefixSums accum offsets) := by
  induction offsets generalizing accum with
  | nil => rfl
  | cons offset rest ih =>
      have hsum : accum + shift + offset = (accum + offset) + shift := by omega
      have hle : (accum + offset) + shift ≤ total + shift ↔ accum + offset ≤ total := by
        omega
      simp only [prefixSums, crossedCount, hsum, hle, ih]

theorem scanIndex_shift (total accum index shift : Nat) (offsets : List Nat) :
    scanIndex (total + shift) (accum + shift) index offsets =
      scanIndex total accum index offsets := by
  simp only [scanIndex_eq_crossedCount, crossedCount_prefixSums_shift]

/-- Relate Rust's `needle - prev` query to boundaries expanded at the previous
absolute header. The premise is exactly what avoids subtraction underflow. -/
theorem runLookup_absolute (needle prev index : Nat) (offsets : List Nat)
    (hprev : prev ≤ needle) :
    runLookup (needle - prev) index offsets =
      decide ((index + crossedCount needle (prefixSums prev offsets)) % 2 = 1) := by
  have hshift := crossedCount_prefixSums_shift (needle - prev) 0 prev offsets
  simp only [Nat.zero_add, Nat.sub_add_cancel hprev] at hshift
  rw [runLookup_eq_crossedCount, ← hshift]

/-- Adding a global index offset shifts the result by that exact amount. -/
theorem scanIndex_add_index (total accum index shift : Nat) (offsets : List Nat) :
    scanIndex total accum (index + shift) offsets =
      scanIndex total accum index offsets + shift := by
  simp only [scanIndex_eq_crossedCount]
  omega

@[simp] theorem scanIndex_empty (total accum index : Nat) :
    scanIndex total accum index [] = index := rfl

theorem scanIndex_stop (total accum index offset : Nat) (rest : List Nat)
    (h : total < accum + offset) :
    scanIndex total accum index (offset :: rest) = index := by
  simp [scanIndex, h]

/-- Equality at a boundary advances the source index. -/
theorem scanIndex_boundary (total accum index offset : Nat) (rest : List Nat)
    (h : accum + offset = total) :
    scanIndex total accum index (offset :: rest) =
      scanIndex total total (index + 1) rest := by
  simp [scanIndex, h]

/-- A zero delta still advances the parity whenever its boundary is reached. -/
theorem scanIndex_zero (total accum index : Nat) (rest : List Nat)
    (h : accum ≤ total) :
    scanIndex total accum index (0 :: rest) =
      scanIndex total accum (index + 1) rest := by
  simp [scanIndex, Nat.not_lt.mpr h]

/-- Once stopped, the particular contents of the unvisited tail cannot matter. -/
theorem scanIndex_stopped_tail (total accum index offset : Nat) (left right : List Nat)
    (h : total < accum + offset) :
    scanIndex total accum index (offset :: left) =
      scanIndex total accum index (offset :: right) := by
  rw [scanIndex_stop _ _ _ _ _ h, scanIndex_stop _ _ _ _ _ h]

end RegexRel.RustUnicodeLookup
