module

public import RegexRel.RustUnicodeLookup
public import Init.Data.List.TakeDrop

@[expose] public section

/-!
# A selected compressed Unicode run

The source computes a half-open storage range from two consecutive header
indices, or from the final header and the offset-array length. It deliberately
does not scan the range's final placeholder. This module connects that exact
slice and the unsigned query subtraction to the verified byte loop.

Header selection is a separate interface: the current theorem takes the
selected range and previous absolute boundary, with explicit bounds. It does
not assume equality of lookup outputs, and it does not certify Rust's binary
search, unchecked memory access instructions, or the generated Unicode sets.
-/

namespace RegexRel.RustUnicodeRun

open RustUnicodeLookup

def runSlice (offsets : List UInt8) (start finish : Nat) : List UInt8 :=
  (offsets.drop start).take (finish - start - 1)

def selectedLookup (needle previous : UInt32) (start finish : Nat)
    (offsets : List UInt8) : Bool :=
  runLookupWord (needle - previous) (USize.ofNat start) (runSlice offsets start finish)

theorem runSlice_length (offsets : List UInt8) (start finish : Nat)
    (hfinish : finish ≤ offsets.length) :
    (runSlice offsets start finish).length = finish - start - 1 := by
  simp only [runSlice, List.length_take, List.length_drop]
  omega

theorem runSlice_length_le (offsets : List UInt8) (start finish : Nat) :
    (runSlice offsets start finish).length ≤ offsets.length := by
  simp only [runSlice, List.length_take, List.length_drop]
  omega

theorem runSlice_short (offsets : List UInt8) (start finish : Nat)
    (hstorage : offsets.length ≤ 2048) :
    (runSlice offsets start finish).length ≤ 2048 := by
  have h := runSlice_length_le offsets start finish
  omega

/-- Every visited slice position denotes an in-bounds source-array address. -/
theorem runSlice_address_lt (offsets : List UInt8) (start finish position : Nat)
    (hposition : position < (runSlice offsets start finish).length) :
    start + position < offsets.length := by
  simp only [runSlice, List.length_take, List.length_drop] at hposition
  omega

theorem runSlice_index_budget (offsets : List UInt8) (start finish : Nat)
    (hstart : start < finish) (hfinish : finish ≤ offsets.length) :
    start + (runSlice offsets start finish).length = finish - 1 := by
  rw [runSlice_length _ _ _ hfinish]
  omega

/-- Even complete exhaustion of the scan leaves the index on a stored slot,
not one past the end; that final slot is intentionally not read by the loop. -/
theorem scanIndex_lt_finish (total accum : Nat) (offsets : List UInt8)
    (start finish : Nat) (hstart : start < finish)
    (hfinish : finish ≤ offsets.length) :
    scanIndex total accum start ((runSlice offsets start finish).map UInt8.toNat) < finish := by
  have hu := scanIndex_upper total accum start
    ((runSlice offsets start finish).map UInt8.toNat)
  simp only [List.length_map] at hu
  have hb := runSlice_index_budget offsets start finish hstart hfinish
  omega

theorem scanIndex_lt_storage (total accum : Nat) (offsets : List UInt8)
    (start finish : Nat) (hstart : start < finish)
    (hfinish : finish ≤ offsets.length) :
    scanIndex total accum start ((runSlice offsets start finish).map UInt8.toNat) <
      offsets.length := by
  have h := scanIndex_lt_finish total accum offsets start finish hstart hfinish
  omega

/-- Word subtraction, the `usize` initial index, and the bounded byte scan
jointly refine the arithmetic run model. The index bound is portable to both
32-bit and 64-bit `usize`; it does not depend on the build host's pointer size. -/
theorem selectedLookup_eq_runLookup (needle previous : UInt32) (start finish : Nat)
    (offsets : List UInt8) (hprevious : previous ≤ needle)
    (hstart : start < finish) (hfinish : finish ≤ offsets.length)
    (hstorage : offsets.length ≤ 2048) :
    selectedLookup needle previous start finish offsets =
      runLookup (needle.toNat - previous.toNat) start
        ((runSlice offsets start finish).map UInt8.toNat) := by
  have hstart32 : start < 4294967296 := by omega
  have hindex : (USize.ofNat start).toNat = start :=
    USize.toNat_ofNat_of_lt_32 hstart32
  have hbudget := runSlice_index_budget offsets start finish hstart hfinish
  have hi : (USize.ofNat start).toNat + (runSlice offsets start finish).length <
      2 ^ 32 := by
    rw [hindex]
    change start + (runSlice offsets start finish).length < 4294967296
    omega
  unfold selectedLookup
  rw [runLookupWord_eq _ _ _ (runSlice_short offsets start finish hstorage) hi,
    UInt32.toNat_sub_of_le _ _ hprevious, hindex]

/-- Universal boundary-count semantics of one source-selected run. Equality
at a boundary advances the parity, and repeated/zero boundaries are retained. -/
theorem selectedLookup_eq_boundaryCount (needle previous : UInt32) (start finish : Nat)
    (offsets : List UInt8) (hprevious : previous ≤ needle)
    (hstart : start < finish) (hfinish : finish ≤ offsets.length)
    (hstorage : offsets.length ≤ 2048) :
    selectedLookup needle previous start finish offsets =
      decide ((start + crossedCount needle.toNat
        (prefixSums previous.toNat ((runSlice offsets start finish).map UInt8.toNat))) % 2 = 1) := by
  rw [selectedLookup_eq_runLookup _ _ _ _ _ hprevious hstart hfinish hstorage]
  exact runLookup_absolute _ _ _ _ (UInt32.le_iff_toNat_le.mp hprevious)

theorem runSlice_one_slot (offsets : List UInt8) (start : Nat) :
    runSlice offsets start (start + 1) = [] := by
  simp [runSlice]

/-- A one-slot run performs zero byte reads, exactly as `0..(length - 1)`. -/
theorem selectedLookup_one_slot (needle previous : UInt32) (start : Nat)
    (offsets : List UInt8) :
    selectedLookup needle previous start (start + 1) offsets =
      decide ((USize.ofNat start) % 2 = 1) := by
  simp only [selectedLookup, runSlice_one_slot, runLookupWord, scanIndexWord]

end RegexRel.RustUnicodeRun
