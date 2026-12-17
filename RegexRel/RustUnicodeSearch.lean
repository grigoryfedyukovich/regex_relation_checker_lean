module

public import RegexRel.RustBinarySearchOrder
public import RegexRel.RustBinarySearchWord
public import RegexRel.RustUnicodeTables

@[expose] public section

/-!
# Binary search instantiated on the concrete Unicode headers

This closes the search-selection step left explicit in Stage32. A source-shaped
unsigned comparator and `USize` loop select exactly the first-greater shifted
header. Closed table facts discharge ordering, length and sentinel obligations.
The resulting lookup equals the existing partition model and expanded parity.
-/

namespace RegexRel.RustUnicodeSearch

open RustUnicodeTables (Table Family familyTable packedHeaders)

def compare32 (left right : UInt32) : Ordering :=
  if left < right then .lt else if left = right then .eq else .gt

theorem compare32_eq_compare (left right : UInt32) :
    compare32 left right = compare left.toNat right.toNat := by
  unfold compare32
  split
  · rename_i h
    exact (Nat.compare_eq_lt.mpr (UInt32.lt_iff_toNat_lt.mp h)).symm
  · rename_i hlt
    split
    · rename_i heq
      subst right
      simp
    · rename_i hne
      have hn : left.toNat ≠ right.toNat := fun h => hne (UInt32.toNat_inj.mp h)
      have hl : ¬ left.toNat < right.toNat := fun h => hlt (UInt32.lt_iff_toNat_lt.mpr h)
      exact (Nat.compare_eq_gt.mpr (by omega)).symm

def headerKeys (headers : List UInt32) : List Nat :=
  headers.map (fun header => (RustUnicodeHeader.searchKey header).toNat)

def headerComparator (headers : List UInt32) (needle : Nat) (index : USize) : Ordering :=
  compare32 (RustUnicodeHeader.searchKey (headers.getD index.toNat 0))
    (RustUnicodeHeader.queryKey needle)

theorem comparator_projection (headers : List UInt32) (needle index : Nat)
    (hlength : headers.length < USize.size) (hindex : index < headers.length) :
    headerComparator headers needle (USize.ofNat index) =
      RustBinarySearchOrder.comparator (headerKeys headers)
        (RustUnicodeHeader.queryKey needle).toNat index := by
  have hcast : (USize.ofNat index).toNat = index :=
    USize.toNat_ofNat_of_lt' (lt_trans hindex hlength)
  simp only [headerComparator, hcast, compare32_eq_compare,
    RustBinarySearchOrder.comparator, headerKeys]
  rw [RustBinarySearchOrder.getD_map_in_bounds headers _ 0 index hindex]

theorem headerKeys_sorted (headers : List UInt32)
    (hsorted : headers.Pairwise (fun left right =>
      RustUnicodeHeader.searchKey left < RustUnicodeHeader.searchKey right)) :
    (headerKeys headers).Pairwise (· ≤ ·) := by
  rw [headerKeys, List.pairwise_map]
  exact hsorted.imp (fun h => Nat.le_of_lt (UInt32.lt_iff_toNat_lt.mp h))

theorem boundary_eq_partition (headers : List UInt32) (needle : Nat) :
    RustBinarySearchOrder.boundary (headerKeys headers)
        (RustUnicodeHeader.queryKey needle).toNat =
      RustUnicodeHeader.partitionByKey headers needle := by
  rw [headerKeys, RustBinarySearchOrder.boundary_map]
  simp only [RustUnicodeHeader.partitionByKey, UInt32.le_iff_toNat_le]

/-- The source `Ok(index) => index + 1; Err(index) => index` adjustment. -/
def selectedIndex (headers : List UInt32) (needle : Nat) : USize :=
  RustBinarySearchWord.after
    (RustBinarySearchWord.search (headerComparator headers needle) (USize.ofNat headers.length))

/-- The exact unsigned search and found-index increment implement the
independent first-greater partition. Only in-bounds comparator values matter. -/
theorem selectedIndex_toNat (headers : List UInt32) (needle : Nat)
    (hsorted : headers.Pairwise (fun left right =>
      RustUnicodeHeader.searchKey left < RustUnicodeHeader.searchKey right))
    (hlength : headers.length < USize.size) :
    (selectedIndex headers needle).toNat =
      RustUnicodeHeader.partitionByKey headers needle := by
  have hcast : (USize.ofNat headers.length).toNat = headers.length :=
    USize.toNat_ofNat_of_lt' hlength
  have hcmp := RustBinarySearch.search_congr
    (fun index => headerComparator headers needle (USize.ofNat index))
    (RustBinarySearchOrder.comparator (headerKeys headers)
      (RustUnicodeHeader.queryKey needle).toNat) headers.length
    (fun index hindex => comparator_projection headers needle index hlength hindex)
  unfold selectedIndex
  rw [RustBinarySearchWord.after_search_toNat, hcast, hcmp]
  have horder := RustBinarySearchOrder.after_search_eq_boundary
    (headerKeys headers) (RustUnicodeHeader.queryKey needle).toNat
    (headerKeys_sorted headers hsorted)
  simpa only [RustBinarySearchOrder.search, headerKeys, List.length_map,
    ← boundary_eq_partition headers needle] using horder

/-- Every midpoint and final comparison reads an actual header. This property
needs a representable length, but does not need sortedness or a query bound. -/
theorem comparison_index_lt (headers : List UInt32) (needle : Nat) (index : USize)
    (hlength : headers.length < USize.size)
    (hmem : index ∈ RustBinarySearchWord.searchProbes
      (headerComparator headers needle) (USize.ofNat headers.length)) :
    index.toNat < headers.length := by
  have h := RustBinarySearchWord.mem_searchProbes_lt _ _ index hmem
  simpa only [USize.toNat_ofNat_of_lt' hlength] using h

/-- Closed representability facts for the four literal header arrays. -/
theorem family_headers_fit (family : Family) :
    (packedHeaders (familyTable family)).length < USize.size := by
  have hsize := USize.le_size
  change 4294967296 ≤ USize.size at hsize
  simp only [packedHeaders, List.length_map]
  cases family with
  | formatControl =>
      change RustUnicodeTables.cf.headerPairs.length < USize.size
      rw [RustUnicodeTables.cf_dimensions.1]
      omega
  | unassignedPlanes03 =>
      change RustUnicodeTables.cnPlanes03.headerPairs.length < USize.size
      rw [RustUnicodeTables.cnPlanes03_dimensions.1]
      omega
  | defaultIgnorable =>
      change RustUnicodeTables.defaultIgnorable.headerPairs.length < USize.size
      rw [RustUnicodeTables.defaultIgnorable_dimensions.1]
      omega
  | graphemeExtend =>
      change RustUnicodeTables.graphemeExtend.headerPairs.length < USize.size
      rw [RustUnicodeTables.graphemeExtend_dimensions.1]
      omega

theorem concrete_selectedIndex_toNat (family : Family) (needle : Nat) :
    (selectedIndex (packedHeaders (familyTable family)) needle).toNat =
      RustUnicodeTables.selectedIndex (familyTable family) needle :=
  selectedIndex_toNat _ needle
    (RustUnicodeTables.packed_searchKeys_strict _ (RustUnicodeTables.familyTable_valid family))
    (family_headers_fit family)

/-- The concrete sentinel makes the adjusted result a valid selected header
for every integer code point in range, including surrogate integers. -/
theorem concrete_selectedIndex_lt (family : Family) (needle : Nat)
    (hneedle : needle ≤ 0x10FFFF) :
    (selectedIndex (packedHeaders (familyTable family)) needle).toNat <
      (packedHeaders (familyTable family)).length := by
  rw [concrete_selectedIndex_toNat]
  simpa only [packedHeaders, List.length_map] using
    RustUnicodeTables.concrete_selectedIndex_lt family needle hneedle

theorem concrete_selected_run_valid (family : Family) (needle : Nat)
    (hneedle : needle ≤ 0x10FFFF) :
    RustUnicodeTables.RunValid (familyTable family)
      (selectedIndex (packedHeaders (familyTable family)) needle).toNat := by
  rw [concrete_selectedIndex_toNat]
  exact RustUnicodeTables.concrete_selected_run_valid family needle hneedle

/-- Packed unsigned search followed by the already verified unsigned byte scan. -/
def binaryLookup (table : Table) (needle : UInt32) : Bool :=
  let index := (selectedIndex (packedHeaders table) needle.toNat).toNat
  RustUnicodeRun.selectedLookup needle
    (UInt32.ofNat (RustUnicodeTables.runPrevious table index))
    (RustUnicodeTables.runStart table index) (RustUnicodeTables.runStop table index)
    (RustUnicodeTables.byteOffsets table)

theorem binaryLookup_eq_partitionLookup (table : Table)
    (hvalid : RustUnicodeTables.Valid table)
    (hlength : (packedHeaders table).length < USize.size) (needle : UInt32) :
    binaryLookup table needle = RustUnicodeTables.partitionLookup table needle := by
  unfold binaryLookup RustUnicodeTables.partitionLookup
  rw [selectedIndex_toNat _ _
    (RustUnicodeTables.packed_searchKeys_strict table hvalid) hlength]
  rfl

theorem concrete_binaryLookup_eq_partitionLookup (family : Family) (needle : UInt32) :
    binaryLookup (familyTable family) needle =
      RustUnicodeTables.partitionLookup (familyTable family) needle :=
  binaryLookup_eq_partitionLookup _ (RustUnicodeTables.familyTable_valid family)
    (family_headers_fit family) needle

/-- End-to-end equality: the pinned binary-search loop, packed header selection,
unsigned run scan, and direct parity on all expanded boundaries. All table
layout, ordering, length and sentinel obligations are closed theorems. -/
theorem concrete_binaryLookup_eq_expanded (family : Family) (needle : UInt32)
    (hneedle : needle.toNat ≤ 0x10FFFF) :
    binaryLookup (familyTable family) needle =
      decide (RustUnicodeLookup.crossedCount needle.toNat
        (RustUnicodeDecompress.expandRuns 0
          (RustUnicodeTables.decodedRuns (familyTable family))) % 2 = 1) := by
  rw [concrete_binaryLookup_eq_partitionLookup]
  exact RustUnicodeTables.concrete_partitionLookup_eq_expanded family needle hneedle

end RegexRel.RustUnicodeSearch
