module

public import RegexRel.RustUnicodeHeader
public import RegexRel.RustUnicodeLookup
public import RegexRel.RustUnicodeRun
public import RegexRel.RustUnicodeDecompress
public import Init.Data.List.Pairwise
public import Init.Data.List.TakeDrop

@[expose] public section

/-!
# Literal Unicode 17 compressed tables and checked structural contracts

The four pairs/byte lists below are exact numerical transcriptions of Rust
1.99.1's `core/unicode/unicode_data.rs`. Header words are built with the actual
UInt32 packer, and bytes with UInt8 constructors. Kernel certificates check
field widths, strict header orders, a decoded boundary sentinel, storage
bounds, and every selected run's shape. No Unicode scalar truth table is used.

The source binary-search trace and an independent Unicode Character Database
classification theorem are separate obligations. These certificates provide
concrete, closed premises for the proved header and bounded-run arithmetic.
-/

namespace RegexRel.RustUnicodeTables

structure Table where
  headerPairs : List (Nat × Nat)
  offsets : List Nat

def packedHeaders (table : Table) : List UInt32 :=
  table.headerPairs.map (fun entry => RustUnicodeHeader.pack entry.1 entry.2)

def byteOffsets (table : Table) : List UInt8 := table.offsets.map UInt8.ofNat

def runStart (table : Table) (index : Nat) : Nat :=
  (table.headerPairs.getD index (0, 0)).1

def runBoundary (table : Table) (index : Nat) : Nat :=
  (table.headerPairs.getD index (0, 0)).2

def runStop (table : Table) (index : Nat) : Nat :=
  if index + 1 < table.headerPairs.length then runStart table (index + 1)
  else table.offsets.length

def runPrevious (table : Table) (index : Nat) : Nat :=
  if index = 0 then 0 else runBoundary table (index - 1)

/-- Exactly the `length - 1` bytes available to the source loop. -/
def runBody (table : Table) (index : Nat) : List Nat :=
  (table.offsets.drop (runStart table index)).take
    (runStop table index - runStart table index - 1)

def RunValid (table : Table) (index : Nat) : Prop :=
  runStart table index < runStop table index ∧
  runStop table index ≤ table.offsets.length ∧
  (runBody table index).length = runStop table index - runStart table index - 1 ∧
  runPrevious table index + (runBody table index).sum < runBoundary table index ∧
  (∀ offset ∈ runBody table index, 0 < offset) ∧
  table.offsets.getD (runStop table index - 1) 1 = 0

instance (table : Table) (index : Nat) : Decidable (RunValid table index) := by
  unfold RunValid
  infer_instance

structure Valid (table : Table) : Prop where
  nonempty : table.headerPairs ≠ []
  fields : ∀ entry ∈ table.headerPairs,
    entry.1 < 2048 ∧ entry.2 < 2097152 ∧ entry.1 < table.offsets.length
  starts : table.headerPairs.Pairwise (fun left right => left.1 < right.1)
  boundaries : table.headerPairs.Pairwise (fun left right => left.2 < right.2)
  firstStart : runStart table 0 = 0
  lastBoundary : 0x10FFFF < (table.headerPairs.getLastD (0, 0)).2
  sentinel : ∃ entry ∈ table.headerPairs, 0x10FFFF < entry.2
  storage : table.offsets.length ≤ 2048
  bytes : ∀ offset ∈ table.offsets, offset < 256
  runs : ∀ index : Fin table.headerPairs.length, RunValid table index.val

theorem packed_fields (table : Table) (hvalid : Valid table)
    (entry : Nat × Nat) (hentry : entry ∈ table.headerPairs) :
    RustUnicodeHeader.startIndex (RustUnicodeHeader.pack entry.1 entry.2) = entry.1 ∧
      RustUnicodeHeader.prefixSum (RustUnicodeHeader.pack entry.1 entry.2) = entry.2 := by
  have hb := hvalid.fields entry hentry
  exact ⟨RustUnicodeHeader.startIndex_pack _ _ hb.1 hb.2.1,
    RustUnicodeHeader.prefixSum_pack _ _ hb.1 hb.2.1⟩

theorem packed_getD_fields (table : Table) (hvalid : Valid table) (index : Nat) :
    RustUnicodeHeader.startIndex ((packedHeaders table)[index]?.getD 0) =
      runStart table index ∧
    RustUnicodeHeader.prefixSum ((packedHeaders table)[index]?.getD 0) =
      runBoundary table index := by
  cases hentry : table.headerPairs[index]? with
  | none =>
      simp [packedHeaders, runStart, runBoundary, List.getD_eq_getElem?_getD,
        hentry, RustUnicodeHeader.startIndex, RustUnicodeHeader.prefixSum]
  | some entry =>
      simpa only [packedHeaders, List.getElem?_map, hentry, Option.map_some,
        Option.getD_some, runStart, runBoundary, List.getD_eq_getElem?_getD] using
        packed_fields table hvalid entry (List.mem_of_getElem? hentry)

theorem byteOffsets_toNat (table : Table) (hvalid : Valid table) :
    (byteOffsets table).map UInt8.toNat = table.offsets := by
  simp only [byteOffsets, List.map_map]
  have hmap : table.offsets.map (fun value => (UInt8.ofNat value).toNat) =
      table.offsets.map id := by
    apply List.map_congr_left
    intro value hvalue
    exact UInt8.toNat_ofNat_of_lt' (hvalid.bytes value hvalue)
  simpa only [List.map_id, Function.comp_def] using hmap

theorem packed_searchKeys_strict (table : Table) (hvalid : Valid table) :
    (packedHeaders table).Pairwise (fun left right =>
      RustUnicodeHeader.searchKey left < RustUnicodeHeader.searchKey right) := by
  rw [packedHeaders, List.pairwise_map]
  apply List.Pairwise.imp_of_mem (p := hvalid.boundaries)
  intro left right hleft hright hlt
  rw [RustUnicodeHeader.searchKey_lt_iff,
    (packed_fields table hvalid left hleft).2,
    (packed_fields table hvalid right hright).2]
  exact hlt

theorem packed_decoded_sentinel (table : Table) (hvalid : Valid table)
    (needle : Nat) (hneedle : needle ≤ 0x10FFFF) :
    ∃ header ∈ packedHeaders table, needle < RustUnicodeHeader.prefixSum header := by
  obtain ⟨entry, hentry, hsentinel⟩ := hvalid.sentinel
  refine ⟨RustUnicodeHeader.pack entry.1 entry.2,
    List.mem_map.mpr ⟨entry, hentry, rfl⟩, ?_⟩
  rw [(packed_fields table hvalid entry hentry).2]
  omega

def selectedIndex (table : Table) (needle : Nat) : Nat :=
  RustUnicodeHeader.partitionByKey (packedHeaders table) needle

theorem selectedIndex_lt (table : Table) (hvalid : Valid table)
    (needle : Nat) (hneedle : needle ≤ 0x10FFFF) :
    selectedIndex table needle < table.headerPairs.length := by
  unfold selectedIndex
  rw [RustUnicodeHeader.partitionByKey_eq _ _ (by omega)]
  have h := RustUnicodeHeader.partitionByPrefix_lt_of_sentinel
    (packedHeaders table) needle (packed_decoded_sentinel table hvalid needle hneedle)
  simpa only [packedHeaders, List.length_map] using h

theorem selected_run_valid (table : Table) (hvalid : Valid table)
    (needle : Nat) (hneedle : needle ≤ 0x10FFFF) :
    RunValid table (selectedIndex table needle) :=
  hvalid.runs ⟨_, selectedIndex_lt table hvalid needle hneedle⟩

theorem selected_previous_le (table : Table) (hvalid : Valid table)
    (needle : Nat) (hneedle : needle ≤ 0x10FFFF) :
    runPrevious table (selectedIndex table needle) ≤ needle := by
  have hindex : selectedIndex table needle =
      RustUnicodeHeader.partitionByPrefix (packedHeaders table) needle :=
    RustUnicodeHeader.partitionByKey_eq _ _ (by omega)
  have h := RustUnicodeHeader.previousPrefix_le (packedHeaders table) needle
  unfold RustUnicodeHeader.previousPrefix at h
  rw [← hindex] at h
  unfold runPrevious
  by_cases hzero : selectedIndex table needle = 0
  · simp [hzero]
  · simp only [hzero, ite_false] at h ⊢
    rw [(packed_getD_fields table hvalid _).2] at h
    exact h

theorem runSlice_toNat (table : Table) (hvalid : Valid table) (index : Nat) :
    (RustUnicodeRun.runSlice (byteOffsets table) (runStart table index)
      (runStop table index)).map UInt8.toNat = runBody table index := by
  simp only [RustUnicodeRun.runSlice, runBody, List.map_take, List.map_drop]
  rw [byteOffsets_toNat table hvalid]

/-- A closed table certificate supplies all byte and index bounds. The only
query premise is the semantic ordering needed for unsigned subtraction. -/
theorem valid_run_word_eq_boundaryCount (table : Table) (hvalid : Valid table)
    (index : Fin table.headerPairs.length) (needle : UInt32)
    (hprevious : runPrevious table index.val ≤ needle.toNat) :
    RustUnicodeRun.selectedLookup needle (UInt32.ofNat (runPrevious table index.val))
      (runStart table index.val) (runStop table index.val) (byteOffsets table) =
      decide ((runStart table index.val + RustUnicodeLookup.crossedCount needle.toNat
        (RustUnicodeLookup.prefixSums (runPrevious table index.val)
          (runBody table index.val))) % 2 = 1) := by
  have hr := hvalid.runs index
  have hp : (UInt32.ofNat (runPrevious table index.val)).toNat =
      runPrevious table index.val :=
    UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hprevious (UInt32.toNat_lt needle))
  have hpword : UInt32.ofNat (runPrevious table index.val) ≤ needle := by
    rw [UInt32.le_iff_toNat_le, hp]
    exact hprevious
  have hfinish : runStop table index.val ≤ (byteOffsets table).length := by
    simpa only [byteOffsets, List.length_map] using hr.2.1
  have hstorage : (byteOffsets table).length ≤ 2048 := by
    simpa only [byteOffsets, List.length_map] using hvalid.storage
  rw [RustUnicodeRun.selectedLookup_eq_boundaryCount _ _ _ _ _ hpword hr.1
    hfinish hstorage, hp, runSlice_toNat table hvalid]

/-- Concrete header partition, source byte slice, and machine-word loop.
The partition is the first-greater specification of binary search. -/
def partitionLookup (table : Table) (needle : UInt32) : Bool :=
  let index := selectedIndex table needle.toNat
  RustUnicodeRun.selectedLookup needle (UInt32.ofNat (runPrevious table index))
    (runStart table index) (runStop table index) (byteOffsets table)

theorem partitionLookup_eq_boundaryCount (table : Table) (hvalid : Valid table)
    (needle : UInt32) (hneedle : needle.toNat ≤ 0x10FFFF) :
    partitionLookup table needle =
      decide ((runStart table (selectedIndex table needle.toNat) +
        RustUnicodeLookup.crossedCount needle.toNat
          (RustUnicodeLookup.prefixSums
            (runPrevious table (selectedIndex table needle.toNat))
            (runBody table (selectedIndex table needle.toNat)))) % 2 = 1) := by
  exact valid_run_word_eq_boundaryCount table hvalid
    ⟨_, selectedIndex_lt table hvalid needle.toNat hneedle⟩ needle
    (selected_previous_le table hvalid needle.toNat hneedle)

theorem partitionLookup_eq_runLookup (table : Table) (hvalid : Valid table)
    (needle : UInt32) (hneedle : needle.toNat ≤ 0x10FFFF) :
    partitionLookup table needle =
      RustUnicodeLookup.runLookup
        (needle.toNat - runPrevious table (selectedIndex table needle.toNat))
        (runStart table (selectedIndex table needle.toNat))
        (runBody table (selectedIndex table needle.toNat)) := by
  rw [partitionLookup_eq_boundaryCount table hvalid needle hneedle]
  symm
  exact RustUnicodeLookup.runLookup_absolute _ _ _ _
    (selected_previous_le table hvalid needle.toNat hneedle)

/-- Decode the exact source slices, retaining their absolute header bounds. -/
def decodedRuns (table : Table) : List RustUnicodeDecompress.Run :=
  (List.range table.headerPairs.length).map (fun index =>
    ⟨runBoundary table index, runBody table index⟩)

structure DecodedValid (table : Table) : Prop where
  wellFormed : RustUnicodeDecompress.WellFormed 0 (decodedRuns table)
  lengths : (decodedRuns table).length = table.headerPairs.length
  limits : (decodedRuns table).map (fun run => run.limit) = table.headerPairs.map Prod.snd
  storage : RustUnicodeDecompress.storedLength (decodedRuns table) = table.offsets.length
  reconstruct : (decodedRuns table).flatMap (fun run => run.offsets ++ [0]) = table.offsets
  atIndex : ∀ index : Fin table.headerPairs.length,
    ((decodedRuns table).getD index.val ⟨0, []⟩).limit = runBoundary table index.val ∧
    ((decodedRuns table).getD index.val ⟨0, []⟩).offsets = runBody table index.val ∧
    RustUnicodeDecompress.storedLength ((decodedRuns table).take index.val) =
      runStart table index.val ∧
    (if index.val = 0 then 0 else
      ((decodedRuns table).getD (index.val - 1) ⟨0, []⟩).limit) =
      runPrevious table index.val

theorem selectedIndex_eq_partitionIndex (table : Table) (hvalid : Valid table)
    (hdecoded : DecodedValid table) (needle : Nat) (hneedle : needle ≤ 0x10FFFF) :
    selectedIndex table needle =
      RustUnicodeDecompress.partitionIndex needle (decodedRuns table) := by
  have hpairs : (packedHeaders table).map RustUnicodeHeader.prefixSum =
      table.headerPairs.map Prod.snd := by
    simp only [packedHeaders, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro entry hentry
    exact (packed_fields table hvalid entry hentry).2
  have hm :
      (((packedHeaders table).map RustUnicodeHeader.prefixSum).takeWhile
        (fun boundary => decide (boundary ≤ needle))).length =
      (((decodedRuns table).map (fun run => run.limit)).takeWhile
        (fun boundary => decide (boundary ≤ needle))).length := by
    rw [hpairs, hdecoded.limits]
  unfold selectedIndex
  rw [RustUnicodeHeader.partitionByKey_eq _ _ (by omega)]
  simpa only [RustUnicodeHeader.partitionByPrefix, RustUnicodeDecompress.partitionIndex,
    List.takeWhile_map, List.length_map, Function.comp_def] using hm

theorem lookupRuns_eq_partitionLookup (table : Table) (hvalid : Valid table)
    (hdecoded : DecodedValid table) (needle : UInt32)
    (hneedle : needle.toNat ≤ 0x10FFFF) :
    RustUnicodeDecompress.lookupRuns needle.toNat 0 0 (decodedRuns table) =
      some (partitionLookup table needle) := by
  have hindex := selectedIndex_eq_partitionIndex table hvalid hdecoded needle.toNat hneedle
  have hi := selectedIndex_lt table hvalid needle.toNat hneedle
  have ha := hdecoded.atIndex ⟨selectedIndex table needle.toNat, hi⟩
  have hselected : RustUnicodeDecompress.partitionIndex needle.toNat (decodedRuns table) <
      (decodedRuns table).length := by
    rw [← hindex, hdecoded.lengths]
    exact hi
  have hp : RustUnicodeDecompress.previousBase 0 (decodedRuns table)
      (selectedIndex table needle.toNat) =
      runPrevious table (selectedIndex table needle.toNat) := by
    change (if selectedIndex table needle.toNat = 0 then 0 else
      ((decodedRuns table).getD (selectedIndex table needle.toNat - 1) ⟨0, []⟩).limit) = _
    exact ha.2.2.2
  have hb : ((decodedRuns table).getD (selectedIndex table needle.toNat) default).offsets =
      runBody table (selectedIndex table needle.toNat) := ha.2.1
  have hs : RustUnicodeDecompress.storedLength
      ((decodedRuns table).take (selectedIndex table needle.toNat)) =
      runStart table (selectedIndex table needle.toNat) := ha.2.2.1
  have hlookup := RustUnicodeDecompress.lookupRuns_eq_indexed needle.toNat 0 0
    (decodedRuns table) hselected
  rw [← hindex] at hlookup
  simp only [Nat.zero_add, hp, hb, hs] at hlookup
  rw [partitionLookup_eq_runLookup table hvalid needle hneedle]
  exact hlookup

/-- Rust module `cf`: 11 headers and 43 bytes. -/
def cf : Table where
  headerPairs := [
    (0, 1536), (3, 2192), (11, 6158), (15, 8203),
    (17, 65279), (25, 69821), (29, 78896), (33, 113824),
    (35, 119155), (37, 917505), (39, 2031744) ]
  offsets := [
    173, 1, 0, 6, 22, 1, 192, 1, 49, 1, 0, 2, 80, 1, 0, 1, 0, 5, 26, 5, 49, 5, 1, 10,
    0, 1, 249, 3, 0, 1, 15, 1, 0, 16, 0, 4, 0, 8, 0, 1, 30, 96, 0 ]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cf_valid : Valid cf := by
  constructor <;> decide

theorem cf_dimensions :
    cf.headerPairs.length = 11 ∧ cf.offsets.length = 43 := by decide

/-- Rust module `cn_planes_0_3`: 54 headers and 1461 bytes. -/
def cnPlanes03 : Table where
  headerPairs := [
    (0, 888), (1, 1328), (11, 1806), (25, 4681),
    (325, 5789), (365, 7958), (445, 9258), (491, 11124),
    (495, 11508), (497, 42125), (549, 42540), (553, 55204),
    (605, 64110), (611, 64976), (629, 67383), (735, 74650),
    (1067, 77712), (1074, 78934), (1077, 82939), (1079, 83527),
    (1081, 90368), (1082, 92160), (1084, 92729), (1085, 93504),
    (1108, 101590), (1127, 110576), (1132, 110883), (1139, 111356),
    (1149, 113664), (1150, 117760), (1160, 118452), (1163, 120486),
    (1227, 120780), (1229, 121484), (1231, 122624), (1236, 123536),
    (1262, 124112), (1268, 126065), (1298, 126976), (1370, 128729),
    (1395, 129624), (1423, 131072), (1444, 173792), (1445, 178206),
    (1447, 183982), (1449, 191457), (1451, 192094), (1453, 194560),
    (1454, 195102), (1455, 196608), (1456, 201547), (1457, 210042),
    (1459, 262142), (1460, 1376254) ]
  offsets := [
    0, 2, 6, 4, 7, 1, 1, 1, 20, 1, 0, 1, 38, 2, 50, 2, 3, 1, 55, 8, 27, 4, 6, 11,
    0, 1, 60, 2, 101, 14, 59, 2, 49, 2, 15, 1, 28, 2, 1, 1, 11, 5, 34, 5, 237, 1, 8, 2,
    2, 2, 22, 1, 7, 1, 1, 3, 4, 2, 9, 2, 2, 2, 4, 8, 1, 4, 2, 1, 5, 2, 25, 2,
    3, 1, 6, 4, 2, 2, 22, 1, 7, 1, 2, 1, 2, 1, 2, 2, 1, 1, 5, 4, 2, 2, 3, 3,
    1, 7, 4, 1, 1, 7, 17, 10, 3, 1, 9, 1, 3, 1, 22, 1, 7, 1, 2, 1, 5, 2, 10, 1,
    3, 1, 3, 2, 1, 15, 4, 2, 12, 7, 7, 1, 3, 1, 8, 2, 2, 2, 22, 1, 7, 1, 2, 1,
    5, 2, 9, 2, 2, 2, 3, 7, 3, 4, 2, 1, 5, 2, 18, 10, 2, 1, 6, 3, 3, 1, 4, 3,
    2, 1, 1, 1, 2, 3, 2, 3, 3, 3, 12, 4, 5, 3, 3, 1, 4, 2, 1, 6, 1, 14, 21, 5,
    13, 1, 3, 1, 23, 1, 16, 2, 9, 1, 3, 1, 4, 7, 2, 1, 3, 1, 2, 2, 4, 2, 10, 7,
    22, 1, 3, 1, 23, 1, 10, 1, 5, 2, 9, 1, 3, 1, 4, 7, 2, 5, 3, 1, 4, 2, 10, 1,
    3, 12, 13, 1, 3, 1, 51, 1, 3, 1, 6, 4, 16, 2, 26, 1, 3, 1, 18, 3, 24, 1, 9, 1,
    1, 2, 7, 3, 1, 4, 6, 1, 1, 1, 8, 6, 10, 2, 3, 12, 58, 4, 29, 37, 2, 1, 1, 1,
    5, 1, 24, 1, 1, 1, 23, 2, 5, 1, 1, 1, 7, 1, 10, 2, 4, 32, 72, 1, 36, 4, 39, 1,
    36, 1, 15, 1, 13, 37, 198, 1, 1, 5, 1, 2, 0, 1, 4, 2, 7, 1, 1, 1, 4, 2, 41, 1,
    4, 2, 33, 1, 4, 2, 7, 1, 1, 1, 4, 2, 15, 1, 57, 1, 4, 2, 67, 2, 32, 3, 26, 6,
    86, 2, 6, 2, 0, 3, 89, 7, 22, 9, 24, 9, 20, 12, 13, 1, 3, 1, 2, 12, 94, 2, 10, 6,
    10, 6, 26, 6, 89, 7, 43, 5, 70, 10, 31, 1, 12, 4, 12, 4, 1, 3, 42, 2, 5, 11, 44, 4,
    26, 6, 11, 3, 62, 2, 65, 1, 29, 2, 11, 6, 10, 6, 14, 2, 46, 2, 12, 20, 77, 1, 166, 8,
    60, 3, 15, 3, 62, 5, 43, 2, 11, 8, 43, 5, 0, 2, 6, 2, 38, 2, 6, 2, 8, 1, 1, 1,
    1, 1, 1, 1, 31, 2, 53, 1, 15, 1, 14, 2, 6, 1, 19, 2, 3, 1, 9, 1, 101, 1, 12, 2,
    27, 1, 13, 3, 34, 14, 33, 15, 140, 4, 0, 22, 11, 21, 0, 2, 0, 5, 45, 1, 1, 5, 1, 2,
    56, 7, 2, 14, 24, 9, 7, 1, 7, 1, 7, 1, 7, 1, 7, 1, 7, 1, 7, 1, 7, 1, 126, 34,
    26, 1, 89, 12, 214, 26, 80, 1, 86, 2, 103, 5, 43, 1, 94, 1, 86, 9, 48, 1, 0, 3, 55, 9,
    0, 20, 184, 8, 221, 20, 60, 3, 10, 6, 56, 8, 70, 8, 12, 6, 116, 11, 30, 3, 78, 1, 11, 4,
    33, 1, 55, 9, 14, 2, 10, 2, 103, 24, 28, 10, 6, 2, 6, 2, 6, 9, 7, 1, 7, 1, 60, 4,
    126, 2, 10, 6, 0, 12, 23, 4, 49, 4, 0, 2, 106, 38, 7, 12, 5, 5, 26, 1, 5, 1, 1, 1,
    2, 1, 2, 1, 0, 32, 42, 6, 51, 1, 19, 1, 4, 4, 5, 1, 135, 2, 1, 1, 190, 3, 6, 2,
    6, 2, 6, 2, 3, 3, 7, 1, 7, 10, 5, 2, 12, 1, 26, 1, 19, 1, 2, 1, 15, 2, 14, 34,
    123, 5, 3, 4, 45, 3, 88, 1, 13, 3, 1, 47, 46, 130, 29, 3, 49, 15, 28, 4, 36, 9, 30, 5,
    43, 5, 30, 1, 37, 4, 14, 42, 158, 2, 10, 6, 36, 4, 36, 4, 40, 8, 52, 11, 12, 1, 15, 1,
    7, 1, 2, 1, 11, 1, 15, 1, 7, 1, 2, 3, 52, 12, 0, 9, 22, 10, 8, 24, 6, 1, 42, 1,
    9, 69, 6, 2, 1, 1, 44, 1, 2, 3, 1, 2, 23, 1, 72, 8, 9, 48, 19, 1, 2, 5, 33, 3,
    27, 5, 27, 38, 56, 4, 20, 2, 50, 1, 2, 5, 8, 1, 3, 1, 29, 2, 3, 4, 10, 7, 9, 7,
    64, 32, 39, 4, 12, 9, 54, 3, 29, 2, 27, 5, 26, 7, 4, 12, 7, 80, 73, 55, 51, 13, 51, 7,
    46, 8, 10, 6, 38, 3, 29, 8, 2, 208, 31, 1, 42, 1, 3, 2, 2, 16, 6, 8, 9, 33, 46, 8,
    42, 22, 26, 38, 28, 20, 23, 9, 78, 4, 36, 9, 68, 10, 1, 2, 25, 7, 10, 6, 53, 1, 18, 8,
    39, 9, 96, 1, 20, 11, 18, 1, 47, 62, 7, 1, 1, 1, 4, 1, 15, 1, 11, 6, 59, 5, 10, 6,
    4, 1, 8, 2, 2, 2, 22, 1, 7, 1, 2, 1, 5, 1, 10, 2, 2, 2, 3, 2, 1, 6, 1, 5,
    7, 2, 7, 3, 5, 11, 10, 1, 1, 2, 1, 1, 38, 1, 10, 1, 1, 2, 1, 1, 4, 1, 10, 1,
    2, 8, 2, 29, 92, 1, 5, 30, 72, 8, 10, 166, 54, 2, 38, 34, 69, 11, 10, 6, 13, 19, 58, 6,
    10, 6, 20, 28, 27, 2, 15, 4, 23, 185, 60, 100, 83, 12, 8, 2, 1, 2, 8, 1, 2, 1, 30, 1,
    2, 2, 12, 9, 10, 70, 8, 2, 46, 2, 11, 27, 72, 8, 83, 13, 73, 7, 10, 86, 8, 88, 34, 14,
    10, 6, 9, 1, 45, 1, 14, 10, 29, 3, 32, 2, 22, 1, 14, 73, 7, 1, 2, 1, 44, 3, 1, 1,
    2, 1, 9, 8, 10, 6, 6, 1, 2, 1, 37, 1, 2, 1, 6, 7, 10, 6, 44, 4, 10, 246, 25, 7,
    17, 1, 41, 3, 29, 85, 1, 15, 50, 13, 0, 102, 111, 1, 5, 11, 196, 0, 99, 13, 0, 10, 0, 5,
    0, 0, 58, 0, 0, 7, 31, 1, 10, 4, 81, 1, 10, 6, 30, 2, 6, 10, 70, 10, 10, 1, 7, 1,
    21, 5, 19, 0, 58, 198, 91, 5, 25, 2, 25, 44, 75, 4, 57, 7, 17, 64, 5, 11, 7, 9, 0, 41,
    32, 97, 115, 0, 4, 1, 7, 1, 2, 1, 0, 15, 1, 29, 3, 2, 1, 14, 4, 8, 0, 0, 107, 5,
    13, 3, 9, 7, 10, 2, 8, 0, 253, 3, 0, 6, 23, 15, 17, 15, 46, 2, 23, 9, 116, 60, 246, 10,
    39, 2, 194, 21, 70, 122, 20, 12, 20, 12, 87, 9, 25, 135, 85, 1, 71, 1, 2, 2, 1, 2, 2, 2,
    4, 1, 12, 1, 1, 1, 7, 1, 65, 1, 4, 2, 8, 1, 7, 1, 28, 1, 4, 1, 5, 1, 1, 3,
    7, 1, 0, 2, 0, 2, 0, 15, 5, 1, 15, 0, 31, 6, 6, 213, 7, 1, 17, 2, 7, 1, 2, 1,
    5, 5, 62, 33, 1, 112, 45, 3, 14, 2, 10, 4, 2, 0, 31, 17, 58, 5, 1, 0, 42, 214, 43, 4,
    1, 192, 31, 1, 22, 8, 2, 224, 7, 1, 4, 1, 2, 1, 15, 1, 197, 2, 16, 41, 76, 4, 10, 4,
    2, 0, 68, 76, 61, 194, 4, 1, 27, 1, 2, 1, 1, 2, 1, 1, 10, 1, 4, 1, 1, 1, 1, 6,
    1, 4, 1, 1, 1, 1, 1, 1, 3, 1, 2, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    2, 1, 1, 2, 4, 1, 7, 1, 4, 1, 4, 1, 1, 1, 10, 1, 17, 5, 3, 1, 5, 1, 17, 52,
    2, 0, 44, 4, 100, 12, 15, 2, 15, 1, 15, 1, 37, 10, 174, 56, 29, 13, 44, 4, 9, 7, 2, 14,
    6, 154, 0, 3, 17, 3, 13, 3, 218, 6, 12, 4, 1, 15, 12, 4, 56, 8, 10, 6, 40, 8, 30, 2,
    12, 4, 2, 14, 9, 39, 0, 8, 14, 2, 13, 3, 11, 3, 57, 1, 1, 4, 16, 2, 12, 4, 10, 7,
    147, 1, 103, 0, 0, 32, 0, 2, 0, 2, 0, 15, 0, 0, 0, 0, 0, 5, 0, 0, 0 ]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cnPlanes03_valid : Valid cnPlanes03 := by
  constructor <;> decide

set_option maxRecDepth 16384 in
theorem cnPlanes03_dimensions :
    cnPlanes03.headerPairs.length = 54 ∧ cnPlanes03.offsets.length = 1461 := by decide

/-- Rust module `default_ignorable_code_point`: 12 headers and 35 bytes. -/
def defaultIgnorable : Table where
  headerPairs := [
    (0, 847), (3, 1564), (5, 4447), (7, 6068),
    (9, 8203), (13, 12644), (19, 65024), (21, 113824),
    (29, 119155), (31, 917504), (33, 921600), (34, 2035712) ]
  offsets := [
    173, 1, 0, 1, 0, 1, 0, 2, 0, 2, 85, 5, 0, 5, 26, 5, 49, 16, 0, 1, 0, 16, 239, 1,
    160, 1, 79, 9, 0, 4, 0, 8, 0, 0, 0 ]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem defaultIgnorable_valid : Valid defaultIgnorable := by
  constructor <;> decide

theorem defaultIgnorable_dimensions :
    defaultIgnorable.headerPairs.length = 12 ∧ defaultIgnorable.offsets.length = 35 := by decide

/-- Rust module `grapheme_extend`: 33 headers and 767 bytes. -/
def graphemeExtend : Table where
  headerPairs := [
    (0, 768), (1, 1155), (3, 1425), (5, 4957),
    (249, 5906), (251, 8204), (347, 11503), (351, 12330),
    (357, 42607), (361, 43010), (369, 64286), (435, 65024),
    (437, 65438), (441, 66045), (443, 68097), (449, 68900),
    (461, 69291), (465, 71727), (601, 73459), (669, 78912),
    (679, 90398), (683, 92912), (687, 94031), (691, 113821),
    (699, 118528), (701, 119141), (705, 121344), (717, 122880),
    (729, 123566), (743, 124140), (747, 125136), (759, 917536),
    (763, 2032112) ]
  offsets := [
    0, 112, 0, 7, 0, 45, 1, 1, 1, 2, 1, 2, 1, 1, 72, 11, 48, 21, 16, 1, 101, 7, 2, 6,
    2, 2, 1, 4, 35, 1, 30, 27, 91, 11, 58, 9, 9, 1, 24, 4, 1, 9, 1, 3, 1, 5, 43, 3,
    59, 9, 42, 24, 1, 32, 55, 1, 1, 1, 4, 8, 4, 1, 3, 7, 10, 2, 29, 1, 58, 1, 1, 1,
    2, 4, 8, 1, 9, 1, 10, 2, 26, 1, 2, 2, 57, 1, 4, 2, 4, 2, 2, 3, 3, 1, 30, 2,
    3, 1, 11, 2, 57, 1, 4, 5, 1, 2, 4, 1, 20, 2, 22, 6, 1, 1, 58, 1, 1, 2, 1, 4,
    8, 1, 7, 3, 10, 2, 30, 1, 59, 1, 1, 1, 12, 1, 9, 1, 40, 1, 3, 1, 55, 1, 1, 3,
    5, 3, 1, 4, 7, 2, 11, 2, 29, 1, 58, 1, 2, 2, 1, 1, 3, 3, 1, 4, 7, 2, 11, 2,
    28, 2, 57, 2, 1, 1, 2, 4, 8, 1, 9, 1, 10, 2, 29, 1, 72, 1, 4, 1, 2, 3, 1, 1,
    8, 1, 81, 1, 2, 7, 12, 8, 98, 1, 2, 9, 11, 7, 73, 2, 27, 1, 1, 1, 1, 1, 55, 14,
    1, 5, 1, 2, 5, 11, 1, 36, 9, 1, 102, 4, 1, 6, 1, 2, 2, 2, 25, 2, 4, 3, 16, 4,
    13, 1, 2, 2, 6, 1, 15, 1, 0, 3, 0, 4, 28, 3, 29, 2, 30, 2, 64, 2, 1, 7, 8, 1,
    2, 11, 9, 1, 45, 3, 1, 1, 117, 2, 34, 1, 118, 3, 4, 2, 9, 1, 6, 3, 219, 2, 2, 1,
    58, 1, 1, 7, 1, 1, 1, 1, 2, 8, 6, 10, 2, 1, 48, 46, 2, 12, 20, 4, 48, 10, 4, 3,
    38, 9, 12, 2, 32, 4, 2, 6, 56, 1, 1, 2, 3, 1, 1, 5, 56, 8, 2, 2, 152, 3, 1, 13,
    1, 7, 4, 1, 6, 1, 3, 2, 198, 64, 0, 1, 195, 33, 0, 3, 141, 1, 96, 32, 0, 6, 105, 2,
    0, 4, 1, 10, 32, 2, 80, 2, 0, 1, 3, 1, 4, 1, 25, 2, 5, 1, 151, 2, 26, 18, 13, 1,
    38, 8, 25, 11, 1, 1, 44, 3, 48, 1, 2, 4, 2, 2, 2, 1, 36, 1, 67, 6, 2, 2, 2, 2,
    12, 1, 8, 1, 47, 1, 51, 1, 1, 3, 2, 2, 5, 2, 1, 1, 42, 2, 8, 1, 238, 1, 2, 1,
    4, 1, 0, 1, 0, 16, 16, 16, 0, 2, 0, 1, 226, 1, 149, 5, 0, 3, 1, 2, 5, 4, 40, 3,
    4, 1, 165, 2, 0, 4, 65, 5, 0, 2, 77, 6, 70, 11, 49, 4, 123, 1, 54, 15, 41, 1, 2, 2,
    10, 3, 49, 4, 2, 2, 7, 1, 61, 3, 36, 5, 1, 8, 62, 1, 12, 2, 52, 9, 1, 1, 8, 4,
    2, 1, 95, 3, 2, 4, 6, 1, 2, 1, 157, 1, 3, 8, 21, 2, 57, 2, 1, 1, 1, 1, 12, 1,
    9, 1, 14, 7, 3, 5, 67, 1, 2, 6, 1, 1, 2, 1, 1, 3, 4, 3, 1, 1, 14, 2, 85, 8,
    2, 3, 1, 1, 23, 1, 81, 1, 2, 6, 1, 1, 2, 1, 1, 2, 1, 2, 235, 1, 2, 4, 6, 2,
    1, 2, 27, 2, 85, 8, 2, 1, 1, 2, 106, 1, 1, 1, 2, 8, 101, 1, 1, 1, 2, 4, 1, 5,
    0, 9, 1, 2, 245, 1, 10, 4, 4, 1, 144, 4, 2, 2, 4, 1, 32, 10, 40, 6, 2, 4, 8, 1,
    9, 6, 2, 3, 46, 13, 1, 2, 198, 1, 1, 3, 1, 1, 201, 7, 1, 6, 1, 1, 82, 22, 2, 7,
    1, 2, 1, 2, 122, 6, 3, 1, 1, 2, 1, 7, 1, 1, 72, 2, 3, 1, 1, 1, 0, 2, 11, 2,
    52, 5, 5, 3, 23, 1, 0, 1, 6, 15, 0, 12, 3, 3, 0, 5, 59, 7, 0, 1, 63, 4, 81, 1,
    11, 2, 0, 2, 0, 46, 2, 23, 0, 5, 3, 6, 8, 8, 2, 7, 30, 4, 148, 3, 0, 55, 4, 50,
    8, 1, 14, 1, 22, 5, 1, 15, 0, 7, 1, 17, 2, 7, 1, 2, 1, 5, 100, 1, 160, 7, 0, 1,
    61, 4, 0, 4, 254, 2, 243, 1, 2, 1, 7, 2, 5, 1, 0, 7, 109, 7, 0, 96, 128, 240, 0 ]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem graphemeExtend_valid : Valid graphemeExtend := by
  constructor <;> decide

set_option maxRecDepth 16384 in
theorem graphemeExtend_dimensions :
    graphemeExtend.headerPairs.length = 33 ∧ graphemeExtend.offsets.length = 767 := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem cf_decoded_valid : DecodedValid cf := by
  constructor <;> decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem cnPlanes03_decoded_valid : DecodedValid cnPlanes03 := by
  constructor <;> decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem defaultIgnorable_decoded_valid : DecodedValid defaultIgnorable := by
  constructor <;> decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem graphemeExtend_decoded_valid : DecodedValid graphemeExtend := by
  constructor <;> decide

theorem decoded_sentinel (table : Table) (hvalid : Valid table)
    (hdecoded : DecodedValid table) (needle : Nat) (hneedle : needle ≤ 0x10FFFF) :
    ∃ run ∈ decodedRuns table, needle < run.limit := by
  obtain ⟨entry, hentry, hsentinel⟩ := hvalid.sentinel
  have hmem : entry.2 ∈ (decodedRuns table).map (fun run => run.limit) := by
    rw [hdecoded.limits]
    exact List.mem_map.mpr ⟨entry, hentry, rfl⟩
  obtain ⟨run, hrun, heq⟩ := List.mem_map.mp hmem
  exact ⟨run, hrun, by omega⟩

theorem decoded_lookup_eq_expanded (table : Table) (hvalid : Valid table)
    (hdecoded : DecodedValid table) (needle : Nat) (hneedle : needle ≤ 0x10FFFF) :
    RustUnicodeDecompress.lookupRuns needle 0 0 (decodedRuns table) =
      some (decide (RustUnicodeLookup.crossedCount needle
        (RustUnicodeDecompress.expandRuns 0 (decodedRuns table)) % 2 = 1)) :=
  RustUnicodeDecompress.lookupRuns_zero_eq_expanded needle (decodedRuns table)
    hdecoded.wellFormed (decoded_sentinel table hvalid hdecoded needle hneedle)

theorem partitionLookup_eq_expanded (table : Table) (hvalid : Valid table)
    (hdecoded : DecodedValid table) (needle : UInt32)
    (hneedle : needle.toNat ≤ 0x10FFFF) :
    partitionLookup table needle =
      decide (RustUnicodeLookup.crossedCount needle.toNat
        (RustUnicodeDecompress.expandRuns 0 (decodedRuns table)) % 2 = 1) := by
  have h := decoded_lookup_eq_expanded table hvalid hdecoded needle.toNat hneedle
  rw [lookupRuns_eq_partitionLookup table hvalid hdecoded needle hneedle] at h
  exact Option.some.inj h

inductive Family where
  | formatControl
  | unassignedPlanes03
  | defaultIgnorable
  | graphemeExtend
  deriving DecidableEq

def familyTable : Family → Table
  | .formatControl => cf
  | .unassignedPlanes03 => cnPlanes03
  | .defaultIgnorable => defaultIgnorable
  | .graphemeExtend => graphemeExtend

theorem familyTable_valid (family : Family) : Valid (familyTable family) := by
  cases family with
  | formatControl => exact cf_valid
  | unassignedPlanes03 => exact cnPlanes03_valid
  | defaultIgnorable => exact defaultIgnorable_valid
  | graphemeExtend => exact graphemeExtend_valid

theorem familyTable_decoded_valid (family : Family) : DecodedValid (familyTable family) := by
  cases family with
  | formatControl => exact cf_decoded_valid
  | unassignedPlanes03 => exact cnPlanes03_decoded_valid
  | defaultIgnorable => exact defaultIgnorable_decoded_valid
  | graphemeExtend => exact graphemeExtend_decoded_valid

/-- All four source tables have complete compressed-run/expanded-boundary
agreement for every scalar query, without table-validity premises. -/
theorem concrete_decoded_lookup_eq_expanded (family : Family) (needle : Nat)
    (hneedle : needle ≤ 0x10FFFF) :
    RustUnicodeDecompress.lookupRuns needle 0 0 (decodedRuns (familyTable family)) =
      some (decide (RustUnicodeLookup.crossedCount needle
        (RustUnicodeDecompress.expandRuns 0 (decodedRuns (familyTable family))) % 2 = 1)) :=
  decoded_lookup_eq_expanded _ (familyTable_valid family)
    (familyTable_decoded_valid family) needle hneedle

/-- The actual packed-header partition and unsigned byte scan agree with
counting every expanded boundary in all four literal source tables. -/
theorem concrete_partitionLookup_eq_expanded (family : Family) (needle : UInt32)
    (hneedle : needle.toNat ≤ 0x10FFFF) :
    partitionLookup (familyTable family) needle =
      decide (RustUnicodeLookup.crossedCount needle.toNat
        (RustUnicodeDecompress.expandRuns 0 (decodedRuns (familyTable family))) % 2 = 1) :=
  partitionLookup_eq_expanded _ (familyTable_valid family)
    (familyTable_decoded_valid family) needle hneedle

/-- Every scalar query has an in-bounds selected header for every literal
family, with no caller-supplied table-layout premise. -/
theorem concrete_selectedIndex_lt (family : Family) (needle : Nat)
    (hneedle : needle ≤ 0x10FFFF) :
    selectedIndex (familyTable family) needle < (familyTable family).headerPairs.length :=
  selectedIndex_lt _ (familyTable_valid family) needle hneedle

theorem concrete_selected_run_valid (family : Family) (needle : Nat)
    (hneedle : needle ≤ 0x10FFFF) :
    RunValid (familyTable family) (selectedIndex (familyTable family) needle) :=
  selected_run_valid _ (familyTable_valid family) needle hneedle

theorem concrete_run_word_eq_boundaryCount (family : Family)
    (index : Fin (familyTable family).headerPairs.length) (needle : UInt32)
    (hprevious : runPrevious (familyTable family) index.val ≤ needle.toNat) :
    RustUnicodeRun.selectedLookup needle
      (UInt32.ofNat (runPrevious (familyTable family) index.val))
      (runStart (familyTable family) index.val) (runStop (familyTable family) index.val)
      (byteOffsets (familyTable family)) =
      decide ((runStart (familyTable family) index.val +
        RustUnicodeLookup.crossedCount needle.toNat
          (RustUnicodeLookup.prefixSums (runPrevious (familyTable family) index.val)
            (runBody (familyTable family) index.val))) % 2 = 1) :=
  valid_run_word_eq_boundaryCount _ (familyTable_valid family) index needle hprevious

end RegexRel.RustUnicodeTables
