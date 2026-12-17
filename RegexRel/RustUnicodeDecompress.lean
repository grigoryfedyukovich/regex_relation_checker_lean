module

public import RegexRel.RustUnicodeLookup

@[expose] public section

/-!
# Compressed runs and complete boundary semantics

A compressed run stores a list of short offsets followed by one absolute
boundary in its header. The physical offset array reserves one final slot
for that header boundary; the slot is not an additional short offset. The
next run starts after this slot, so global parity advances by
`offsets.length + 1` when a whole run is passed.

`lookupRuns` expresses that run selection and bounded scan. `expandRuns`
instead expands all runs into one boundary list. Under a numeric run-layout
invariant and the existence of a header beyond the query, the two algorithms
agree. The proof counts every boundary of the expanded list independently;
it does not assume the result of either lookup.

This module works with decoded run records. Constructing those records from
the concrete packed arrays, and identifying Rust's binary-search execution
with first-greater run selection, remain separate adapters.
-/

namespace RegexRel.RustUnicodeDecompress

open RustUnicodeLookup

structure Run where
  limit : Nat
  offsets : List Nat
  deriving DecidableEq, Inhabited

/-- All cumulative short-offset boundaries fit before the absolute header.
Equality and zero offsets are allowed. -/
def WellFormed (base : Nat) : List Run → Prop
  | [] => True
  | run :: rest => base + run.offsets.sum ≤ run.limit ∧ WellFormed run.limit rest

def wellFormedDecidable (base : Nat) : (runs : List Run) → Decidable (WellFormed base runs)
  | [] => isTrue trivial
  | run :: rest =>
      @instDecidableAnd _ _ inferInstance (wellFormedDecidable run.limit rest)

instance (base : Nat) (runs : List Run) : Decidable (WellFormed base runs) :=
  wellFormedDecidable base runs

/-- Explicitly restore the absolute boundary omitted by each short scan. -/
def expandRuns (base : Nat) : List Run → List Nat
  | [] => []
  | run :: rest =>
      prefixSums base run.offsets ++ run.limit :: expandRuns run.limit rest

/-- Number of physical slots represented by the runs, including each omitted
header slot. -/
def storedLength : List Run → Nat
  | [] => 0
  | run :: rest => run.offsets.length + 1 + storedLength rest

/-- First-greater run selection, followed by the verified bounded offset
scan. Exhausting the header list is reported explicitly. -/
def lookupRuns (needle base index : Nat) : List Run → Option Bool
  | [] => none
  | run :: rest =>
      if needle < run.limit then some (runLookup (needle - base) index run.offsets)
      else lookupRuns needle run.limit (index + run.offsets.length + 1) rest

/-- Index of the first absolute header strictly beyond the query. -/
def partitionIndex (needle : Nat) (runs : List Run) : Nat :=
  (runs.takeWhile (fun run => decide (run.limit ≤ needle))).length

/-- Source-shaped previous-header access, with the initial base for index 0. -/
def previousBase (base : Nat) (runs : List Run) (selected : Nat) : Nat :=
  if selected = 0 then base else (runs.getD (selected - 1) default).limit

/-- Indexed selection using cumulative physical-slot lengths. -/
def lookupByIndex (needle base index : Nat) (runs : List Run) (selected : Nat) : Option Bool :=
  runs[selected]?.map (fun run =>
    runLookup (needle - previousBase base runs selected)
      (index + storedLength (runs.take selected)) run.offsets)

theorem partitionIndex_cons_le (needle : Nat) (run : Run) (rest : List Run)
    (h : run.limit ≤ needle) :
    partitionIndex needle (run :: rest) = partitionIndex needle rest + 1 := by
  simp [partitionIndex, h]

theorem partitionIndex_cons_gt (needle : Nat) (run : Run) (rest : List Run)
    (h : needle < run.limit) : partitionIndex needle (run :: rest) = 0 := by
  simp [partitionIndex, Nat.not_le_of_gt h]

theorem previousBase_cons_succ (base selected : Nat) (run : Run) (rest : List Run) :
    previousBase base (run :: rest) (selected + 1) =
      previousBase run.limit rest selected := by
  cases selected <;> simp [previousBase]

/-- Indexed and recursive first-greater selection agree for every run list.
No well-formedness or lookup-result equality is assumed. -/
theorem lookupRuns_eq_lookupByIndex (needle base index : Nat) (runs : List Run) :
    lookupRuns needle base index runs =
      lookupByIndex needle base index runs (partitionIndex needle runs) := by
  induction runs generalizing base index with
  | nil => simp [lookupRuns, lookupByIndex, partitionIndex]
  | cons run rest ih =>
      by_cases h : run.limit ≤ needle
      · have hnot : ¬ needle < run.limit := by omega
        rw [lookupRuns, ite_eq_right hnot, ih]
        simp [lookupByIndex, partitionIndex_cons_le _ _ _ h,
          previousBase_cons_succ, storedLength, Nat.add_assoc]
      · have hlt : needle < run.limit := by omega
        simp [lookupRuns, hlt, lookupByIndex, partitionIndex_cons_gt _ _ _ hlt,
          previousBase, storedLength]

/-- Expose exactly the selected body and previous-header expression used by
the indexed source adapter. -/
theorem lookupRuns_eq_indexed (needle base index : Nat) (runs : List Run)
    (hselected : partitionIndex needle runs < runs.length) :
    lookupRuns needle base index runs =
      some (runLookup (needle - previousBase base runs (partitionIndex needle runs))
        (index + storedLength (runs.take (partitionIndex needle runs)))
        (runs.getD (partitionIndex needle runs) default).offsets) := by
  rw [lookupRuns_eq_lookupByIndex]
  simp only [lookupByIndex, List.getElem?_eq_getElem hselected,
    Option.map_some, List.getD_eq_getElem?_getD, Option.getD_some]

theorem partitionIndex_lt_of_sentinel (needle : Nat) (runs : List Run)
    (hsentinel : ∃ run ∈ runs, needle < run.limit) :
    partitionIndex needle runs < runs.length := by
  induction runs with
  | nil => simp at hsentinel
  | cons run rest ih =>
      by_cases h : run.limit ≤ needle
      · rw [partitionIndex_cons_le _ _ _ h]
        have htail : ∃ next ∈ rest, needle < next.limit := by
          obtain ⟨next, hmem, hnext⟩ := hsentinel
          rcases List.mem_cons.mp hmem with rfl | hmem
          · omega
          · exact ⟨next, hmem, hnext⟩
        have hbound := ih htail
        simp only [List.length_cons]
        omega
      · rw [partitionIndex_cons_gt _ _ _ (by omega)]
        simp

@[simp] theorem expandRuns_length (base : Nat) (runs : List Run) :
    (expandRuns base runs).length = storedLength runs := by
  induction runs generalizing base with
  | nil => rfl
  | cons run rest ih =>
      simp [expandRuns, storedLength, ih, Nat.add_assoc, Nat.add_comm]

theorem expandRuns_lower (base : Nat) (runs : List Run) (hw : WellFormed base runs) :
    ∀ boundary ∈ expandRuns base runs, base ≤ boundary := by
  induction runs generalizing base with
  | nil => simp [expandRuns]
  | cons run rest ih =>
      intro boundary hboundary
      have hbase : base ≤ run.limit := by
        have h := hw.1
        omega
      rcases List.mem_append.mp hboundary with hboundary | hboundary
      · exact prefixSums_lower base run.offsets boundary hboundary
      · rcases List.mem_cons.mp hboundary with rfl | hboundary
        · exact hbase
        · have h := ih run.limit hw.2 boundary hboundary
          omega

theorem expandRuns_sorted (base : Nat) (runs : List Run) (hw : WellFormed base runs) :
    (expandRuns base runs).Pairwise (· ≤ ·) := by
  induction runs generalizing base with
  | nil => simp [expandRuns]
  | cons run rest ih =>
      apply List.pairwise_append.mpr
      refine ⟨prefixSums_sorted base run.offsets, ?_, ?_⟩
      · exact List.pairwise_cons.mpr
          ⟨expandRuns_lower run.limit rest hw.2, ih run.limit hw.2⟩
      · intro left hleft right hright
        have hleftBound := prefixSums_upper base run.offsets left hleft
        have hlimit := hw.1
        rcases List.mem_cons.mp hright with rfl | hright
        · omega
        · have hrightBound := expandRuns_lower run.limit rest hw.2 right hright
          omega

theorem crossedCount_eq_length_of_le (needle : Nat) (boundaries : List Nat)
    (h : ∀ boundary ∈ boundaries, boundary ≤ needle) :
    crossedCount needle boundaries = boundaries.length := by
  induction boundaries with
  | nil => rfl
  | cons boundary rest ih =>
      have hfirst := h boundary (by simp)
      have hrest := ih (fun value hvalue => h value (by simp [hvalue]))
      simp [crossedCount, hfirst, hrest, Nat.add_comm]

theorem crossedCount_zero_of_gt (needle : Nat) (boundaries : List Nat)
    (h : ∀ boundary ∈ boundaries, needle < boundary) :
    crossedCount needle boundaries = 0 := by
  induction boundaries with
  | nil => rfl
  | cons boundary rest ih =>
      have hfirst := h boundary (by simp)
      have hrest := ih (fun value hvalue => h value (by simp [hvalue]))
      simp [crossedCount, Nat.not_le_of_gt hfirst, hrest]

theorem crossedCount_expandRuns_zero (needle base : Nat) (runs : List Run)
    (hw : WellFormed base runs) (hbase : needle < base) :
    crossedCount needle (expandRuns base runs) = 0 := by
  apply crossedCount_zero_of_gt
  intro boundary hboundary
  have h := expandRuns_lower base runs hw boundary hboundary
  omega

/-- Complete compressed-run selection and scanning equals direct membership
parity in the expanded boundary sequence. A sentinel guarantees that the
selected run exists; it is not a presumed equality between algorithms. -/
theorem lookupRuns_eq_expanded (needle base index : Nat) (runs : List Run)
    (hw : WellFormed base runs) (hbase : base ≤ needle)
    (hsentinel : ∃ run ∈ runs, needle < run.limit) :
    lookupRuns needle base index runs =
      some (decide ((index + crossedCount needle (expandRuns base runs)) % 2 = 1)) := by
  induction runs generalizing base index with
  | nil => simp at hsentinel
  | cons run rest ih =>
      by_cases hselect : needle < run.limit
      · have hzero := crossedCount_expandRuns_zero needle run.limit rest hw.2 hselect
        have hexpand : crossedCount needle (expandRuns base (run :: rest)) =
            crossedCount needle (prefixSums base run.offsets) := by
          simp [expandRuns, crossedCount_append, crossedCount,
            Nat.not_le_of_gt hselect, hzero]
        rw [lookupRuns, ite_eq_left hselect, runLookup_absolute _ _ _ _ hbase, hexpand]
      · have hlimit : run.limit ≤ needle := by omega
        have htail : ∃ next ∈ rest, needle < next.limit := by
          obtain ⟨next, hmem, hnext⟩ := hsentinel
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact False.elim (hselect hnext)
          · exact ⟨next, hmem, hnext⟩
        have hcount : crossedCount needle (prefixSums base run.offsets) =
            run.offsets.length := by
          rw [crossedCount_eq_length_of_le, prefixSums_length]
          intro boundary hboundary
          have hupper := prefixSums_upper base run.offsets boundary hboundary
          have hfit := hw.1
          omega
        have hexpand : crossedCount needle (expandRuns base (run :: rest)) =
            run.offsets.length + 1 + crossedCount needle (expandRuns run.limit rest) := by
          simp [expandRuns, crossedCount_append, crossedCount, hlimit, hcount,
            Nat.add_assoc]
        rw [lookupRuns, ite_eq_right hselect, ih _ _ hw.2 hlimit htail, hexpand]
        simp only [Nat.add_assoc]

/-- Exact failure condition of the header search, independently of offset
contents. The concrete Rust caller must exclude this condition. -/
theorem lookupRuns_none_iff (needle base index : Nat) (runs : List Run) :
    lookupRuns needle base index runs = none ↔
      ∀ run ∈ runs, run.limit ≤ needle := by
  induction runs generalizing base index with
  | nil => simp [lookupRuns]
  | cons run rest ih =>
      by_cases h : needle < run.limit
      · simp [lookupRuns, h, show ¬run.limit ≤ needle by omega]
      · have hle : run.limit ≤ needle := by omega
        simp [lookupRuns, h, ih, hle]

/-- The initial global index is zero when the complete table is scanned. -/
theorem lookupRuns_zero_eq_expanded (needle : Nat) (runs : List Run)
    (hw : WellFormed 0 runs) (hsentinel : ∃ run ∈ runs, needle < run.limit) :
    lookupRuns needle 0 0 runs =
      some (decide (crossedCount needle (expandRuns 0 runs) % 2 = 1)) := by
  simpa only [Nat.zero_add] using lookupRuns_eq_expanded needle 0 0 runs hw (by omega) hsentinel

end RegexRel.RustUnicodeDecompress
