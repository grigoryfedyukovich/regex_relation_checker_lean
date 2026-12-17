module

public import RegexRel.RustStableMerge
public import RegexRel.RustDriftCreateRun
public import RegexRel.RustQuickSortControl
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
# Stable small-sort refinement for Rust 1.99.1

This module discharges the semantic small-sort base case used by stable
quicksort.  It follows `library/core/src/slice/sort/shared/smallsort.rs` from
Rust 1.99.1 at commit `58cf8f9c35b355199727627d07ae34a4e2846d67`.

For the `Freeze` specialization, the source chooses a presorted seed length of
8 for small element layouts at lengths at least 16, otherwise 4 at lengths at
least 8, otherwise 1.  Each half is then extended by stable insertion and the
two sorted halves are merged stably.  The source requires `len + 16` scratch
slots and quicksort's shared allocation guarantees 48 slots for the complete
small-sort range `len <= 32`.

The semantic `sort4` and `sort8` models below use the already-proved Stage40
stable insertion semantics for their pair/half seeds and Stage42 stable merge
semantics.  This is extensional refinement of the source output.  Exact raw
pointer writes, branchless cmov layout, the five-comparison micro-trace of
`sort4_stable`, panic restoration, and compiler code generation remain a later
physical refinement.
-/

namespace RegexRel.RustStableSmallSort

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

open RustInsertionSort (keyLess)

/-- The fallback stable small-sort threshold from Rust 1.99.1. -/
def fallbackThreshold : Nat := 16

/-- The `Freeze` stable small-sort threshold from Rust 1.99.1. -/
def generalThreshold : Nat := 32

/-- The fixed minimum scratch allocation used by stable small-sort. -/
def generalScratchLength : Nat := generalThreshold + 16

@[simp] theorem fallbackThreshold_eq : fallbackThreshold = 16 := rfl
@[simp] theorem generalThreshold_eq : generalThreshold = 32 := rfl
@[simp] theorem generalScratchLength_eq : generalScratchLength = 48 := rfl

/-- Stable sorting contract used throughout the proof.  Stability is the exact
subsequence of every key, not merely preservation of key multiplicities. -/
structure StableContract (key : T → K) (input output : List T) : Prop where
  perm : output.Perm input
  sorted : output.Pairwise (fun a b => key a ≤ key b)
  stable : ∀ wanted,
    output.filter (fun x => decide (key x = wanted)) =
      input.filter (fun x => decide (key x = wanted))

/-- Stage40 insertion sort already satisfies the complete small-sort contract. -/
theorem insertion_contract (key : T → K) (entries : List T) :
    StableContract key entries (RustInsertionSort.run (keyLess key) entries) := by
  refine ⟨RustInsertionSort.run_perm _ _, RustInsertionSort.run_sorted key entries, ?_⟩
  intro wanted
  exact RustInsertionSort.run_filter_key key wanted entries

/-- Extensional `sort4_stable`: sort each source pair stably, then perform the
stable merge proved in Stage42.  On a four-element seed this has exactly the
same stable sorted output contract as the source primitive. -/
def sort4 (less : T → T → Bool) (entries : List T) : List T :=
  RustStableMerge.forward less
    (RustInsertionSort.run less (entries.take 2))
    (RustInsertionSort.run less (entries.drop 2))

theorem sort4_perm (less : T → T → Bool) (entries : List T) :
    (sort4 less entries).Perm entries := by
  have hp :=
    (RustInsertionSort.run_perm less (entries.take 2)).append
      (RustInsertionSort.run_perm less (entries.drop 2))
  exact (RustStableMerge.forward_perm less
      (RustInsertionSort.run less (entries.take 2))
      (RustInsertionSort.run less (entries.drop 2))).trans (by
        simpa only [List.take_append_drop] using hp)

@[simp] theorem sort4_length (less : T → T → Bool) (entries : List T) :
    (sort4 less entries).length = entries.length :=
  (sort4_perm less entries).length_eq

theorem sort4_sorted (key : T → K) (entries : List T) :
    (sort4 (keyLess key) entries).Pairwise (fun a b => key a ≤ key b) := by
  exact RustStableMerge.forward_sorted key
    (RustInsertionSort.run (keyLess key) (entries.take 2))
    (RustInsertionSort.run (keyLess key) (entries.drop 2))
    (RustInsertionSort.run_sorted key (entries.take 2))
    (RustInsertionSort.run_sorted key (entries.drop 2))

theorem sort4_filter_key (key : T → K) (wanted : K) (entries : List T) :
    (sort4 (keyLess key) entries).filter (fun x => decide (key x = wanted)) =
      entries.filter (fun x => decide (key x = wanted)) := by
  rw [sort4, RustStableMerge.forward_filter_key key wanted
    (RustInsertionSort.run (keyLess key) (entries.take 2))
    (RustInsertionSort.run (keyLess key) (entries.drop 2))
    (RustInsertionSort.run_sorted key (entries.take 2))
    (RustInsertionSort.run_sorted key (entries.drop 2))]
  rw [RustInsertionSort.run_filter_key key wanted (entries.take 2),
    RustInsertionSort.run_filter_key key wanted (entries.drop 2)]
  rw [← List.filter_append, List.take_append_drop]

theorem sort4_contract (key : T → K) (entries : List T) :
    StableContract key entries (sort4 (keyLess key) entries) :=
  ⟨sort4_perm _ _, sort4_sorted key entries, fun wanted => sort4_filter_key key wanted entries⟩

/-- Extensional `sort8_stable`: two four-element source blocks followed by the
same stable merge semantics used by the source's bidirectional merge. -/
def sort8 (less : T → T → Bool) (entries : List T) : List T :=
  RustStableMerge.forward less
    (sort4 less (entries.take 4))
    (sort4 less (entries.drop 4))

theorem sort8_perm (less : T → T → Bool) (entries : List T) :
    (sort8 less entries).Perm entries := by
  have hp := (sort4_perm less (entries.take 4)).append (sort4_perm less (entries.drop 4))
  exact (RustStableMerge.forward_perm less
      (sort4 less (entries.take 4)) (sort4 less (entries.drop 4))).trans (by
        simpa only [List.take_append_drop] using hp)

@[simp] theorem sort8_length (less : T → T → Bool) (entries : List T) :
    (sort8 less entries).length = entries.length :=
  (sort8_perm less entries).length_eq

theorem sort8_sorted (key : T → K) (entries : List T) :
    (sort8 (keyLess key) entries).Pairwise (fun a b => key a ≤ key b) := by
  exact RustStableMerge.forward_sorted key
    (sort4 (keyLess key) (entries.take 4))
    (sort4 (keyLess key) (entries.drop 4))
    (sort4_sorted key (entries.take 4))
    (sort4_sorted key (entries.drop 4))

theorem sort8_filter_key (key : T → K) (wanted : K) (entries : List T) :
    (sort8 (keyLess key) entries).filter (fun x => decide (key x = wanted)) =
      entries.filter (fun x => decide (key x = wanted)) := by
  rw [sort8, RustStableMerge.forward_filter_key key wanted
    (sort4 (keyLess key) (entries.take 4))
    (sort4 (keyLess key) (entries.drop 4))
    (sort4_sorted key (entries.take 4))
    (sort4_sorted key (entries.drop 4))]
  rw [sort4_filter_key key wanted (entries.take 4), sort4_filter_key key wanted (entries.drop 4)]
  rw [← List.filter_append, List.take_append_drop]

theorem sort8_contract (key : T → K) (entries : List T) :
    StableContract key entries (sort8 (keyLess key) entries) :=
  ⟨sort8_perm _ _, sort8_sorted key entries, fun wanted => sort8_filter_key key wanted entries⟩

/-- Semantic seed dispatcher corresponding to the source's 8/4/1 presort
choices.  The fallback arm is Stage40 insertion sort; for the source-generated
seed length 1 it is extensionally the one-element copy. -/
def seedSort (less : T → T → Bool) (seedLength : Nat) (entries : List T) : List T :=
  if seedLength = 8 then sort8 less entries
  else if seedLength = 4 then sort4 less entries
  else RustInsertionSort.run less entries

theorem seedSort_perm (less : T → T → Bool) (seedLength : Nat) (entries : List T) :
    (seedSort less seedLength entries).Perm entries := by
  by_cases h8 : seedLength = 8
  · simp [seedSort, h8, sort8_perm]
  · by_cases h4 : seedLength = 4
    · simp [seedSort, h4, sort4_perm]
    · simp [seedSort, h8, h4, RustInsertionSort.run_perm]

@[simp] theorem seedSort_length (less : T → T → Bool) (seedLength : Nat) (entries : List T) :
    (seedSort less seedLength entries).length = entries.length :=
  (seedSort_perm less seedLength entries).length_eq

theorem seedSort_sorted (key : T → K) (seedLength : Nat) (entries : List T) :
    (seedSort (keyLess key) seedLength entries).Pairwise (fun a b => key a ≤ key b) := by
  by_cases h8 : seedLength = 8
  · simp [seedSort, h8, sort8_sorted]
  · by_cases h4 : seedLength = 4
    · simp [seedSort, h4, sort4_sorted]
    · simpa [seedSort, h8, h4] using RustInsertionSort.run_sorted key entries

theorem seedSort_filter_key (key : T → K) (wanted : K) (seedLength : Nat)
    (entries : List T) :
    (seedSort (keyLess key) seedLength entries).filter (fun x => decide (key x = wanted)) =
      entries.filter (fun x => decide (key x = wanted)) := by
  by_cases h8 : seedLength = 8
  · simp [seedSort, h8, sort8_filter_key]
  · by_cases h4 : seedLength = 4
    · simp [seedSort, h4, sort4_filter_key]
    · simpa [seedSort, h8, h4] using RustInsertionSort.run_filter_key key wanted entries

theorem seedSort_contract (key : T → K) (seedLength : Nat) (entries : List T) :
    StableContract key entries (seedSort (keyLess key) seedLength entries) :=
  ⟨seedSort_perm _ _ _, seedSort_sorted key seedLength entries,
    fun wanted => seedSort_filter_key key wanted seedLength entries⟩

/-- Extend the source presorted prefix of one half by repeated `insert_tail`.
Stage40's `loop` is exactly the retained sorted-front insertion iteration. -/
def prepareHalf (less : T → T → Bool) (seedLength : Nat) (half : List T) : List T :=
  let seed := seedSort less seedLength (half.take seedLength)
  let rest := half.drop seedLength
  (RustInsertionSort.loop less seed rest).output

theorem prepareHalf_perm (less : T → T → Bool) (seedLength : Nat) (half : List T) :
    (prepareHalf less seedLength half).Perm half := by
  have hloop := RustInsertionSort.loop_perm less
    (seedSort less seedLength (half.take seedLength)) (half.drop seedLength)
  have hseed := (seedSort_perm less seedLength (half.take seedLength)).append_right
    (half.drop seedLength)
  exact hloop.trans (by simpa only [List.take_append_drop] using hseed)

@[simp] theorem prepareHalf_length (less : T → T → Bool) (seedLength : Nat) (half : List T) :
    (prepareHalf less seedLength half).length = half.length :=
  (prepareHalf_perm less seedLength half).length_eq

theorem prepareHalf_sorted (key : T → K) (seedLength : Nat) (half : List T) :
    (prepareHalf (keyLess key) seedLength half).Pairwise (fun a b => key a ≤ key b) := by
  exact RustInsertionSort.loop_sorted key
    (seedSort (keyLess key) seedLength (half.take seedLength))
    (half.drop seedLength)
    (seedSort_sorted key seedLength (half.take seedLength))

theorem prepareHalf_filter_key (key : T → K) (wanted : K) (seedLength : Nat)
    (half : List T) :
    (prepareHalf (keyLess key) seedLength half).filter (fun x => decide (key x = wanted)) =
      half.filter (fun x => decide (key x = wanted)) := by
  rw [prepareHalf, RustInsertionSort.loop_filter_key]
  rw [List.filter_append, seedSort_filter_key key wanted seedLength (half.take seedLength)]
  rw [← List.filter_append, List.take_append_drop]

theorem prepareHalf_contract (key : T → K) (seedLength : Nat) (half : List T) :
    StableContract key half (prepareHalf (keyLess key) seedLength half) :=
  ⟨prepareHalf_perm _ _ _, prepareHalf_sorted key seedLength half,
    fun wanted => prepareHalf_filter_key key wanted seedLength half⟩

/-- Exact source choice of the initially presorted span.  `smallElement = true`
models the compile-time `size_of::<T>() <= 16` branch. -/
def presortedLength (smallElement : Bool) (length : Nat) : Nat :=
  if smallElement = true ∧ 16 ≤ length then 8
  else if 8 ≤ length then 4
  else 1

theorem presortedLength_large_small (length : Nat) (h : 16 ≤ length) :
    presortedLength true length = 8 := by
  simp [presortedLength, h]

theorem presortedLength_medium (smallElement : Bool) (length : Nat)
    (h16 : ¬(smallElement = true ∧ 16 ≤ length)) (h8 : 8 ≤ length) :
    presortedLength smallElement length = 4 := by
  simp [presortedLength, h16, h8]

theorem presortedLength_short (smallElement : Bool) (length : Nat) (h8 : length < 8) :
    presortedLength smallElement length = 1 := by
  have h16 : ¬(smallElement = true ∧ 16 ≤ length) := by
    intro h
    rcases h with ⟨_, hlen⟩
    omega
  simp [presortedLength, h16, Nat.not_le.mpr h8]

theorem presortedLength_cases (smallElement : Bool) (length : Nat) :
    presortedLength smallElement length = 1 ∨
      presortedLength smallElement length = 4 ∨
      presortedLength smallElement length = 8 := by
  by_cases h16 : smallElement = true ∧ 16 ≤ length
  · simp [presortedLength, h16]
  · by_cases h8 : 8 ≤ length
    · simp [presortedLength, h16, h8]
    · simp [presortedLength, h16, h8]

@[simp] theorem presortedLength_pos (smallElement : Bool) (length : Nat) :
    0 < presortedLength smallElement length := by
  rcases presortedLength_cases smallElement length with h | h | h <;> omega

/-- For every nontrivial small-sort input the selected seed fits in the first
half exactly as required by the source pointer calls. -/
theorem presortedLength_le_left (smallElement : Bool) (length : Nat) (h : 2 ≤ length) :
    presortedLength smallElement length ≤ length / 2 := by
  by_cases h16 : smallElement = true ∧ 16 ≤ length
  · have hlen : 16 ≤ length := h16.2
    simp [presortedLength, h16]
    omega
  · by_cases h8 : 8 ≤ length
    · simp [presortedLength, h16, h8]
      omega
    · simp [presortedLength, h16, h8]
      omega

/-- The same selected seed fits in the source's second half. -/
theorem presortedLength_le_right (smallElement : Bool) (length : Nat) (h : 2 ≤ length) :
    presortedLength smallElement length ≤ length - length / 2 := by
  by_cases h16 : smallElement = true ∧ 16 ≤ length
  · have hlen : 16 ≤ length := h16.2
    simp [presortedLength, h16]
    omega
  · by_cases h8 : 8 ≤ length
    · simp [presortedLength, h16, h8]
      omega
    · simp [presortedLength, h16, h8]
      omega

/-- List-level form of the two source seed-pointer bounds. -/
theorem seed_spans_in_bounds (smallElement : Bool) (entries : List T)
    (h : 2 ≤ entries.length) :
    presortedLength smallElement entries.length ≤ (entries.take (entries.length / 2)).length ∧
      presortedLength smallElement entries.length ≤ (entries.drop (entries.length / 2)).length := by
  have hdiv : entries.length / 2 ≤ entries.length := by omega
  constructor
  · simpa [List.length_take, Nat.min_eq_left hdiv] using
      presortedLength_le_left smallElement entries.length h
  · simpa [List.length_drop] using presortedLength_le_right smallElement entries.length h

/-- Source-shaped semantic body of `small_sort_general_with_scratch` after the
scratch guard.  The short case returns before touching scratch. -/
def generalModel (less : T → T → Bool) (smallElement : Bool) (entries : List T) : List T :=
  if entries.length < 2 then entries
  else
    let middle := entries.length / 2
    let seedLength := presortedLength smallElement entries.length
    RustStableMerge.forward less
      (prepareHalf less seedLength (entries.take middle))
      (prepareHalf less seedLength (entries.drop middle))

theorem short_pairwise (key : T → K) (entries : List T) (h : entries.length < 2) :
    entries.Pairwise (fun a b => key a ≤ key b) := by
  cases entries with
  | nil => simp
  | cons a rest =>
      cases rest with
      | nil => simp
      | cons b tail => simp only [List.length_cons] at h; omega

theorem generalModel_perm (less : T → T → Bool) (smallElement : Bool) (entries : List T) :
    (generalModel less smallElement entries).Perm entries := by
  by_cases hshort : entries.length < 2
  · simp [generalModel, hshort]
  · simp only [generalModel, hshort, ite_false]
    have hp :=
      (prepareHalf_perm less (presortedLength smallElement entries.length)
        (entries.take (entries.length / 2))).append
      (prepareHalf_perm less (presortedLength smallElement entries.length)
        (entries.drop (entries.length / 2)))
    exact (RustStableMerge.forward_perm less
      (prepareHalf less (presortedLength smallElement entries.length)
        (entries.take (entries.length / 2)))
      (prepareHalf less (presortedLength smallElement entries.length)
        (entries.drop (entries.length / 2)))).trans (by
          simpa only [List.take_append_drop] using hp)

@[simp] theorem generalModel_length (less : T → T → Bool) (smallElement : Bool)
    (entries : List T) :
    (generalModel less smallElement entries).length = entries.length :=
  (generalModel_perm less smallElement entries).length_eq

theorem generalModel_sorted (key : T → K) (smallElement : Bool) (entries : List T) :
    (generalModel (keyLess key) smallElement entries).Pairwise (fun a b => key a ≤ key b) := by
  by_cases hshort : entries.length < 2
  · simpa [generalModel, hshort] using short_pairwise key entries hshort
  · simp only [generalModel, hshort, ite_false]
    exact RustStableMerge.forward_sorted key
      (prepareHalf (keyLess key) (presortedLength smallElement entries.length)
        (entries.take (entries.length / 2)))
      (prepareHalf (keyLess key) (presortedLength smallElement entries.length)
        (entries.drop (entries.length / 2)))
      (prepareHalf_sorted key (presortedLength smallElement entries.length)
        (entries.take (entries.length / 2)))
      (prepareHalf_sorted key (presortedLength smallElement entries.length)
        (entries.drop (entries.length / 2)))

theorem generalModel_filter_key (key : T → K) (wanted : K) (smallElement : Bool)
    (entries : List T) :
    (generalModel (keyLess key) smallElement entries).filter
        (fun x => decide (key x = wanted)) =
      entries.filter (fun x => decide (key x = wanted)) := by
  by_cases hshort : entries.length < 2
  · simp [generalModel, hshort]
  · simp only [generalModel, hshort, ite_false]
    rw [RustStableMerge.forward_filter_key key wanted
      (prepareHalf (keyLess key) (presortedLength smallElement entries.length)
        (entries.take (entries.length / 2)))
      (prepareHalf (keyLess key) (presortedLength smallElement entries.length)
        (entries.drop (entries.length / 2)))
      (prepareHalf_sorted key (presortedLength smallElement entries.length)
        (entries.take (entries.length / 2)))
      (prepareHalf_sorted key (presortedLength smallElement entries.length)
        (entries.drop (entries.length / 2)))]
    rw [prepareHalf_filter_key key wanted (presortedLength smallElement entries.length)
      (entries.take (entries.length / 2)),
      prepareHalf_filter_key key wanted (presortedLength smallElement entries.length)
        (entries.drop (entries.length / 2))]
    rw [← List.filter_append, List.take_append_drop]

theorem generalModel_contract (key : T → K) (smallElement : Bool) (entries : List T) :
    StableContract key entries (generalModel (keyLess key) smallElement entries) :=
  ⟨generalModel_perm _ _ _, generalModel_sorted key smallElement entries,
    fun wanted => generalModel_filter_key key wanted smallElement entries⟩

/-- Successful/aborting logical projection of the source scratch guard.  `none`
means the source would abort because the full `len + 16` scratch requirement is
not satisfied. -/
def run (key : T → K) (smallElement : Bool) (scratchLength : Nat)
    (entries : List T) : Option (List T) :=
  if entries.length < 2 then some entries
  else if scratchLength < entries.length + 16 then none
  else some (generalModel (keyLess key) smallElement entries)

theorem run_short (key : T → K) (smallElement : Bool) (scratchLength : Nat)
    (entries : List T) (h : entries.length < 2) :
    run key smallElement scratchLength entries = some entries := by
  simp [run, h]

theorem run_abort (key : T → K) (smallElement : Bool) (scratchLength : Nat)
    (entries : List T) (hentries : 2 ≤ entries.length)
    (hspace : scratchLength < entries.length + 16) :
    run key smallElement scratchLength entries = none := by
  have hnot : ¬entries.length < 2 := by omega
  simp [run, hnot, hspace]

theorem run_of_space (key : T → K) (smallElement : Bool) (scratchLength : Nat)
    (entries : List T) (hspace : entries.length + 16 ≤ scratchLength) :
    run key smallElement scratchLength entries =
      some (generalModel (keyLess key) smallElement entries) := by
  by_cases hshort : entries.length < 2
  · simp [run, generalModel, hshort]
  · have hnot : ¬scratchLength < entries.length + 16 := by omega
    simp [run, hshort, hnot]

theorem run_of_space_contract (key : T → K) (smallElement : Bool) (scratchLength : Nat)
    (entries : List T) (hspace : entries.length + 16 ≤ scratchLength) :
    ∃ output,
      run key smallElement scratchLength entries = some output ∧
        StableContract key entries output := by
  refine ⟨generalModel (keyLess key) smallElement entries, run_of_space _ _ _ _ hspace, ?_⟩
  exact generalModel_contract key smallElement entries

/-- Quicksort's fixed 48-slot minimum is enough for every `Freeze` small-sort
call admitted by the source threshold 32. -/
theorem quicksort_general_scratch_sufficient (length scratchLength : Nat)
    (hsmall : length ≤ generalThreshold)
    (hscratch : generalScratchLength ≤ scratchLength) :
    length + 16 ≤ scratchLength := by
  simp only [generalThreshold_eq] at hsmall
  simp only [generalScratchLength_eq] at hscratch
  omega

/-- The non-`Freeze` specialization is exactly Stage40 stable insertion sort
under the source threshold 16. -/
def fallbackModel (key : T → K) (entries : List T) : List T :=
  RustInsertionSort.run (keyLess key) entries

theorem fallbackModel_contract (key : T → K) (entries : List T) :
    StableContract key entries (fallbackModel key entries) := by
  simpa [fallbackModel] using insertion_contract key entries


/-- The Stage41 eager-run interface is now discharged by the concrete general
small-sort semantics. -/
theorem driftsort_general_smallPerm (less : T → T → Bool) (smallElement : Bool) :
    RustDriftCreateRun.SmallPerm (generalModel less smallElement) generalThreshold := by
  intro entries _
  exact generalModel_perm less smallElement entries

theorem driftsort_general_smallSorted (key : T → K) (smallElement : Bool) :
    RustDriftCreateRun.SmallSorted key (generalModel (keyLess key) smallElement)
      generalThreshold := by
  intro entries _
  exact generalModel_sorted key smallElement entries

theorem driftsort_general_smallStable (key : T → K) (smallElement : Bool) :
    RustDriftCreateRun.SmallStable key (generalModel (keyLess key) smallElement)
      generalThreshold := by
  intro entries _ wanted
  exact generalModel_filter_key key wanted smallElement entries

/-- The default non-`Freeze` path likewise instantiates Stage41's residual
small-sort interface at threshold 16. -/
theorem driftsort_fallback_smallPerm (key : T → K) :
    RustDriftCreateRun.SmallPerm (fallbackModel key) fallbackThreshold := by
  intro entries _
  exact (fallbackModel_contract key entries).perm

theorem driftsort_fallback_smallSorted (key : T → K) :
    RustDriftCreateRun.SmallSorted key (fallbackModel key) fallbackThreshold := by
  intro entries _
  exact (fallbackModel_contract key entries).sorted

theorem driftsort_fallback_smallStable (key : T → K) :
    RustDriftCreateRun.SmallStable key (fallbackModel key) fallbackThreshold := by
  intro entries _ wanted
  exact (fallbackModel_contract key entries).stable wanted

/-- Stage48 closes Stage46's `smallSort` exit for the `Freeze` specialization
under the actual shared-scratch guarantee. -/
theorem quicksort_general_small_exit (key : T → K) (smallElement : Bool)
    (scratchLength limit : Nat) (ancestor : Option T) (pivot : T) (front back : List T)
    (hsmall : front.length + 1 + back.length ≤ generalThreshold)
    (hscratch : generalScratchLength ≤ scratchLength) :
    RustQuickSortControl.control generalThreshold scratchLength limit (keyLess key)
        ancestor pivot front back = .smallSort ∧
      ∃ output,
        run key smallElement scratchLength
            (RustQuickSortControl.represented front pivot back) = some output ∧
          StableContract key (RustQuickSortControl.represented front pivot back) output := by
  constructor
  · exact RustQuickSortControl.control_small generalThreshold scratchLength limit
      (keyLess key) ancestor pivot front back hsmall
  · have hlen : (RustQuickSortControl.represented front pivot back).length ≤ generalThreshold := by
      simpa only [RustQuickSortControl.represented_length] using hsmall
    have hspace : (RustQuickSortControl.represented front pivot back).length + 16 ≤ scratchLength :=
      quicksort_general_scratch_sufficient _ _ hlen hscratch
    exact run_of_space_contract key smallElement scratchLength
      (RustQuickSortControl.represented front pivot back) hspace

/-- Stage48 also closes Stage46's small-sort exit for the default non-`Freeze`
implementation.  That branch ignores scratch and calls insertion sort only for
lengths at least two, which is extensionally Stage40 `run`. -/
theorem quicksort_fallback_small_exit (key : T → K) (scratchLength limit : Nat)
    (ancestor : Option T) (pivot : T) (front back : List T)
    (hsmall : front.length + 1 + back.length ≤ fallbackThreshold) :
    RustQuickSortControl.control fallbackThreshold scratchLength limit (keyLess key)
        ancestor pivot front back = .smallSort ∧
      StableContract key (RustQuickSortControl.represented front pivot back)
        (fallbackModel key (RustQuickSortControl.represented front pivot back)) := by
  constructor
  · exact RustQuickSortControl.control_small fallbackThreshold scratchLength limit
      (keyLess key) ancestor pivot front back hsmall
  · exact fallbackModel_contract key (RustQuickSortControl.represented front pivot back)

end RegexRel.RustStableSmallSort
