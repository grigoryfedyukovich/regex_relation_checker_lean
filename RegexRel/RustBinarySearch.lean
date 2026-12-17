module

public import Mathlib.Data.Nat.Basic

@[expose] public section

/-!
# Rust's size-halving binary search

This module follows Rust 1.99.1's `slice::binary_search_by`: an empty input
returns an insertion index immediately; a nonempty input repeatedly probes
`base + size / 2`, keeps the old base only for `Greater`, and replaces the
size by `size - size / 2` in both branches. Equality does not stop the loop.
A final comparison distinguishes a found index from an insertion index.

The comparator is a pure function on indices. The threshold premise used by
the specification describes its input ordering, independently of the search:
exactly the indices before the boundary compare as non-Greater. Sorted-key
instances and finite-width arithmetic are connected in separate modules.
-/

namespace RegexRel.RustBinarySearch

/-- The source conditional move after probing the midpoint. -/
def nextBase (cmp : Nat → Ordering) (base size : Nat) : Nat :=
  if cmp (base + size / 2) = .gt then base else base + size / 2

theorem half_lt_size {size : Nat} (h : 0 < size) : size / 2 < size := by omega

theorem remaining_pos {size : Nat} (h : 0 < size) : 0 < size - size / 2 := by omega

theorem remaining_lt {size : Nat} (h : 1 < size) : size - size / 2 < size := by omega

theorem midpoint_lt_end (base : Nat) {size : Nat} (h : 0 < size) :
    base + size / 2 < base + size := by omega

theorem nextBase_bounds (cmp : Nat → Ordering) (base size : Nat) :
    base ≤ nextBase cmp base size ∧ nextBase cmp base size ≤ base + size / 2 := by
  unfold nextBase
  split <;> omega

theorem next_window_end_le (cmp : Nat → Ordering) (base size : Nat) :
    nextBase cmp base size + (size - size / 2) ≤ base + size := by
  have h := nextBase_bounds cmp base size
  omega

/-- The recursive form of the source loop, with its actual decreasing size. -/
def loop (cmp : Nat → Ordering) (base size : Nat) : Nat :=
  if h : 1 < size then
    loop cmp (nextBase cmp base size) (size - size / 2)
  else base
termination_by size
decreasing_by exact remaining_lt h

theorem loop_step (cmp : Nat → Ordering) (base size : Nat) (h : 1 < size) :
    loop cmp base size = loop cmp (nextBase cmp base size) (size - size / 2) := by
  rw [loop]
  simp only [h, ↓reduceDIte]

theorem loop_stop (cmp : Nat → Ordering) (base size : Nat) (h : size ≤ 1) :
    loop cmp base size = base := by
  rw [loop]
  simp only [show ¬ 1 < size by omega, ↓reduceDIte]

/-- Every nonempty search window returns an index inside that window. -/
theorem loop_bounds (cmp : Nat → Ordering) (base size : Nat) (hsize : 0 < size) :
    base ≤ loop cmp base size ∧ loop cmp base size < base + size := by
  induction size using Nat.strong_induction_on generalizing base with
  | ind size ih =>
      by_cases h : 1 < size
      · rw [loop_step cmp base size h]
        have hr := ih (size - size / 2) (remaining_lt h)
          (nextBase cmp base size) (remaining_pos hsize)
        have hb := nextBase_bounds cmp base size
        have he := next_window_end_le cmp base size
        constructor <;> omega
      · rw [loop_stop cmp base size (by omega)]
        constructor <;> omega

theorem loop_lt_length (cmp : Nat → Ordering) (base size length : Nat)
    (hsize : 0 < size) (hfit : base + size ≤ length) :
    loop cmp base size < length := by
  have h := loop_bounds cmp base size hsize
  omega

/-- Every midpoint read in a nonempty represented window is in bounds. -/
theorem midpoint_lt_length (base size length : Nat)
    (hsize : 0 < size) (hfit : base + size ≤ length) :
    base + size / 2 < length := by
  have h := midpoint_lt_end base hsize
  omega

/-- A threshold remains enclosed by the source's rounded-up next window.
The disjunction allows the initial zero base even when the boundary is zero. -/
theorem next_window_threshold (cmp : Nat → Ordering)
    (length boundary base size : Nat)
    (hcmp : ∀ index < length, cmp index ≠ .gt ↔ index < boundary)
    (hsize : 1 < size) (hfit : base + size ≤ length)
    (hleft : base = 0 ∨ base < boundary) (hright : boundary ≤ base + size) :
    (nextBase cmp base size = 0 ∨ nextBase cmp base size < boundary) ∧
      boundary ≤ nextBase cmp base size + (size - size / 2) := by
  have hm := hcmp (base + size / 2)
    (midpoint_lt_length base size length (by omega) hfit)
  by_cases hgt : cmp (base + size / 2) = .gt
  · have hp : boundary ≤ base + size / 2 := by
      have hn : ¬ base + size / 2 < boundary := fun h => (hm.mpr h) hgt
      omega
    simp only [nextBase, hgt, ↓reduceIte]
    exact ⟨hleft, by omega⟩
  · have hp := hm.mp hgt
    simp only [nextBase, hgt, ↓reduceIte]
    exact ⟨Or.inr hp, by omega⟩

/-- The loop returns the predecessor of the non-Greater boundary, clamped at
zero. This is an input-order theorem, not an assumed search-output relation. -/
theorem loop_eq_pred (cmp : Nat → Ordering) (length boundary base size : Nat)
    (hcmp : ∀ index < length, cmp index ≠ .gt ↔ index < boundary)
    (hsize : 0 < size) (hfit : base + size ≤ length)
    (hleft : base = 0 ∨ base < boundary) (hright : boundary ≤ base + size) :
    loop cmp base size = boundary - 1 := by
  induction size using Nat.strong_induction_on generalizing base with
  | ind size ih =>
      by_cases h : 1 < size
      · rw [loop_step cmp base size h]
        have ht := next_window_threshold cmp length boundary base size
          hcmp h hfit hleft hright
        apply ih (size - size / 2) (remaining_lt h)
          (nextBase cmp base size) (remaining_pos hsize)
          (le_trans (next_window_end_le cmp base size) hfit) ht.1 ht.2
      · rw [loop_stop cmp base size (by omega)]
        rcases hleft with hleft | hleft <;> omega

/-- The final source comparison. `ok` is Rust `Ok`; `error` is Rust `Err`. -/
def finish (cmp : Nat → Ordering) (base : Nat) : Except Nat Nat :=
  if cmp base = .eq then .ok base
  else .error (base + if cmp base = .lt then 1 else 0)

def search (cmp : Nat → Ordering) (length : Nat) : Except Nat Nat :=
  if length = 0 then .error 0 else finish cmp (loop cmp 0 length)

/-- The adjustment used by the Unicode skip-search caller. -/
def after : Except Nat Nat → Nat
  | .ok index => index + 1
  | .error index => index

@[simp] theorem search_zero (cmp : Nat → Ordering) : search cmp 0 = .error 0 := by
  simp [search]

theorem search_eq_of_pos (cmp : Nat → Ordering) (length : Nat) (h : 0 < length) :
    search cmp length = finish cmp (loop cmp 0 length) := by
  simp [search, show length ≠ 0 by omega]

theorem search_ok_imp (cmp : Nat → Ordering) (length index : Nat)
    (h : search cmp length = .ok index) : index < length ∧ cmp index = .eq := by
  by_cases hz : length = 0
  · simp [search, hz] at h
  · by_cases heq : cmp (loop cmp 0 length) = .eq
    · have hi : loop cmp 0 length = index := by
        simpa [search, hz, finish, heq] using h
      have hb := loop_bounds cmp 0 length (by omega)
      constructor
      · omega
      · simpa [hi] using heq
    · simp [search, hz, finish, heq] at h

theorem search_error_le (cmp : Nat → Ordering) (length index : Nat)
    (h : search cmp length = .error index) : index ≤ length := by
  by_cases hz : length = 0
  · simpa [search, hz] using h.symm
  · have hb := loop_bounds cmp 0 length (by omega)
    by_cases heq : cmp (loop cmp 0 length) = .eq
    · simp [search, hz, finish, heq] at h
    · by_cases hlt : cmp (loop cmp 0 length) = .lt
      · have hi : loop cmp 0 length + 1 = index := by
          simpa [search, hz, finish, heq, hlt] using h
        omega
      · have hi : loop cmp 0 length = index := by
          simpa [search, hz, finish, heq, hlt] using h
        omega

/-- Even an arbitrary comparator cannot make the adjusted return exceed the
input length. Ordering assumptions are needed for its meaning, not this bound. -/
theorem after_search_le (cmp : Nat → Ordering) (length : Nat) :
    after (search cmp length) ≤ length := by
  cases h : search cmp length with
  | ok index =>
      have hi := search_ok_imp cmp length index h
      simp only [after]
      omega
  | error index =>
      exact search_error_le cmp length index h

/-- Exact found/insertion behavior under a non-Greater threshold. This source
version selects the last non-Greater position even when equal keys repeat. -/
theorem search_eq_threshold (cmp : Nat → Ordering) (length boundary : Nat)
    (hbound : boundary ≤ length)
    (hcmp : ∀ index < length, cmp index ≠ .gt ↔ index < boundary) :
    search cmp length =
      if boundary = 0 then .error 0 else
      if cmp (boundary - 1) = .eq then .ok (boundary - 1) else .error boundary := by
  by_cases hz : length = 0
  · have hp : boundary = 0 := by omega
    simp [search, hz, hp]
  · rw [search_eq_of_pos cmp length (by omega),
      loop_eq_pred cmp length boundary 0 length hcmp (by omega) (by omega)
        (Or.inl rfl) (by omega)]
    by_cases hp : boundary = 0
    · have hgt : cmp 0 = .gt := by
        by_cases h : cmp 0 = .gt
        · exact h
        · have hh := (hcmp 0 (by omega)).mp h
          omega
      simp [finish, hp, hgt]
    · have hnotgt : cmp (boundary - 1) ≠ .gt :=
        (hcmp (boundary - 1) (by omega)).mpr (by omega)
      by_cases heq : cmp (boundary - 1) = .eq
      · simp [finish, hp, heq]
      · have hlt : cmp (boundary - 1) = .lt := by
          cases h : cmp (boundary - 1) <;> simp_all
        simp [finish, hp, hlt, show boundary - 1 + 1 = boundary by omega]

theorem after_search_eq (cmp : Nat → Ordering) (length boundary : Nat)
    (hbound : boundary ≤ length)
    (hcmp : ∀ index < length, cmp index ≠ .gt ↔ index < boundary) :
    after (search cmp length) = boundary := by
  rw [search_eq_threshold cmp length boundary hbound hcmp]
  by_cases hp : boundary = 0
  · simp [hp, after]
  · by_cases heq : cmp (boundary - 1) = .eq
    · simp [hp, heq, after, show boundary - 1 + 1 = boundary by omega]
    · simp [hp, heq, after]

/-- Modeled comparator probe indices for a nonempty source window, including
the final comparison. Each recursive step records exactly its midpoint. -/
def probes (cmp : Nat → Ordering) (base size : Nat) : List Nat :=
  if h : 1 < size then
    (base + size / 2) :: probes cmp (nextBase cmp base size) (size - size / 2)
  else [base]
termination_by size
decreasing_by exact remaining_lt h

/-- The number of while-loop iterations depends only on the input size. -/
def rounds (size : Nat) : Nat :=
  if h : 1 < size then 1 + rounds (size - size / 2) else 0
termination_by size
decreasing_by exact remaining_lt h

def searchProbes (cmp : Nat → Ordering) (length : Nat) : List Nat :=
  if length = 0 then [] else probes cmp 0 length

def comparisonCount (length : Nat) : Nat :=
  if length = 0 then 0 else rounds length + 1

theorem rounds_step (size : Nat) (h : 1 < size) :
    rounds size = 1 + rounds (size - size / 2) := by
  rw [rounds]
  simp only [h, ↓reduceDIte]

theorem rounds_stop (size : Nat) (h : size ≤ 1) : rounds size = 0 := by
  rw [rounds]
  simp only [show ¬ 1 < size by omega, ↓reduceDIte]

theorem probes_length (cmp : Nat → Ordering) (base size : Nat) :
    (probes cmp base size).length = rounds size + 1 := by
  induction size using Nat.strong_induction_on generalizing base with
  | ind size ih =>
      by_cases h : 1 < size
      · have hi := ih (size - size / 2) (remaining_lt h) (nextBase cmp base size)
        rw [probes, rounds]
        simp [h, hi]
        omega
      · rw [probes, rounds]
        simp [h]

/-- Every midpoint and final comparator access is inside its original window.
No ordering premise is needed for this memory-index property. -/
theorem mem_probes_bounds (cmp : Nat → Ordering) (base size : Nat)
    (hsize : 0 < size) (index : Nat) (hmem : index ∈ probes cmp base size) :
    base ≤ index ∧ index < base + size := by
  induction size using Nat.strong_induction_on generalizing base index with
  | ind size ih =>
      by_cases h : 1 < size
      · rw [probes] at hmem
        simp only [h, ↓reduceDIte, List.mem_cons] at hmem
        rcases hmem with hm | hm
        · have hmid := midpoint_lt_end base hsize
          constructor <;> omega
        · have hr := ih (size - size / 2) (remaining_lt h)
            (nextBase cmp base size) (remaining_pos hsize) index hm
          have hb := nextBase_bounds cmp base size
          have he := next_window_end_le cmp base size
          constructor <;> omega
      · rw [probes] at hmem
        have hi : index = base := by simpa [h] using hmem
        constructor <;> omega

theorem mem_searchProbes_lt (cmp : Nat → Ordering) (length index : Nat)
    (hmem : index ∈ searchProbes cmp length) : index < length := by
  by_cases hz : length = 0
  · simp [searchProbes, hz] at hmem
  · have hm : index ∈ probes cmp 0 length := by
      simpa [searchProbes, hz] using hmem
    have h := mem_probes_bounds cmp 0 length (by omega) index hm
    omega

theorem searchProbes_length (cmp : Nat → Ordering) (length : Nat) :
    (searchProbes cmp length).length = comparisonCount length := by
  by_cases hz : length = 0 <;> simp [searchProbes, comparisonCount, hz, probes_length]

theorem comparison_count_independent (left right : Nat → Ordering) (length : Nat) :
    (searchProbes left length).length = (searchProbes right length).length := by
  rw [searchProbes_length, searchProbes_length]

theorem rounds_lt_size (size : Nat) (hsize : 0 < size) : rounds size < size := by
  induction size using Nat.strong_induction_on with
  | ind size ih =>
      by_cases h : 1 < size
      · rw [rounds_step size h]
        have hr := ih (size - size / 2) (remaining_lt h) (remaining_pos hsize)
        have hs := remaining_lt h
        omega
      · rw [rounds_stop size (by omega)]
        exact hsize

theorem comparisonCount_le_length (length : Nat) : comparisonCount length ≤ length := by
  by_cases hz : length = 0
  · simp [comparisonCount, hz]
  · have h := rounds_lt_size length (by omega)
    simp only [comparisonCount, hz, ↓reduceIte]
    omega

theorem comparisonCount_step (size : Nat) (hsize : 1 < size) :
    comparisonCount size = comparisonCount (size - size / 2) + 1 := by
  have hr := remaining_pos (show 0 < size by omega)
  simp only [comparisonCount, show size ≠ 0 by omega,
    show size - size / 2 ≠ 0 by omega, ↓reduceIte, rounds_step size hsize]
  omega

/-- Equal comparator values on valid input indices suffice for equal loop
results. The comparators may differ arbitrarily outside the represented input. -/
theorem loop_congr (left right : Nat → Ordering) (base size length : Nat)
    (hsize : 0 < size) (hfit : base + size ≤ length)
    (hcmp : ∀ index < length, left index = right index) :
    loop left base size = loop right base size := by
  induction size using Nat.strong_induction_on generalizing base with
  | ind size ih =>
      by_cases h : 1 < size
      · rw [loop_step left base size h, loop_step right base size h]
        have hm := hcmp (base + size / 2)
          (midpoint_lt_length base size length hsize hfit)
        have hb : nextBase left base size = nextBase right base size := by
          simp only [nextBase, hm]
        rw [hb]
        exact ih (size - size / 2) (remaining_lt h) (nextBase right base size)
          (remaining_pos hsize) (le_trans (next_window_end_le right base size) hfit)
      · rw [loop_stop left base size (by omega), loop_stop right base size (by omega)]

theorem search_congr (left right : Nat → Ordering) (length : Nat)
    (hcmp : ∀ index < length, left index = right index) :
    search left length = search right length := by
  by_cases hz : length = 0
  · simp [hz]
  · rw [search_eq_of_pos left length (by omega),
      search_eq_of_pos right length (by omega),
      loop_congr left right 0 length length (by omega) (by omega) hcmp]
    have hb := loop_lt_length right 0 length length (by omega) (by omega)
    simp only [finish, hcmp _ hb]

end RegexRel.RustBinarySearch
