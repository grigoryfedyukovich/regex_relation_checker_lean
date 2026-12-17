module

public import RegexRel.RustBinarySearch
public import Init.Data.UInt.Lemmas

@[expose] public section

/-!
# Unsigned-word refinement of Rust's binary-search loop

The executable loop uses `USize` division, addition, subtraction and comparison.
A decreasing unsigned size proves termination. A represented window that fits
cannot overflow at its midpoint or next base. The complete search and the
Unicode caller's found-index increment refine the Nat model. The comparator
is pure; compiler, memory layout and conditional-move implementation remain
outside this model.
-/

namespace RegexRel.RustBinarySearchWord

def half (size : USize) : USize := size / 2

def midpoint (base size : USize) : USize := base + half size

def remaining (size : USize) : USize := size - half size

def nextBase (cmp : USize → Ordering) (base size : USize) : USize :=
  if cmp (midpoint base size) = .gt then base else midpoint base size

theorem half_toNat (size : USize) : (half size).toNat = size.toNat / 2 := by
  simp [half]

theorem half_le (size : USize) : half size ≤ size := by
  rw [USize.le_iff_toNat_le, half_toNat]
  omega

theorem remaining_toNat (size : USize) :
    (remaining size).toNat = size.toNat - size.toNat / 2 := by
  rw [remaining, USize.toNat_sub_of_le _ _ (half_le size), half_toNat]

theorem remaining_pos (size : USize) (h : 0 < size.toNat) :
    0 < (remaining size).toNat := by
  rw [remaining_toNat]
  omega

theorem remaining_lt (size : USize) (h : 1 < size.toNat) :
    (remaining size).toNat < size.toNat := by
  rw [remaining_toNat]
  omega

theorem midpoint_toNat (base size : USize)
    (hfit : base.toNat + size.toNat < USize.size) :
    (midpoint base size).toNat = base.toNat + size.toNat / 2 := by
  rw [midpoint, USize.toNat_add, half_toNat]
  apply Nat.mod_eq_of_lt
  change base.toNat + size.toNat / 2 < USize.size
  omega

theorem midpoint_eq_ofNat (base size : USize)
    (hfit : base.toNat + size.toNat < USize.size) :
    midpoint base size = USize.ofNat (base.toNat + size.toNat / 2) := by
  have h := congrArg USize.ofNat (midpoint_toNat base size hfit)
  simpa only [USize.ofNat_toNat] using h

theorem nextBase_toNat (cmp : USize → Ordering) (base size : USize)
    (hfit : base.toNat + size.toNat < USize.size) :
    (nextBase cmp base size).toNat =
      RustBinarySearch.nextBase (fun index => cmp (USize.ofNat index))
        base.toNat size.toNat := by
  unfold nextBase RustBinarySearch.nextBase
  dsimp only
  simp only [← midpoint_eq_ofNat base size hfit]
  split <;> simp only [midpoint_toNat base size hfit]

theorem next_window_end_le (cmp : USize → Ordering) (base size : USize)
    (hfit : base.toNat + size.toNat < USize.size) :
    (nextBase cmp base size).toNat + (remaining size).toNat ≤
      base.toNat + size.toNat := by
  rw [nextBase_toNat cmp base size hfit, remaining_toNat]
  exact RustBinarySearch.next_window_end_le _ _ _

/-- Every midpoint access in a represented nonempty window is in bounds. -/
theorem midpoint_lt_length (base size length : USize)
    (hsize : 0 < size.toNat) (hfit : base.toNat + size.toNat ≤ length.toNat) :
    (midpoint base size).toNat < length.toNat := by
  rw [midpoint_toNat base size (lt_of_le_of_lt hfit (USize.toNat_lt_size length))]
  omega

def loop (cmp : USize → Ordering) (base size : USize) : USize :=
  if _h : (1 : USize) < size then
    loop cmp (nextBase cmp base size) (remaining size)
  else base
termination_by size.toNat
decreasing_by
  exact remaining_lt size (by simpa only [USize.lt_iff_toNat_lt, USize.toNat_one] using _h)

theorem loop_step (cmp : USize → Ordering) (base size : USize)
    (h : 1 < size.toNat) :
    loop cmp base size = loop cmp (nextBase cmp base size) (remaining size) := by
  rw [loop]
  simp only [USize.lt_iff_toNat_lt, USize.toNat_one, h, ↓reduceDIte]

theorem loop_stop (cmp : USize → Ordering) (base size : USize)
    (h : size.toNat ≤ 1) : loop cmp base size = base := by
  rw [loop]
  simp only [USize.lt_iff_toNat_lt, USize.toNat_one,
    show ¬ 1 < size.toNat by omega, ↓reduceDIte]

/-- The unsigned loop agrees with the natural recurrence whenever its input
window is representable. All recursive windows inherit that bound. -/
theorem loop_toNat (cmp : USize → Ordering) (base size : USize)
    (hfit : base.toNat + size.toNat < USize.size) :
    (loop cmp base size).toNat =
      RustBinarySearch.loop (fun index => cmp (USize.ofNat index))
        base.toNat size.toNat := by
  by_cases h : 1 < size.toNat
  · rw [loop_step cmp base size h,
      RustBinarySearch.loop_step _ _ _ h]
    have hnext : (nextBase cmp base size).toNat + (remaining size).toNat < USize.size :=
      lt_of_le_of_lt (next_window_end_le cmp base size hfit) hfit
    rw [loop_toNat cmp (nextBase cmp base size) (remaining size) hnext,
      nextBase_toNat cmp base size hfit, remaining_toNat]
  · rw [loop_stop cmp base size (by omega),
      RustBinarySearch.loop_stop _ _ _ (by omega)]
termination_by size.toNat
decreasing_by exact remaining_lt size h

theorem loop_bounds (cmp : USize → Ordering) (base size : USize)
    (hsize : 0 < size.toNat) (hfit : base.toNat + size.toNat < USize.size) :
    base.toNat ≤ (loop cmp base size).toNat ∧
      (loop cmp base size).toNat < base.toNat + size.toNat := by
  rw [loop_toNat cmp base size hfit]
  exact RustBinarySearch.loop_bounds _ _ _ hsize

def finish (cmp : USize → Ordering) (base : USize) : Except USize USize :=
  if cmp base = .eq then .ok base
  else .error (base + if cmp base = .lt then 1 else 0)

def search (cmp : USize → Ordering) (length : USize) : Except USize USize :=
  if length = 0 then .error 0 else finish cmp (loop cmp 0 length)

def resultToNat : Except USize USize → Except Nat Nat
  | .ok index => .ok index.toNat
  | .error index => .error index.toNat

def after : Except USize USize → USize
  | .ok index => index + 1
  | .error index => index

theorem finish_toNat (cmp : USize → Ordering) (base : USize)
    (hfit : base.toNat + 1 < USize.size) :
    resultToNat (finish cmp base) =
      RustBinarySearch.finish (fun index => cmp (USize.ofNat index)) base.toNat := by
  have hincrement : (base + 1).toNat = base.toNat + 1 := by
    rw [USize.toNat_add, USize.toNat_one]
    exact Nat.mod_eq_of_lt hfit
  cases hcmp : cmp base <;>
    simp [finish, resultToNat, RustBinarySearch.finish, hcmp, hincrement]

/-- A word-sized input length bounds every window and final insertion index. -/
theorem search_toNat (cmp : USize → Ordering) (length : USize) :
    resultToNat (search cmp length) =
      RustBinarySearch.search (fun index => cmp (USize.ofNat index)) length.toNat := by
  by_cases hz : length = 0
  · subst length
    simp [search, resultToNat]
  · have hn : 0 < length.toNat := by
      have hne : length.toNat ≠ 0 := by
        intro h
        apply hz
        apply USize.toNat_inj.mp
        simpa using h
      omega
    have hfit : (0 : USize).toNat + length.toNat < USize.size := by
      simpa using USize.toNat_lt_size length
    have hb := loop_bounds cmp 0 length hn hfit
    have hfinal : (loop cmp 0 length).toNat + 1 < USize.size := by
      have hlength := USize.toNat_lt_size length
      simp only [USize.toNat_zero, Nat.zero_add] at hb
      omega
    rw [search, ite_eq_right hz, finish_toNat cmp _ hfinal, loop_toNat cmp 0 length hfit]
    simpa only [USize.toNat_zero] using
      (RustBinarySearch.search_eq_of_pos (fun index => cmp (USize.ofNat index))
        length.toNat hn).symm

theorem after_toNat (result : Except USize USize)
    (hfit : RustBinarySearch.after (resultToNat result) < USize.size) :
    (after result).toNat = RustBinarySearch.after (resultToNat result) := by
  cases result with
  | ok index =>
      simp only [after, resultToNat, RustBinarySearch.after] at hfit ⊢
      rw [USize.toNat_add, USize.toNat_one]
      exact Nat.mod_eq_of_lt hfit
  | error index => rfl

/-- The exact unsigned adjustment used by Unicode skip-search. -/
theorem after_search_toNat (cmp : USize → Ordering) (length : USize) :
    (after (search cmp length)).toNat =
      RustBinarySearch.after
        (RustBinarySearch.search (fun index => cmp (USize.ofNat index)) length.toNat) := by
  have hfit : RustBinarySearch.after (resultToNat (search cmp length)) < USize.size := by
    rw [search_toNat]
    exact lt_of_le_of_lt (RustBinarySearch.after_search_le _ _) (USize.toNat_lt_size length)
  rw [after_toNat _ hfit, search_toNat]

theorem after_search_le_length (cmp : USize → Ordering) (length : USize) :
    (after (search cmp length)).toNat ≤ length.toNat := by
  rw [after_search_toNat]
  exact RustBinarySearch.after_search_le _ _

/-- Exact midpoint/final read sequence of the unsigned loop. -/
def probes (cmp : USize → Ordering) (base size : USize) : List USize :=
  if _h : (1 : USize) < size then
    midpoint base size :: probes cmp (nextBase cmp base size) (remaining size)
  else [base]
termination_by size.toNat
decreasing_by
  exact remaining_lt size (by simpa only [USize.lt_iff_toNat_lt, USize.toNat_one] using _h)

def searchProbes (cmp : USize → Ordering) (length : USize) : List USize :=
  if length = 0 then [] else probes cmp 0 length

theorem probes_toNat (cmp : USize → Ordering) (base size : USize)
    (hfit : base.toNat + size.toNat < USize.size) :
    (probes cmp base size).map USize.toNat =
      RustBinarySearch.probes (fun index => cmp (USize.ofNat index))
        base.toNat size.toNat := by
  by_cases h : 1 < size.toNat
  · rw [probes, RustBinarySearch.probes]
    simp only [USize.lt_iff_toNat_lt, USize.toNat_one, h, ↓reduceDIte, List.map_cons]
    have hnext : (nextBase cmp base size).toNat + (remaining size).toNat < USize.size :=
      lt_of_le_of_lt (next_window_end_le cmp base size hfit) hfit
    rw [probes_toNat cmp (nextBase cmp base size) (remaining size) hnext,
      nextBase_toNat cmp base size hfit, remaining_toNat, midpoint_toNat base size hfit]
  · rw [probes, RustBinarySearch.probes]
    simp only [USize.lt_iff_toNat_lt, USize.toNat_one, h, ↓reduceDIte,
      List.map_cons, List.map_nil]
termination_by size.toNat
decreasing_by exact remaining_lt size h

theorem searchProbes_toNat (cmp : USize → Ordering) (length : USize) :
    (searchProbes cmp length).map USize.toNat =
      RustBinarySearch.searchProbes (fun index => cmp (USize.ofNat index)) length.toNat := by
  have hfit : (0 : USize).toNat + length.toNat < USize.size := by
    simpa using USize.toNat_lt_size length
  have hp := probes_toNat cmp 0 length hfit
  simp only [USize.toNat_zero] at hp
  have hziff : length = 0 ↔ length.toNat = 0 := by
    constructor
    · intro h
      simp [h]
    · intro h
      apply USize.toNat_inj.mp
      simpa using h
  by_cases hz : length.toNat = 0 <;>
    simp [searchProbes, RustBinarySearch.searchProbes, hziff, hz, hp]

theorem mem_searchProbes_lt (cmp : USize → Ordering) (length index : USize)
    (hmem : index ∈ searchProbes cmp length) : index.toNat < length.toNat := by
  have hm : index.toNat ∈ (searchProbes cmp length).map USize.toNat :=
    List.mem_map.mpr ⟨index, hmem, rfl⟩
  rw [searchProbes_toNat] at hm
  exact RustBinarySearch.mem_searchProbes_lt _ _ _ hm

theorem searchProbes_length (cmp : USize → Ordering) (length : USize) :
    (searchProbes cmp length).length = RustBinarySearch.comparisonCount length.toNat := by
  have h := congrArg List.length (searchProbes_toNat cmp length)
  simpa only [List.length_map, RustBinarySearch.searchProbes_length] using h

theorem comparison_count_independent (left right : USize → Ordering) (length : USize) :
    (searchProbes left length).length = (searchProbes right length).length := by
  rw [searchProbes_length, searchProbes_length]

end RegexRel.RustBinarySearchWord
