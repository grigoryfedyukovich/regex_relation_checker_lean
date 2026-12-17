module

public import RegexRel.RustBinarySearch
public import Init.Data.List.Pairwise
public import Init.Data.List.TakeDrop
public import Init.Data.Nat.Compare

@[expose] public section

/-!
# Sorted-key contracts for the source binary-search loop

The search recurrence is the Rust 1.99.1 loop, including its deliberate lack
of an early equality return. This module identifies its adjusted result with
the first strictly-greater key in a nondecreasing natural-key list. Repeated
keys are admitted; the inspected loop selects the last equal key, although
Rust's public API permits any equal occurrence.

`getD` only supplies a total executable accessor. Every correctness use is
proved in bounds, so its fallback value is irrelevant to the source result.
-/

namespace RegexRel.RustBinarySearchOrder

def boundary (keys : List Nat) (query : Nat) : Nat :=
  (keys.takeWhile (fun value => decide (value ≤ query))).length

def comparator (keys : List Nat) (query index : Nat) : Ordering :=
  compare (keys.getD index 0) query

def search (keys : List Nat) (query : Nat) : Except Nat Nat :=
  RustBinarySearch.search (comparator keys query) keys.length

theorem boundary_le_length (keys : List Nat) (query : Nat) :
    boundary keys query ≤ keys.length :=
  (List.takeWhile_sublist _).length_le

@[simp] theorem boundary_nil (query : Nat) : boundary [] query = 0 := rfl

theorem boundary_cons_le (head : Nat) (tail : List Nat) (query : Nat)
    (h : head ≤ query) : boundary (head :: tail) query = boundary tail query + 1 := by
  simp [boundary, h]

theorem boundary_cons_gt (head : Nat) (tail : List Nat) (query : Nat)
    (h : query < head) : boundary (head :: tail) query = 0 := by
  simp [boundary, Nat.not_le.mpr h]

theorem getD_eq_getElem (keys : List Nat) (index : Nat)
    (hindex : index < keys.length) : keys.getD index 0 = keys[index] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hindex]
  rfl

theorem getD_mem (keys : List Nat) (index : Nat) (hindex : index < keys.length) :
    keys.getD index 0 ∈ keys := by
  rw [getD_eq_getElem keys index hindex]
  exact List.getElem_mem hindex

/-- Sortedness makes the true prefix of the key predicate a complete threshold,
not merely a prefix whose later elements have unspecified comparisons. -/
theorem getD_le_iff_lt_boundary (keys : List Nat) (query index : Nat)
    (hsorted : keys.Pairwise (· ≤ ·)) (hindex : index < keys.length) :
    keys.getD index 0 ≤ query ↔ index < boundary keys query := by
  induction keys generalizing index with
  | nil => simp at hindex
  | cons head tail ih =>
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsorted
      by_cases h : head ≤ query
      · rw [boundary_cons_le head tail query h]
        cases index with
        | zero => simp [h]
        | succ index =>
            rw [List.getD_cons_succ]
            have hi : index < tail.length := by simpa using hindex
            simpa using ih index htail hi
      · rw [boundary_cons_gt head tail query (by omega)]
        cases index with
        | zero => simp [h]
        | succ index =>
            rw [List.getD_cons_succ]
            have hi : index < tail.length := by simpa using hindex
            have hle := hhead (tail.getD index 0) (getD_mem tail index hi)
            constructor <;> intro hbad <;> omega

theorem getD_gt_iff_boundary_le (keys : List Nat) (query index : Nat)
    (hsorted : keys.Pairwise (· ≤ ·)) (hindex : index < keys.length) :
    query < keys.getD index 0 ↔ boundary keys query ≤ index := by
  have h := getD_le_iff_lt_boundary keys query index hsorted hindex
  omega

theorem comparator_ne_gt_iff (keys : List Nat) (query index : Nat)
    (hsorted : keys.Pairwise (· ≤ ·)) (hindex : index < keys.length) :
    comparator keys query index ≠ .gt ↔ index < boundary keys query := by
  rw [comparator, Nat.compare_ne_gt]
  exact getD_le_iff_lt_boundary keys query index hsorted hindex

theorem getD_mono (keys : List Nat) (hsorted : keys.Pairwise (· ≤ ·))
    (left right : Nat) (hleft : left < keys.length) (hright : right < keys.length)
    (hle : left ≤ right) : keys.getD left 0 ≤ keys.getD right 0 := by
  rw [getD_eq_getElem keys left hleft, getD_eq_getElem keys right hright]
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · exact Nat.le_refl _
  · exact hsorted.rel_getElem_of_lt hleft hright hlt

theorem boundary_map {α : Type} (values : List α) (key : α → Nat) (query : Nat) :
    boundary (values.map key) query =
      (values.takeWhile (fun value => decide (key value ≤ query))).length := by
  simp only [boundary, List.takeWhile_map, List.length_map, Function.comp_def]

theorem getD_map_in_bounds {α : Type} (values : List α) (key : α → Nat)
    (fallback : α) (index : Nat) (hindex : index < values.length) :
    (values.map key).getD index 0 = key (values.getD index fallback) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hindex, Option.map_some, Option.getD_some]

/-- Exact equality of binary search's found/insertion adjustment and the
independent linear first-greater partition. -/
theorem after_search_eq_boundary (keys : List Nat) (query : Nat)
    (hsorted : keys.Pairwise (· ≤ ·)) :
    RustBinarySearch.after (search keys query) = boundary keys query := by
  exact RustBinarySearch.after_search_eq (comparator keys query) keys.length
    (boundary keys query) (boundary_le_length keys query)
    (fun index hindex => comparator_ne_gt_iff keys query index hsorted hindex)

theorem after_search_eq_boundary_strict (keys : List Nat) (query : Nat)
    (hsorted : keys.Pairwise (· < ·)) :
    RustBinarySearch.after (search keys query) = boundary keys query :=
  after_search_eq_boundary keys query (hsorted.imp Nat.le_of_lt)

/-- The inspected implementation returns the last equal position. Its public
Rust API only promises an equal position and does not freeze this tie choice. -/
theorem search_eq_boundary (keys : List Nat) (query : Nat)
    (hsorted : keys.Pairwise (· ≤ ·)) :
    search keys query =
      if boundary keys query = 0 then .error 0 else
      if keys.getD (boundary keys query - 1) 0 = query
        then .ok (boundary keys query - 1) else .error (boundary keys query) := by
  have h := RustBinarySearch.search_eq_threshold (comparator keys query) keys.length
    (boundary keys query) (boundary_le_length keys query)
    (fun index hindex => comparator_ne_gt_iff keys query index hsorted hindex)
  simpa only [search, comparator, Nat.compare_eq_eq] using h

/-- A found result is in bounds and points to the requested value, even if
callers did not establish sortedness. -/
theorem search_ok_imp (keys : List Nat) (query index : Nat)
    (hsearch : search keys query = .ok index) :
    index < keys.length ∧ keys.getD index 0 = query := by
  have h := RustBinarySearch.search_ok_imp (comparator keys query) keys.length index hsearch
  exact ⟨h.1, Nat.compare_eq_eq.mp h.2⟩

theorem search_error_le (keys : List Nat) (query index : Nat)
    (hsearch : search keys query = .error index) : index ≤ keys.length :=
  RustBinarySearch.search_error_le (comparator keys query) keys.length index hsearch

theorem found_index_add_one_eq_boundary (keys : List Nat) (query index : Nat)
    (hsorted : keys.Pairwise (· ≤ ·)) (hsearch : search keys query = .ok index) :
    index + 1 = boundary keys query := by
  have h := after_search_eq_boundary keys query hsorted
  rw [hsearch] at h
  exact h

theorem found_last (keys : List Nat) (query index : Nat)
    (hsorted : keys.Pairwise (· ≤ ·)) (hsearch : search keys query = .ok index)
    (later : Nat) (hlater : index < later) (hbound : later < keys.length) :
    query < keys.getD later 0 := by
  have hp := found_index_add_one_eq_boundary keys query index hsorted hsearch
  exact (getD_gt_iff_boundary_le keys query later hsorted hbound).mpr (by omega)

theorem found_rightmost_equal (keys : List Nat) (query index : Nat)
    (hsorted : keys.Pairwise (· ≤ ·)) (hsearch : search keys query = .ok index)
    (other : Nat) (hbound : other < keys.length) (hequal : keys.getD other 0 = query) :
    other ≤ index := by
  by_cases h : other ≤ index
  · exact h
  · have hgreater := found_last keys query index hsorted hsearch other (by omega) hbound
    omega

theorem error_index_eq_boundary (keys : List Nat) (query index : Nat)
    (hsorted : keys.Pairwise (· ≤ ·)) (hsearch : search keys query = .error index) :
    index = boundary keys query := by
  have h := after_search_eq_boundary keys query hsorted
  rw [hsearch] at h
  exact h

theorem error_predecessor_lt (keys : List Nat) (query index : Nat)
    (hsorted : keys.Pairwise (· ≤ ·)) (hsearch : search keys query = .error index)
    (hpositive : 0 < index) : keys.getD (index - 1) 0 < query := by
  have hp := error_index_eq_boundary keys query index hsorted hsearch
  have hb := search_error_le keys query index hsearch
  have hspec := search_eq_boundary keys query hsorted
  rw [hsearch, ← hp] at hspec
  by_cases hequal : keys.getD (index - 1) 0 = query
  · have hzero : index ≠ 0 := by omega
    rw [ite_eq_right hzero, ite_eq_left hequal] at hspec
    cases hspec
  · have hi : index - 1 < keys.length := by omega
    have hle := (getD_le_iff_lt_boundary keys query (index - 1) hsorted hi).mpr
      (by omega)
    omega

theorem error_before_lt (keys : List Nat) (query index : Nat)
    (hsorted : keys.Pairwise (· ≤ ·)) (hsearch : search keys query = .error index)
    (earlier : Nat) (hearlier : earlier < index) : keys.getD earlier 0 < query := by
  have hb := search_error_le keys query index hsearch
  have hpred := error_predecessor_lt keys query index hsorted hsearch (by omega)
  have hle := getD_mono keys hsorted earlier (index - 1) (by omega) (by omega) (by omega)
  omega

theorem error_after_gt (keys : List Nat) (query index : Nat)
    (hsorted : keys.Pairwise (· ≤ ·)) (hsearch : search keys query = .error index)
    (later : Nat) (hlater : index ≤ later) (hbound : later < keys.length) :
    query < keys.getD later 0 := by
  have hp := error_index_eq_boundary keys query index hsorted hsearch
  exact (getD_gt_iff_boundary_le keys query later hsorted hbound).mpr (by omega)

theorem error_absent (keys : List Nat) (query index : Nat)
    (hsorted : keys.Pairwise (· ≤ ·)) (hsearch : search keys query = .error index)
    (position : Nat) (hposition : position < keys.length) :
    keys.getD position 0 ≠ query := by
  rcases Nat.lt_or_ge position index with hbefore | hafter
  · have h := error_before_lt keys query index hsorted hsearch position hbefore
    omega
  · have h := error_after_gt keys query index hsorted hsearch position hafter hposition
    omega

/-- The complete insertion contract: the result is a valid insertion slot,
all earlier keys are smaller, and all later keys are larger. -/
theorem error_correct (keys : List Nat) (query index : Nat)
    (hsorted : keys.Pairwise (· ≤ ·)) (hsearch : search keys query = .error index) :
    index ≤ keys.length ∧
      (∀ earlier < index, keys.getD earlier 0 < query) ∧
      (∀ later, index ≤ later → later < keys.length → query < keys.getD later 0) := by
  exact ⟨search_error_le keys query index hsearch,
    fun earlier hearlier => error_before_lt keys query index hsorted hsearch earlier hearlier,
    fun later hlater hbound => error_after_gt keys query index hsorted hsearch later hlater hbound⟩

end RegexRel.RustBinarySearchOrder
