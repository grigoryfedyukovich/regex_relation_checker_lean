module

public import RegexRel.RustNfaClosure
public import RegexRel.RustBinarySearchOrder

@[expose] public section

namespace RegexRel.RustNfaSubset

open RustNfaArena

def enumerateFrom : Nat → List Bool → List Nat
  | _, [] => []
  | start, bit :: later =>
    if bit then start :: enumerateFrom (start + 1) later else enumerateFrom (start + 1) later

def enumerateMarks (marks : List Bool) : List Nat := enumerateFrom 0 marks

theorem enumerate_from_membership (marks : List Bool) (base id : Nat) :
    id ∈ enumerateFrom base marks ↔ ∃ index, id = base + index ∧ marks[index]? = some true := by
  induction marks generalizing base with
  | nil => simp [enumerateFrom]
  | cons marked marks ih =>
    constructor
    · intro present
      cases marked with
      | true =>
        simp only [enumerateFrom, ↓reduceIte, List.mem_cons] at present
        rcases present with rfl | later
        · exact ⟨0, by omega, rfl⟩
        · obtain ⟨j, equal, seen⟩ := (ih (base + 1)).mp later
          exact ⟨j + 1, by omega, seen⟩
      | false =>
        have later : id ∈ enumerateFrom (base + 1) marks := by simpa [enumerateFrom] using present
        obtain ⟨j, equal, seen⟩ := (ih (base + 1)).mp later
        exact ⟨j + 1, by omega, seen⟩
    · rintro ⟨index, rfl, included⟩
      cases index with
      | zero =>
        have truth : marked = true := Option.some.inj included
        simp [enumerateFrom, truth]
      | succ index =>
        have later : base + (index + 1) ∈ enumerateFrom (base + 1) marks :=
          (ih (base + 1)).mpr ⟨index, by omega, included⟩
        cases marked <;> simp [enumerateFrom, later]

private theorem enumerate_order (marks : List Bool) (base : Nat) :
    (enumerateFrom base marks).Pairwise (· < ·) ∧
      (enumerateFrom base marks).length ≤ marks.length := by
  induction marks generalizing base with
  | nil => simp [enumerateFrom]
  | cons marked marks ih =>
    obtain ⟨pairwise, length⟩ := ih (base + 1)
    cases marked with
    | false => exact ⟨pairwise, by simp [enumerateFrom]; omega⟩
    | true =>
      constructor
      · simp only [enumerateFrom, ↓reduceIte, List.pairwise_cons]
        refine ⟨fun next present => ?_, pairwise⟩
        obtain ⟨j, follows, seen⟩ := (enumerate_from_membership marks (base + 1) next).mp present
        omega
      · simp [enumerateFrom]
        exact length

def Canonical (count : Nat) (ids : List Nat) : Prop :=
  ids.Pairwise (· < ·) ∧ ∀ id ∈ ids, id < count

theorem enumerate_marks_contract (marks : List Bool) :
    Canonical marks.length (enumerateMarks marks) ∧
      (enumerateMarks marks).Nodup ∧ (enumerateMarks marks).length ≤ marks.length ∧
      ∀ id, id ∈ enumerateMarks marks ↔ marks[id]? = some true := by
  have membership (id : Nat) : id ∈ enumerateMarks marks ↔ marks[id]? = some true := by
    simpa [enumerateMarks] using enumerate_from_membership marks 0 id
  obtain ⟨ordered, bound⟩ := enumerate_order marks 0
  refine ⟨⟨ordered, ?_⟩, List.Pairwise.imp Nat.ne_of_lt ordered, bound, membership⟩
  intro id present
  exact (List.getElem?_eq_some_iff.mp ((membership _).mp present)).1

def closureSubset (nfa : Nfa) (capacity : Nat) (seeds : List Nat) : Option (List Nat) :=
  (RustNfaClosure.closureMarks nfa capacity seeds).map enumerateMarks

theorem closure_canonical (resources : Resources) (nfa : Nfa) (wf : NfaWF resources nfa)
    (capacity : Nat) (reserve : nfa.states.length ≤ capacity) (seeds : List Nat)
    (valid : ∀ seed ∈ seeds, seed < nfa.states.length) :
    ∃ ids, closureSubset nfa capacity seeds = some ids ∧
      Canonical nfa.states.length ids ∧ ids.Nodup ∧ ids.length ≤ nfa.states.length ∧
      ∀ id, id ∈ ids ↔ RustNfaClosure.Reach nfa seeds id := by
  obtain ⟨marks, succeeded, size, same⟩ :=
    RustNfaClosure.closure_marks_contract resources nfa wf capacity reserve seeds valid
  obtain ⟨canonical, unique, count, projected⟩ := enumerate_marks_contract marks
  exact ⟨enumerateMarks marks, by simp [closureSubset, succeeded], size ▸ canonical, unique, size ▸ count,
    fun id => (projected id).trans (same id)⟩

theorem canonical_eq_iff_set_eq {count : Nat} {left right : List Nat}
    (a : Canonical count left) (b : Canonical count right) :
    left = right ↔ ∀ id, id ∈ left ↔ id ∈ right := by
  constructor
  · rintro rfl _
    rfl
  · intro same
    have perm : left.Perm right :=
      List.perm_ext_iff_of_nodup
        (a.1.imp (fun lt => Nat.ne_of_lt lt))
        (b.1.imp (fun lt => Nat.ne_of_lt lt)) |>.mpr same
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => Nat.le_antisymm hab hba)
      (a.1.imp Nat.le_of_lt) (b.1.imp Nat.le_of_lt) perm

def checkedLoop (ids : List Nat) (target base size : Nat) : Option Nat :=
  if large : 1 < size then do
    let key ← ids[base + size / 2]?
    let next := if compare key target = .gt then base else base + size / 2
    checkedLoop ids target next (size - size / 2)
  else some base
termination_by size
decreasing_by exact RustBinarySearch.remaining_lt large

theorem checked_loop_exact (ids : List Nat) (target base size : Nat)
    (fit : base + size ≤ ids.length) :
    checkedLoop ids target base size =
      some (RustBinarySearch.loop (RustBinarySearchOrder.comparator ids target) base size) := by
  induction size using Nat.strong_induction_on generalizing base with
  | ind size ih =>
    by_cases large : 1 < size
    · let middle := base + size / 2
      have bound := RustBinarySearch.midpoint_lt_length base size ids.length (by omega) fit
      have actual : ids[middle]? = some (ids.getD middle 0) := by
        rw [RustBinarySearchOrder.getD_eq_getElem ids middle bound, List.getElem?_eq_getElem]
      rw [checkedLoop, RustBinarySearch.loop_step _ _ _ large]
      simp only [large, ↓reduceDIte, show ids[base + size / 2]? = _ from actual]
      let cmp := RustBinarySearchOrder.comparator ids target
      change checkedLoop ids target (RustBinarySearch.nextBase cmp base size) (size - size / 2) = _
      exact ih _ (RustBinarySearch.remaining_lt large) _
        ((RustBinarySearch.next_window_end_le cmp base size).trans fit)
    · rw [checkedLoop, RustBinarySearch.loop_stop _ _ _ (by omega)]
      simp [large]

def checkedSearch (ids : List Nat) (target : Nat) : Option (Except Nat Nat) :=
  if ids.isEmpty then some (.error 0) else do
    let position ← checkedLoop ids target 0 ids.length
    let key ← ids[position]?
    let relation := compare key target
    if relation = .eq then pure (.ok position)
    else pure (.error (position + if relation = .lt then 1 else 0))

theorem checked_search_exact (ids : List Nat) (target : Nat) :
    checkedSearch ids target = some (RustBinarySearchOrder.search ids target) := by
  cases ids with
  | nil => rfl
  | cons first tail =>
    let ids := first :: tail
    let cmp := RustBinarySearchOrder.comparator ids target
    let i := RustBinarySearch.loop cmp 0 ids.length
    have valid : i < ids.length := RustBinarySearch.loop_lt_length cmp 0 ids.length ids.length (by simp [ids]) (by simp)
    have exactRead : ids[i]? = some (ids.getD i 0) := by
      rw [RustBinarySearchOrder.getD_eq_getElem ids i valid, List.getElem?_eq_getElem]
    change checkedSearch ids target = _
    unfold checkedSearch RustBinarySearchOrder.search
    simp only [ids, List.isEmpty_cons, ↓reduceIte, Bool.false_eq_true]
    rw [checked_loop_exact _ _ _ _ (by simp)]
    change (do let key ← ids[i]?; _) = _
    rw [exactRead, RustBinarySearch.search_eq_of_pos _ _ (by simp)]
    change (if compare (ids.getD i 0) target = .eq then some (.ok i)
      else some (.error (i + if compare (ids.getD i 0) target = .lt then 1 else 0))) =
      some (RustBinarySearch.finish cmp i)
    unfold RustBinarySearch.finish
    change _ = some (if compare (ids.getD i 0) target = .eq then Except.ok (ε := Nat) i
      else Except.error (α := Nat) (i + if compare (ids.getD i 0) target = .lt then 1 else 0))
    split <;> rfl

def accepting (nfa : Nfa) (ids : List Nat) : Option Bool :=
  (checkedSearch ids nfa.accept).map (fun answer => match answer with | .ok _ => true | .error _ => false)

theorem isAccepting_correct (nfa : Nfa) (ids : List Nat) (admitted : Canonical nfa.states.length ids) :
    accepting nfa ids = some (decide (nfa.accept ∈ ids)) := by
  let key := nfa.accept
  have order := admitted.1.imp Nat.le_of_lt
  rw [accepting, checked_search_exact]
  change (some (RustBinarySearchOrder.search ids key)).map _ = some (decide (key ∈ ids))
  by_cases present : key ∈ ids
  · obtain ⟨i, bound, read⟩ := List.mem_iff_getElem.mp present
    have found : ids.getD i 0 = key := (RustBinarySearchOrder.getD_eq_getElem ids i bound).trans read
    have before := (RustBinarySearchOrder.getD_le_iff_lt_boundary ids key i order bound).mp (found ▸ Nat.le_refl _)
    let last := RustBinarySearchOrder.boundary ids key - 1
    have lastBound : last < ids.length := by
      have := RustBinarySearchOrder.boundary_le_length ids key
      dsimp only [last]
      omega
    have hi : i ≤ last := by dsimp only [last]; omega
    have lower := (RustBinarySearchOrder.getD_mono ids order i last bound lastBound hi)
    have upper := (RustBinarySearchOrder.getD_le_iff_lt_boundary ids key last order lastBound).mpr (by dsimp only [last]; omega)
    have equals : ids.getD last 0 = key := Nat.le_antisymm upper (found ▸ lower)
    have positive : RustBinarySearchOrder.boundary ids key ≠ 0 := by omega
    have answer : RustBinarySearchOrder.search ids key = .ok last := by
      rw [RustBinarySearchOrder.search_eq_boundary _ _ order, ite_eq_right positive]
      change (if ids.getD last 0 = key then Except.ok last else Except.error _) = _
      rw [ite_eq_left equals]
    rw [answer]
    simp [present]
  · cases computed : RustBinarySearchOrder.search ids key with
    | error index => simp [present]
    | ok index =>
      have hit := RustBinarySearchOrder.search_ok_imp ids key index computed
      have inList := RustBinarySearchOrder.getD_mem ids index hit.1
      exact False.elim (present (hit.2 ▸ inList))

def checkExternal (count : Nat) (ids : List Nat) : Bool :=
  decide (ids.Pairwise (· < ·)) && ids.all (fun id => decide (id < count))

theorem checkExternal_iff (count : Nat) (ids : List Nat) :
    checkExternal count ids = true ↔ Canonical count ids := by
  simp [checkExternal, Canonical, List.all_eq_true]

namespace Controls

theorem boolean_extremes :
    enumerateMarks [false, false, false] = [] ∧ enumerateMarks [true, true, true] = [0, 1, 2] :=
  by decide +kernel

theorem repeated_seeds_storage :
    closureSubset RustNfaClosure.Controls.cycle 4 [0, 0] = some [0, 1, 2] := by decide +kernel

theorem accepts_first_and_last :
    accepting RustNfaClosure.Controls.cycle [2, 3] = some true ∧
      accepting RustNfaClosure.Controls.cycle [0, 2] = some true ∧
      accepting RustNfaClosure.Controls.cycle [] = some false := by decide +kernel

theorem reject_unsorted_external : checkExternal 4 [2, 1] = false := by decide +kernel

end Controls

end RegexRel.RustNfaSubset
