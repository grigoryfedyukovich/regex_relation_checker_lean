module

public import RegexRel.MatchRelA4StepArrays

@[expose] public section
namespace RegexRel.MatchRelA4AcceptArrays

open RustNfaArena (Nfa)
open RustNfaSubset (Canonical checkedLoop checkedSearch)
open RustBinarySearchOrder (comparator)
open MatchRelA4NfaBoundary (adjacentAll Order)

/-- The loop retains the lower or upper half according to the midpoint
    comparison. Every inspected key is read from the executable array. -/
def loop (ids : Array Nat) (target base size : Nat) : Option Nat :=
  if large : 1 < size then do
    let mid := base + size / 2
    let key ← ids[mid]?
    let next := if compare key target = .gt then base else mid
    loop ids target next (size - size / 2)
  else some base
termination_by size
decreasing_by exact RustBinarySearch.remaining_lt large

def search (ids : Array Nat) (target : Nat) : Option (Except Nat Nat) :=
  if ids.size = 0 then some (.error 0) else do
    let position ← loop ids target 0 ids.size
    let key ← ids[position]?
    let relation := compare key target
    if relation = .eq then some (.ok position)
    else some (.error (position + if relation = .lt then 1 else 0))

theorem loop_eq (ids : Array Nat) (target base size : Nat) :
    loop ids target base size = checkedLoop ids.toList target base size := by
  induction size using Nat.strong_induction_on generalizing base with
  | ind size ih =>
    rw [loop, checkedLoop]
    by_cases large : 1 < size
    · simp only [large, dite_true, Array.getElem?_toList]
      cases ids[base + size / 2]? with
      | none => rfl
      | some key =>
        change loop ids target _ _ = checkedLoop ids.toList target _ _
        exact ih _ (RustBinarySearch.remaining_lt large) _
    · simp [large]

theorem search_eq (ids : Array Nat) (target : Nat) :
    search ids target = checkedSearch ids.toList target := by
  have empty : ids.toList.isEmpty = true ↔ ids.size = 0 := by
    rw [List.isEmpty_iff, ← List.length_eq_zero_iff, Array.length_toList]
  simp only [search, checkedSearch, empty, loop_eq, Array.length_toList, Array.getElem?_toList,
    bind, Option.bind, pure]

/-- Positive windows have bounded midpoint and final reads and leave a
    bounded nonempty window after either comparator branch. -/
theorem window (ids : Array Nat) (target base size : Nat)
    (positive : 0 < size) (fits : base + size ≤ ids.size) :
    base + size / 2 < ids.size ∧
      (∀ next ∈ [base, base + size / 2], next + (size - size / 2) ≤ ids.size) ∧
      0 < size - size / 2 ∧
      ∃ last < ids.size, loop ids target base size = some last := by
  have width : base + size ≤ ids.toList.length := by simpa only [Array.length_toList] using fits
  refine ⟨RustBinarySearch.midpoint_lt_length _ _ _ positive fits, ?_,
    RustBinarySearch.remaining_pos positive, ?_⟩
  · intro next member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> omega
  · have last := RustBinarySearch.loop_lt_length (comparator ids.toList target) base size
      ids.toList.length positive width
    exact ⟨_, by simpa only [Array.length_toList] using last,
      (loop_eq ..).trans (RustNfaSubset.checked_loop_exact _ _ _ _ width)⟩

theorem word_window (ids : Array Nat) (target base size : Nat) (positive : 0 < size)
    (fits : base + size ≤ ids.size) (machine : ids.size < 2^64) :
    let mid := base + size / 2
    (BitVec.ofNat 64 mid).toNat = mid ∧
      ∀ position, loop ids target base size = some position →
        position < ids.size ∧ (BitVec.ofNat 64 position).toNat = position := by
  obtain ⟨mid, _, _, last, inside, result⟩ := window ids target base size positive fits
  exact ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (mid.trans machine)], fun position h => by
    have same := Option.some.inj (h.symm.trans result)
    subst position
    exact ⟨inside, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (inside.trans machine)]⟩⟩

/-- The success position is an actual array index. The miss position is
    the insertion boundary with smaller keys before and greater keys after. -/
theorem search_sorted (ids : Array Nat) (target : Nat) (sorted : ids.toList.Pairwise (· ≤ ·)) :
    ∃ out, search ids target = some out ∧
      match out with
      | .ok i => ids[i]? = some target
      | .error i =>
        i ≤ ids.size ∧ (∀ j < i, ∃ key < target, ids[j]? = some key) ∧
          ∀ j, i ≤ j → j < ids.size → ∃ key > target, ids[j]? = some key := by
  have exactSearch := (search_eq ids target).trans (RustNfaSubset.checked_search_exact ids.toList target)
  refine ⟨_, exactSearch, ?_⟩
  have read (position : Nat) (inside : position < ids.toList.length) :
      ids[position]? = some (ids.toList.getD position 0) := by
    rw [← Array.getElem?_toList, RustBinarySearchOrder.getD_eq_getElem _ _ inside, List.getElem?_eq_getElem]
  cases model : RustBinarySearchOrder.search ids.toList target with
  | ok index =>
    obtain ⟨inside, found⟩ := RustBinarySearchOrder.search_ok_imp _ _ _ model
    exact (read index inside).trans (congrArg some found)
  | error index =>
    obtain ⟨inside, earlier, later⟩ := RustBinarySearchOrder.error_correct _ _ _ sorted model
    refine ⟨by simpa only [Array.length_toList] using inside, ?_, ?_⟩
    · intro pos before
      exact ⟨_, earlier pos before, read pos (before.trans_le inside)⟩
    · intro pos after bound
      have posFit : pos < ids.toList.length := by simpa only [Array.length_toList] using bound
      exact ⟨_, later pos after posFit, read pos posFit⟩

/-- The width-two check succeeds exactly for strictly increasing IDs.
    An unsuccessful comparison returns false through the same iterator. -/
theorem adjacent_true_iff (ids : List Nat) :
    adjacentAll Order.lt.windowTest ids = some true ↔ ids.Pairwise (· < ·) := by
  refine ⟨?_, MatchRelA4NfaBoundary.adjacent_sorted⟩
  induction ids with
  | nil => simp
  | cons first tail ih =>
    cases tail with
    | nil => simp
    | cons second rest =>
      intro passed
      have head : first < second := by
        by_contra denied
        simp [adjacentAll, Order.windowTest, denied] at passed
      have ordered : (second :: rest).Pairwise (· < ·) := ih (by
        simpa [adjacentAll, Order.windowTest, head] using passed)
      refine List.pairwise_cons.mpr ⟨?_, ordered⟩
      intro key member
      rcases List.mem_cons.mp member with rfl | later
      · exact head
      · exact head.trans ((List.pairwise_cons.mp ordered).1 key later)

def accept (graph : Nfa) (ids : List Nat) : Option Bool :=
  MatchRelA4NfaBoundaryCaptured.accept.run adjacentAll (fun xs target => search xs.toArray target) graph ids

theorem accept_eq (graph : Nfa) (ids : List Nat) :
    accept graph ids = MatchRelA4StepArrays.methods.accept graph ids := by
  have external : (fun xs target => search xs.toArray target) = checkedSearch := by
    funext xs target
    simpa only [List.toList_toArray] using search_eq xs.toArray target
  unfold accept
  rw [external]
  rfl

theorem accept_membership (graph : Nfa) (ids : List Nat) (canonical : Canonical graph.states.length ids) :
    accept graph ids = some (decide (graph.accept ∈ ids)) := by
  rw [accept_eq]
  exact MatchRelA4NfaBoundary.captured_accept_correct graph ids canonical

def methods : MatchRelA4Matches.Methods :=
  {MatchRelA4StepArrays.methods with accept := accept}

theorem methods_eq : methods = MatchRelA4StepArrays.methods := by
  have same : accept = MatchRelA4StepArrays.methods.accept := funext fun g => funext (accept_eq g)
  unfold methods
  rw [same]

theorem search_controls :
    search #[] 1 = some (.error 0) ∧
    search #[1, 4, 7, 8] 7 = some (.ok 2) ∧
    search #[1, 4, 7, 8] 3 = some (.error 1) ∧
    search #[1, 4, 7, 8] 10 = some (.error 4) ∧
    search #[3, 3, 5] 3 = some (.ok 1) ∧
    accept RustNfaStep.Controls.graph [2, 1] = none ∧
    accept RustNfaStep.Controls.graph [0, 1, 2] = some true := by
  repeat' apply And.intro
  all_goals cbv

end RegexRel.MatchRelA4AcceptArrays
