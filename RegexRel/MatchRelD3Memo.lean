module

public import RegexRel.RustPartialDag

@[expose] public section
namespace RegexRel.MatchRelD3

open RustResidualAlgebra RustPartialDag RustDerivativeCarrier

abbrev MemoKey := Nat × Option Reg

def mark (key : MemoKey) (state : Memo) : Memo :=
  {state with entries := insert key state.entries}

/-- The traversal reachable below a DAG node cannot encounter a pointer
which is still active higher on the stack. -/
theorem walk_mark_ancestor (g : Dag) (i : Nat) (tail : Reg) (state : Memo) (key : MemoKey)
    (above : i < key.1) :
    walk g i tail (mark key state) = mark key (walk g i tail state) := by
  induction i using Nat.strong_induction_on generalizing tail state with
  | ind i ih =>
    have distinct : (i, context tail) ≠ key :=
      fun eq => (Nat.ne_of_lt above) (congrArg Prod.fst eq)
    have present : (i, context tail) ∈ (mark key state).entries ↔
        (i, context tail) ∈ state.entries := by simp [mark, distinct]
    rw [walk.eq_def g i tail (mark key state), walk.eq_def g i tail state]
    simp only [present]
    by_cases seen : (i, context tail) ∈ state.entries
    · simp only [ite_eq_left seen]
    · simp only [ite_eq_right seen]
      cases op : g i with
      | empty => simp [mark, Finset.insert_comm]
      | leaf r normal =>
        dsimp only
        by_cases gone : (if tail = Reg.eps then r else thenReg r tail) = .null <;>
          simp [mark, gone, Finset.insert_comm]
      | union a b =>
        dsimp only
        rw [ih a.val a.isLt tail state (a.isLt.trans above),
          ih b.val b.isLt tail (walk g a.val tail state) (b.isLt.trans above)]
        simp [mark, Finset.insert_comm]
      | many children =>
        dsimp only
        have foldMark (xs : List (Fin i)) (init : Memo) :
            xs.foldl (fun st j => walk g j.val tail st) (mark key init) =
              mark key (xs.foldl (fun st j => walk g j.val tail st) init) := by
          induction xs generalizing init with
          | nil => rfl
          | cons j rest h =>
            simp only [List.foldl_cons]
            rw [ih j.val j.isLt tail init (j.isLt.trans above), h]
        rw [foldMark]
        simp [mark, Finset.insert_comm]
      | thenAll child pending normal =>
        dsimp only
        rw [ih child.val child.isLt _ state (child.isLt.trans above)]
        simp [mark, Finset.insert_comm]

/-- Memoize the complete pointer-and-tail key before visiting any child,
as the Rust walk does when it follows a shared reference. -/
def walkAtEntry (g : Dag) (i : Nat) (tail : Reg) (state : Memo) : Memo :=
  let key := (i, context tail)
  if key ∈ state.entries then state
  else
    let marked := mark key state
    match g i with
    | .empty => marked
    | .leaf r _ =>
      let applied := if tail = .eps then r else thenReg r tail
      if applied = .null then marked else {marked with collected := insert applied marked.collected}
    | .union a b => walkAtEntry g b.val tail (walkAtEntry g a.val tail marked)
    | .many group => group.foldl (fun st j => walkAtEntry g j.val tail st) marked
    | .thenAll child pending _ =>
      let combined := if tail = .eps then pending else thenReg pending tail
      walkAtEntry g child.val combined marked
termination_by i
decreasing_by all_goals exact Fin.isLt _

theorem entry_memo_exact (g : Dag) (i : Nat) (tail : Reg) (state : Memo) :
    walkAtEntry g i tail state = walk g i tail state := by
  induction i using Nat.strong_induction_on generalizing tail state with
  | ind i ih =>
    rw [walkAtEntry, walk.eq_def g i tail state]
    dsimp only
    by_cases seen : (i, context tail) ∈ state.entries
    · simp only [ite_eq_left seen]
    · simp only [ite_eq_right seen]
      cases op : g i with
      | empty => rfl
      | leaf r normal =>
        dsimp only
        by_cases gone : (if tail = Reg.eps then r else thenReg r tail) = .null <;>
          simp [mark, gone]
      | union a b =>
        dsimp only
        rw [ih a.val a.isLt, ih b.val b.isLt,
          walk_mark_ancestor g a.val tail state _ a.isLt,
          walk_mark_ancestor g b.val tail _ _ b.isLt]
        rfl
      | many children =>
        dsimp only
        have foldEntry (xs : List (Fin i)) (init : Memo) :
            xs.foldl (fun st j => walkAtEntry g j.val tail st) (mark (i, context tail) init) =
              mark (i, context tail) (xs.foldl (fun st j => walk g j.val tail st) init) := by
          induction xs generalizing init with
          | nil => rfl
          | cons j rest h =>
            simp only [List.foldl_cons]
            rw [ih j.val j.isLt, walk_mark_ancestor g j.val tail init _ j.isLt, h]
        exact foldEntry children state
      | thenAll child pending normal =>
        dsimp only
        rw [ih child.val child.isLt, walk_mark_ancestor g child.val _ state _ child.isLt]
        rfl

theorem entry_memo_contributions (g : Dag) (i : Nat) (tail : Reg)
    (normal : tail.Normal) (state : Memo) (valid : Valid g state) :
    Valid g (walkAtEntry g i tail state) ∧
      (walkAtEntry g i tail state).collected = state.collected ∪ attachTail (eager g i) tail := by
  rw [entry_memo_exact]
  exact walk_correct g i tail normal state valid

end RegexRel.MatchRelD3
