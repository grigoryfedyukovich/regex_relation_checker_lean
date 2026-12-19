module

public import RegexRel.MatchRelA1MirRefine

@[expose] public section
namespace RegexRel.MatchRelA1LookupArrays

open MatchRelA1MirDecode (Lookup)
open MatchRelA1MirCaptured (captured)
open MatchRelA1Execute (Outcome Closure.test Field.read)
open RustAstAdapter (CheckedSet)

/-- A window contains the first false position, possibly at its right
    boundary. Each recursive branch discards the probed element. -/
def partition {α : Type} (items : Array α) (holds : α → Bool) (base width : Nat) : Option Nat :=
  if positive : 0 < width then do
    let half := width / 2
    let next ← items[base + half]?
    if holds next then partition items holds (base + half + 1) (width - half - 1)
    else partition items holds base half
  else some base
termination_by width
decreasing_by all_goals omega

theorem window_probe {α : Type} (items : Array α) {base width : Nat}
    (positive : 0 < width) (fits : base + width ≤ items.size) :
    let half := width / 2
    base + half < items.size ∧
      (∃ item, items[base + half]? = some item) ∧
      base + half ≤ items.size ∧ base + half + 1 + (width - half - 1) ≤ items.size := by
  let half := width / 2
  have mid : base + half < items.size := by dsimp [half]; omega
  exact ⟨mid, ⟨items[base + half], Array.getElem?_eq_getElem mid⟩, by omega, by omega⟩

/-- Every recursive call has a valid half-open window. A true probe lies
    strictly before the boundary and a false probe is at or after it. -/
theorem partition_at {α : Type} (items : Array α) (holds : α → Bool) (cut base width : Nat)
    (partitioned : ∀ i : Fin items.size, holds items[i.val] = decide (i.val < cut))
    (low : base ≤ cut) (high : cut ≤ base + width) (fits : base + width ≤ items.size) :
    partition items holds base width = some cut := by
  induction width using Nat.strong_induction_on generalizing base with
  | ind width ih =>
    by_cases positive : 0 < width
    · obtain ⟨inside, _, leftFit, rightFit⟩ := window_probe items positive fits
      have read : items[base + width / 2]? = some items[base + width / 2] :=
        Array.getElem?_eq_getElem inside
      have bit := partitioned ⟨base + width / 2, inside⟩
      rw [partition]
      simp only [positive, dite_true, read, bind, Option.bind, bit, decide_eq_true_eq]
      by_cases below : base + width / 2 < cut
      · rw [ite_eq_left below]
        exact ih _ (by omega) _ (by omega) (by omega) rightFit
      · rw [ite_eq_right below]
        exact ih _ (by omega) _ low (by omega) leftFit
    · have same : base = cut := by omega
      simp [partition, positive, same]

theorem captured_partition_criterion (xs : CheckedSet) (ch : Scalar) :
    ∀ i : Fin xs.val.toArray.size,
      Closure.test captured.typedClosure ch.val xs.val.toArray[i.val] = decide (i.val < captured.cut xs.val ch) := by
  intro i
  have inside : i.val < xs.val.length := by simpa only [List.size_toArray] using i.isLt
  have startsBound : i.val < (xs.val.map Interval.lo).length := by simp only [List.length_map]; exact inside
  have criterion := MatchRelA1MirRefine.captured_predicate_partitioned xs ch i.val inside
  rw [RustBinarySearchOrder.getD_eq_getElem _ _ startsBound, List.getElem_map] at criterion
  simpa only [List.getElem_toArray, Closure.test, Lookup.typedClosure, Field.read,
    captured, MatchRelA1Image.Comparison.test] using criterion

theorem captured_partition (xs : CheckedSet) (ch : Scalar) :
    partition xs.val.toArray (Closure.test captured.typedClosure ch.val) 0 xs.val.toArray.size =
      some (captured.cut xs.val ch) := by
  have within : captured.cut xs.val ch ≤ xs.val.toArray.size := by
    rw [List.size_toArray]
    exact RustIntervals.partitionPoint_le xs.val ch.val
  exact partition_at _ _ _ _ _ (captured_partition_criterion xs ch) (Nat.zero_le _)
    (by simpa only [Nat.zero_add] using within) (by simp)

/-- The decoded guard, subtraction offset, bounds check and endpoint test
    act on the index returned by the physical interval search. -/
def eval (image : Lookup) (xs : Array Interval) (ch : Scalar) : Outcome := do
  let cut ← MatchRelA1Execute.requireSome .trap (partition xs (Closure.test image.typedClosure ch.val) 0 xs.size)
  if image.subtracts cut then
    if image.offset ≤ cut then
      match xs[cut - image.offset]? with
      | none => .error .trap
      | some edge => .ok (image.endpointCompare.test (Field.read image.endpointField edge) ch.val)
    else .error .trap
  else .ok image.shortResult

theorem captured_eval_eq (xs : CheckedSet) (ch : Scalar) :
    eval captured xs.val.toArray ch = MatchRelA1Execute.run 7 captured.lower xs.val ch := by
  rw [MatchRelA1MirDecode.lower_executes]
  unfold eval Lookup.eval
  rw [captured_partition]
  simp only [MatchRelA1Execute.requireSome, bind, Except.bind, List.getElem?_toArray]
  by_cases select : captured.subtracts (captured.cut xs.val ch) = true
  · rw [ite_eq_left select, ite_eq_left select]
    by_cases within : captured.offset ≤ captured.cut xs.val ch
    · rw [ite_eq_left within, ite_eq_left within]
      cases xs.val[captured.cut xs.val ch - captured.offset]? <;> rfl
    · rw [ite_eq_right within, ite_eq_right within]
  · rw [ite_eq_right select, ite_eq_right select]

theorem captured_contains (xs : CheckedSet) (ch : Scalar) :
    eval captured xs.val.toArray ch = .ok (RustIntervals.test xs.val ch) ∧
      (eval captured xs.val.toArray ch = .ok true ↔ ∃ edge ∈ xs.val, edge.contains ch = true) := by
  rw [captured_eval_eq]
  exact MatchRelA1MirRefine.translated_lookup_refines xs ch

theorem lookup_controls :
    eval captured #[] ⟨97, by decide⟩ = .ok false ∧
    eval captured #[⟨97, 97⟩, ⟨99, 103⟩] ⟨98, by decide⟩ = .ok false ∧
    eval captured #[⟨97, 97⟩, ⟨99, 103⟩] ⟨103, by decide⟩ = .ok true ∧
    eval MatchRelA1MirCaptured.predicateChanged #[⟨97, 97⟩] ⟨97, by decide⟩ = .ok false ∧
    eval MatchRelA1MirCaptured.endpointChanged #[⟨97, 97⟩] ⟨97, by decide⟩ = .ok false ∧
    eval MatchRelA1MirCaptured.offsetChanged #[⟨97, 97⟩] ⟨97, by decide⟩ = .error .trap := by
  repeat' apply And.intro
  all_goals cbv

end RegexRel.MatchRelA1LookupArrays
