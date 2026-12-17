module

public import RegexRel.RustQuickSortRecursiveStable
public import RegexRel.RustQuickSortWhole

@[expose] public section

/-!
# Recursive quicksort canonical-output equality

Stage80 gives the source-shaped recursive evaluator the complete stable sorting
contract on successful scratch-fit calls. Stage50's `wholeModel` remains the
canonical extensional specification used by the surrounding driftsort proof.
This stage connects the two without redefining either side.

The key lemma is independent of quicksort: two lists that are nondecreasing by
the same key and preserve exactly the same subsequence for every key are equal.
This is the uniqueness principle needed for stable sorting when distinct values
may share a key. It is stronger than sorted-permutation uniqueness, because the
per-key subsequence hypothesis fixes the order inside every equal-key block.

The resulting refinement theorems identify both the auxiliary recursive state
and the top-level Stage49-budget evaluator with `wholeModel` under exactly the
successful-call premises already required by Stage79/80. `wholeModel` remains
the specification; the recursive evaluator stays downstream, avoiding an
import cycle with the Stage50 partition certificates used to define it.
-/

namespace RegexRel.RustQuickSortRecursiveCanonical

open RustQuickSortAncestorInvariant
open RustQuickSortRecursiveEval
open RustQuickSortRecursiveStable
open RustQuickSortWhole
open RustStableSmallSort (StableContract)

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

/-- A key-sorted list is uniquely determined by the exact subsequence carried
by each key. No permutation premise is needed: the per-key equalities already
fix every occurrence, while sortedness fixes the order of the key blocks. -/
theorem sorted_filter_key_unique (key : T -> K) :
    forall {left right : List T},
      left.Pairwise (fun a b => key a <= key b) ->
      right.Pairwise (fun a b => key a <= key b) ->
      (forall wanted,
        left.filter (fun x => decide (key x = wanted)) =
          right.filter (fun x => decide (key x = wanted))) ->
      left = right := by
  intro left
  induction left with
  | nil =>
      intro right hleft hright hfilter
      cases right with
      | nil => rfl
      | cons y ys =>
          have h := hfilter (key y)
          simp at h
  | cons x xs ih =>
      intro right hleft hright hfilter
      cases right with
      | nil =>
          have h := hfilter (key x)
          simp at h
      | cons y ys =>
          obtain ⟨hxAll, hxTail⟩ := List.pairwise_cons.mp hleft
          obtain ⟨hyAll, hyTail⟩ := List.pairwise_cons.mp hright

          have hxFiltered :
              x ∈ (x :: xs).filter (fun z => decide (key z = key x)) := by
            simp
          have hxFilteredRight :
              x ∈ (y :: ys).filter (fun z => decide (key z = key x)) := by
            rw [← hfilter (key x)]
            exact hxFiltered
          have hxRight : x ∈ y :: ys := (List.mem_filter.mp hxFilteredRight).1
          have hy_le_hx : key y <= key x := by
            rcases List.mem_cons.mp hxRight with hxy | hxmem
            · subst x
              exact le_rfl
            · exact hyAll x hxmem

          have hyFiltered :
              y ∈ (y :: ys).filter (fun z => decide (key z = key y)) := by
            simp
          have hyFilteredLeft :
              y ∈ (x :: xs).filter (fun z => decide (key z = key y)) := by
            rw [hfilter (key y)]
            exact hyFiltered
          have hyLeft : y ∈ x :: xs := (List.mem_filter.mp hyFilteredLeft).1
          have hx_le_hy : key x <= key y := by
            rcases List.mem_cons.mp hyLeft with hyx | hymem
            · subst y
              exact le_rfl
            · exact hxAll y hymem

          have hkey : key x = key y := le_antisymm hx_le_hy hy_le_hx
          have hhead : x = y := by
            have hyKey : key y = key x := hkey.symm
            have hcons :
                x :: xs.filter (fun z => decide (key z = key x)) =
                  y :: ys.filter (fun z => decide (key z = key x)) := by
              simpa [hyKey] using hfilter (key x)
            exact (List.cons.inj hcons).1
          subst y

          have htailFilter : forall wanted,
              xs.filter (fun z => decide (key z = wanted)) =
                ys.filter (fun z => decide (key z = wanted)) := by
            intro wanted
            by_cases hw : key x = wanted
            · have hcons :
                  x :: xs.filter (fun z => decide (key z = wanted)) =
                    x :: ys.filter (fun z => decide (key z = wanted)) := by
                simpa [hw] using hfilter wanted
              exact (List.cons.inj hcons).2
            · simpa [hw] using hfilter wanted

          exact congrArg (List.cons x) (ih hxTail hyTail htailFilter)

/-- Complete stable sorting contracts have a unique output for a fixed key and
input. The permutation fields are intentionally not needed by the proof; they
remain part of `StableContract` because callers also need occurrence
conservation independently. -/
theorem stableContract_output_unique (key : T -> K) (input left right : List T)
    (hleft : StableContract key input left)
    (hright : StableContract key input right) : left = right := by
  apply sorted_filter_key_unique key hleft.sorted hright.sorted
  intro wanted
  rw [hleft.stable wanted, hright.stable wanted]

/-- Every successful auxiliary recursive state computes the same canonical
stable result as Stage50 `wholeModel`. The ancestor lower-bound premise is the
one already required to obtain Stage79 sortedness. -/
theorem fallbackEvalAux_eq_wholeModel (key : T -> K) (policy : PivotRefPolicy T)
    (minimum scratchLength fuel : Nat) (ancestor : Option T) (entries : List T)
    (lower : AncestorLowerBound key ancestor entries)
    (hfit : entries.length <= scratchLength) :
    fallbackEvalAux key policy minimum scratchLength fuel ancestor entries =
      wholeModel key entries := by
  exact stableContract_output_unique key entries
    (fallbackEvalAux key policy minimum scratchLength fuel ancestor entries)
    (wholeModel key entries)
    (fallbackEvalAux_contract key policy minimum scratchLength fuel
      ancestor entries lower hfit)
    (wholeModel_contract key entries)

/-- At the source's initial absent ancestor and Stage49 budget, successful
scratch fit identifies the recursively computed quicksort output with the
canonical Stage50 caller specification. -/
theorem fallbackEval_eq_wholeModel (key : T -> K) (policy : PivotRefPolicy T)
    (minimum scratchLength : Nat) (entries : List T)
    (hfit : entries.length <= scratchLength) :
    fallbackEval key policy minimum scratchLength entries = wholeModel key entries := by
  exact stableContract_output_unique key entries
    (fallbackEval key policy minimum scratchLength entries)
    (wholeModel key entries)
    (fallbackEval_contract key policy minimum scratchLength entries hfit)
    (wholeModel_contract key entries)

end RegexRel.RustQuickSortRecursiveCanonical
