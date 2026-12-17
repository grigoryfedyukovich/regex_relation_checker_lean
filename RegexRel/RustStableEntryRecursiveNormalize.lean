module

public import RegexRel.RustStableEntryNormalize

@[expose] public section

/-!
# Recursive normalizer using the admitted stable-sort entry

The source normalizer uses insertion sort through length twenty and the ordinary
stable-sort entry above that threshold.  Machine-size and allocation premises
are real execution preconditions, so this module does not quantify them away.
Instead it gives the large-list function a verified canonical fallback outside
the admitted domain.  On every admitted large list the function is definitionally
the source-entry result; on every list it still satisfies the sorting contract.
This makes the recursive application theorem total without mislabeling
out-of-domain lists as executable source calls.
-/

namespace RegexRel.RustStableEntryRecursiveNormalize

open RustAstAdapter (Expr)
open RustStableEntryWorkspace
open RustDebugFullNormalize (Ordered)

/-- Resource conditions needed to execute the ordinary large-list stable entry
at a particular list length. -/
def LargeResources (elementBytes heapCapacity length : Nat) : Prop :=
  length < RustDriftDriver.scaleBase ∧
    (stackCapacity elementBytes < requested length elementBytes ->
      requested length elementBytes <= heapCapacity)

/-- The stable-entry resource predicate is a concrete arithmetic condition, so
its admission test is computably decidable. -/
instance largeResourcesDecidable (elementBytes heapCapacity length : Nat) :
    Decidable (LargeResources elementBytes heapCapacity length) := by
  unfold LargeResources
  infer_instance

/-- Total large-list adapter: execute the modeled source entry exactly when its
resource conditions hold, otherwise use the already-verified canonical sort.
The fallback is a specification totalization only; it is not claimed as source
behavior for a resource-rejected input. -/
def entryLarge (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (entries : List Expr) : List Expr :=
  if h : LargeResources elementBytes heapCapacity entries.length then
    normalEntry RustDebugFullOrder.exprString smallElement elementBytes heapCapacity entries h.1
  else
    RustDebugFullNormalize.sort entries

/-- On an admitted list the total adapter is exactly the modeled source entry. -/
theorem entryLarge_eq_normalEntry (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (entries : List Expr) (h : LargeResources elementBytes heapCapacity entries.length) :
    entryLarge smallElement elementBytes heapCapacity entries =
      normalEntry RustDebugFullOrder.exprString smallElement elementBytes heapCapacity entries h.1 := by
  simpa only [entryLarge, dif_pos h]

/-- Every adapter result is the canonical full-Debug sorted permutation. -/
theorem entryLarge_eq_sort (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (entries : List Expr) :
    entryLarge smallElement elementBytes heapCapacity entries =
      RustDebugFullNormalize.sort entries := by
  by_cases h : LargeResources elementBytes heapCapacity entries.length
  · calc
      entryLarge smallElement elementBytes heapCapacity entries =
          normalEntry RustDebugFullOrder.exprString smallElement elementBytes heapCapacity entries h.1 :=
        entryLarge_eq_normalEntry smallElement elementBytes heapCapacity entries h
      _ = RustDebugFullNormalize.sort entries :=
        RustStableEntryNormalize.normalEntry_eq_sort smallElement elementBytes heapCapacity
          entries h.1 h.2
  · simpa only [entryLarge, dif_neg h]

theorem entryLarge_perm (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (entries : List Expr) :
    (entryLarge smallElement elementBytes heapCapacity entries).Perm entries := by
  rw [entryLarge_eq_sort]
  exact RustDebugFullNormalize.sort_perm entries

theorem entryLarge_sorted (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (entries : List Expr) :
    (entryLarge smallElement elementBytes heapCapacity entries).Pairwise Ordered := by
  rw [entryLarge_eq_sort]
  exact RustDebugFullNormalize.sort_sorted entries

/-- Above the source insertion threshold, an admitted call to `sortFront`
selects the ordinary stable entry exactly. -/
theorem sortFront_eq_normalEntry (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (entries : List Expr) (large : 20 < entries.length)
    (resources : LargeResources elementBytes heapCapacity entries.length) :
    RustInsertionSortNormalize.sortFront
        (entryLarge smallElement elementBytes heapCapacity) entries =
      normalEntry RustDebugFullOrder.exprString smallElement elementBytes heapCapacity entries
        resources.1 := by
  rw [RustInsertionSortNormalize.sortFront_large
    (entryLarge smallElement elementBytes heapCapacity) entries large,
    entryLarge_eq_normalEntry smallElement elementBytes heapCapacity entries resources]

/-- The complete small/large source sorting front is extensionally the canonical
full-Debug sorter. -/
theorem sortFront_eq_sort (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (entries : List Expr) :
    RustInsertionSortNormalize.sortFront
        (entryLarge smallElement elementBytes heapCapacity) entries =
      RustDebugFullNormalize.sort entries := by
  exact RustInsertionSortNormalize.sortFront_eq
    (entryLarge smallElement elementBytes heapCapacity)
    (fun xs _ => entryLarge_perm smallElement elementBytes heapCapacity xs)
    (fun xs _ => entryLarge_sorted smallElement elementBytes heapCapacity xs)
    entries

/-- Recursive application normalizer with the exact source small-list front and
an admitted stable-entry large-list path. -/
def normalizeWithEntry (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (r : Expr) : Expr :=
  RustInsertionSortNormalize.normalizeWithLarge
    (entryLarge smallElement elementBytes heapCapacity) r

/-- The recursive entry-backed normalizer is exactly the established verified
normalizer, including source spans. -/
theorem normalizeWithEntry_eq (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (r : Expr) :
    normalizeWithEntry smallElement elementBytes heapCapacity r =
      RustDebugFullNormalize.normalize r := by
  exact RustInsertionSortNormalize.normalizeWithLarge_eq
    (entryLarge smallElement elementBytes heapCapacity)
    (fun xs _ => entryLarge_perm smallElement elementBytes heapCapacity xs)
    (fun xs _ => entryLarge_sorted smallElement elementBytes heapCapacity xs)
    r

/-- Language preservation transfers immediately through exact syntax equality. -/
theorem normalizeWithEntry_correct (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (r : Expr) :
    (normalizeWithEntry smallElement elementBytes heapCapacity r).denote = r.denote := by
  rw [normalizeWithEntry_eq]
  exact RustDebugFullNormalize.normalize_correct r

/-- The application result is in the previously characterized recursive normal form. -/
theorem normalizeWithEntry_normalForm (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (r : Expr) :
    RustDebugNormalForm.NormalForm
      (normalizeWithEntry smallElement elementBytes heapCapacity r) := by
  rw [normalizeWithEntry_eq]
  exact RustDebugNormalForm.normalize_normalForm r

/-- Fixed points are exactly the established recursive normal forms. -/
theorem normalForm_iff_normalizeWithEntry_eq_self (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (r : Expr) :
    RustDebugNormalForm.NormalForm r ↔
      normalizeWithEntry smallElement elementBytes heapCapacity r = r := by
  rw [normalizeWithEntry_eq]
  exact RustDebugNormalForm.normalForm_iff_normalize_eq_self r

/-- Exact AST idempotence for the recursive entry-backed normalizer. -/
theorem normalizeWithEntry_idempotent (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (r : Expr) :
    normalizeWithEntry smallElement elementBytes heapCapacity
        (normalizeWithEntry smallElement elementBytes heapCapacity r) =
      normalizeWithEntry smallElement elementBytes heapCapacity r := by
  calc
    normalizeWithEntry smallElement elementBytes heapCapacity
        (normalizeWithEntry smallElement elementBytes heapCapacity r) =
      RustDebugFullNormalize.normalize
        (normalizeWithEntry smallElement elementBytes heapCapacity r) :=
      normalizeWithEntry_eq smallElement elementBytes heapCapacity _
    _ = RustDebugFullNormalize.normalize (RustDebugFullNormalize.normalize r) :=
      congrArg RustDebugFullNormalize.normalize
        (normalizeWithEntry_eq smallElement elementBytes heapCapacity r)
    _ = RustDebugFullNormalize.normalize r := RustDebugNormalForm.normalize_idempotent r
    _ = normalizeWithEntry smallElement elementBytes heapCapacity r :=
      (normalizeWithEntry_eq smallElement elementBytes heapCapacity r).symm

end RegexRel.RustStableEntryRecursiveNormalize
