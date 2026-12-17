module

public import RegexRel.RustQuickSortRecursiveEntry
public import RegexRel.RustStableEntryRecursiveNormalize

@[expose] public section

/-!
# Full-Debug normalization through the recursive quicksort entry

Stage84 replaces the ordinary large stable-entry computation by the recursively
computed quicksort caller path while proving exact equality with the accepted
entry.  This stage routes the Stage71--72 full-Debug normalization layer through
that recursive entry.

The large-list adapter keeps the same resource test and the same specification-
only canonical fallback used by Stage72.  On every admitted list it executes
`recursiveNormalEntry`; pointwise it is exactly the accepted `entryLarge`
adapter.  Representative selection and the complete recursive normalizer can
therefore be transported through exact equality rather than reproved.

Whole-expression resource admission remains separate: the next stage must show
that every large list actually encountered by an admitted source normalization
satisfies `LargeResources`, eliminating the fallback on that execution.
-/

namespace RegexRel.RustQuickSortRecursiveNormalize

open RustAstAdapter (Expr)
open RustStableEntryWorkspace
open RustStableEntryRecursiveNormalize
open RustQuickSortRecursiveEntry

/-- Total large-list adapter whose admitted branch executes the Stage84
recursive stable entry.  The rejected branch is the same specification-only
canonical fallback used by Stage72. -/
noncomputable def recursiveEntryLarge (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (entries : List Expr) : List Expr :=
  if h : LargeResources elementBytes heapCapacity entries.length then
    recursiveNormalEntry RustDebugFullOrder.exprString smallElement elementBytes heapCapacity
      entries h.1
  else
    RustDebugFullNormalize.sort entries

/-- On an admitted large-list call the adapter executes the recursive entry
exactly. -/
theorem recursiveEntryLarge_eq_recursiveNormalEntry (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (entries : List Expr)
    (h : LargeResources elementBytes heapCapacity entries.length) :
    recursiveEntryLarge smallElement elementBytes heapCapacity entries =
      recursiveNormalEntry RustDebugFullOrder.exprString smallElement elementBytes heapCapacity
        entries h.1 := by
  simpa only [recursiveEntryLarge, dif_pos h]

/-- The Stage84 recursive-entry adapter is pointwise identical to the accepted
Stage72 large-list adapter. -/
theorem recursiveEntryLarge_eq_entryLarge (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (entries : List Expr) :
    recursiveEntryLarge smallElement elementBytes heapCapacity entries =
      entryLarge smallElement elementBytes heapCapacity entries := by
  by_cases h : LargeResources elementBytes heapCapacity entries.length
  · rw [recursiveEntryLarge_eq_recursiveNormalEntry smallElement elementBytes heapCapacity
      entries h,
      entryLarge_eq_normalEntry smallElement elementBytes heapCapacity entries h]
    exact recursiveNormalEntry_eq_normalEntry RustDebugFullOrder.exprString smallElement
      elementBytes heapCapacity entries h.1 h.2
  · simp only [recursiveEntryLarge, entryLarge, dif_neg h]

/-- The recursive large adapter therefore has the canonical full-Debug output. -/
theorem recursiveEntryLarge_eq_sort (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (entries : List Expr) :
    recursiveEntryLarge smallElement elementBytes heapCapacity entries =
      RustDebugFullNormalize.sort entries := by
  rw [recursiveEntryLarge_eq_entryLarge]
  exact entryLarge_eq_sort smallElement elementBytes heapCapacity entries

/-- Above the insertion threshold an admitted sorting front executes the exact
Stage84 recursive entry. -/
theorem sortFront_eq_recursiveNormalEntry (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (entries : List Expr)
    (large : 20 < entries.length)
    (resources : LargeResources elementBytes heapCapacity entries.length) :
    RustInsertionSortNormalize.sortFront
        (recursiveEntryLarge smallElement elementBytes heapCapacity) entries =
      recursiveNormalEntry RustDebugFullOrder.exprString smallElement elementBytes heapCapacity
        entries resources.1 := by
  rw [RustInsertionSortNormalize.sortFront_large
    (recursiveEntryLarge smallElement elementBytes heapCapacity) entries large,
    recursiveEntryLarge_eq_recursiveNormalEntry smallElement elementBytes heapCapacity entries
      resources]

/-- Source-shaped sort/dedup through the recursive entry retains exactly one
representative of every input kind. -/
theorem recursiveEntry_alternatives_existsUnique (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (entries : List Expr)
    {x : Expr} (hx : x ∈ entries) :
    ∃! r,
      r ∈ RustVecDedup.run Expr.sameKind
        (recursiveEntryLarge smallElement elementBytes heapCapacity entries) ∧
      r.sameKind x = true := by
  rw [recursiveEntryLarge_eq_entryLarge]
  rw [entryLarge_eq_sort]
  rw [RustVecDedup.run_eq_dedupAdjacent]
  exact RustDebugKindRepresentatives.alternatives_existsUnique entries hx

/-- The representative selected through the recursive entry is the least full
Debug text in its input kind. -/
theorem recursiveEntry_alternatives_least_debug (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (entries : List Expr) {r x : Expr}
    (hr : r ∈ RustVecDedup.run Expr.sameKind
      (recursiveEntryLarge smallElement elementBytes heapCapacity entries))
    (hx : x ∈ entries) (hk : r.sameKind x = true) :
    RustDebugFullOrder.exprString r ≤ RustDebugFullOrder.exprString x := by
  rw [recursiveEntryLarge_eq_sort, RustVecDedup.run_eq_dedupAdjacent] at hr
  exact RustDebugKindRepresentatives.alternatives_least_debug entries hr hx hk

/-- Exactly one member of every represented kind survives the recursive-entry
sort/dedup path. -/
theorem recursiveEntry_alternatives_class_count (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (entries : List Expr)
    {x : Expr} (hx : x ∈ entries) :
    ((RustVecDedup.run Expr.sameKind
      (recursiveEntryLarge smallElement elementBytes heapCapacity entries)).filter
        (fun r => r.sameKind x)).length = 1 := by
  rw [recursiveEntryLarge_eq_sort, RustVecDedup.run_eq_dedupAdjacent]
  exact RustDebugKindRepresentatives.alternatives_class_count entries hx

/-- The kinds represented after recursive-entry sort/dedup are exactly the input
kind classes. -/
theorem recursiveEntry_alternatives_classes_exact (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (entries : List Expr) (x : Expr) :
    (∃ r ∈ RustVecDedup.run Expr.sameKind
        (recursiveEntryLarge smallElement elementBytes heapCapacity entries),
        r.sameKind x = true) ↔
      ∃ r ∈ entries, r.sameKind x = true := by
  rw [recursiveEntryLarge_eq_sort, RustVecDedup.run_eq_dedupAdjacent]
  exact RustDebugKindRepresentatives.alternatives_classes_exact entries x

/-- Recursive application normalizer whose large sorting front is the Stage84
recursive entry adapter. -/
noncomputable def normalizeWithRecursiveEntry (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (r : Expr) : Expr :=
  RustInsertionSortNormalize.normalizeWithLarge
    (recursiveEntryLarge smallElement elementBytes heapCapacity) r

/-- Pointwise equality of the large adapters transports through the whole
recursive normalizer exactly. -/
theorem normalizeWithRecursiveEntry_eq_normalizeWithEntry (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (r : Expr) :
    normalizeWithRecursiveEntry smallElement elementBytes heapCapacity r =
      normalizeWithEntry smallElement elementBytes heapCapacity r := by
  have hlarge :
      recursiveEntryLarge smallElement elementBytes heapCapacity =
        entryLarge smallElement elementBytes heapCapacity := by
    funext entries
    exact recursiveEntryLarge_eq_entryLarge smallElement elementBytes heapCapacity entries
  simp only [normalizeWithRecursiveEntry, normalizeWithEntry, hlarge]

/-- The recursive-entry normalizer is exactly the established verified full-
Debug normalizer, including source spans. -/
theorem normalizeWithRecursiveEntry_eq (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (r : Expr) :
    normalizeWithRecursiveEntry smallElement elementBytes heapCapacity r =
      RustDebugFullNormalize.normalize r := by
  rw [normalizeWithRecursiveEntry_eq_normalizeWithEntry]
  exact normalizeWithEntry_eq smallElement elementBytes heapCapacity r

/-- Language preservation transfers through exact normalizer equality. -/
theorem normalizeWithRecursiveEntry_correct (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (r : Expr) :
    (normalizeWithRecursiveEntry smallElement elementBytes heapCapacity r).denote = r.denote := by
  rw [normalizeWithRecursiveEntry_eq]
  exact RustDebugFullNormalize.normalize_correct r

/-- The recursive-entry normalizer produces the established recursive normal
form. -/
theorem normalizeWithRecursiveEntry_normalForm (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (r : Expr) :
    RustDebugNormalForm.NormalForm
      (normalizeWithRecursiveEntry smallElement elementBytes heapCapacity r) := by
  rw [normalizeWithRecursiveEntry_eq]
  exact RustDebugNormalForm.normalize_normalForm r

/-- Fixed points of the recursive-entry normalizer are exactly the established
normal forms. -/
theorem normalForm_iff_normalizeWithRecursiveEntry_eq_self (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (r : Expr) :
    RustDebugNormalForm.NormalForm r ↔
      normalizeWithRecursiveEntry smallElement elementBytes heapCapacity r = r := by
  rw [normalizeWithRecursiveEntry_eq]
  exact RustDebugNormalForm.normalForm_iff_normalize_eq_self r

/-- Exact AST idempotence transfers unchanged to the recursive-entry
normalizer. -/
theorem normalizeWithRecursiveEntry_idempotent (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (r : Expr) :
    normalizeWithRecursiveEntry smallElement elementBytes heapCapacity
        (normalizeWithRecursiveEntry smallElement elementBytes heapCapacity r) =
      normalizeWithRecursiveEntry smallElement elementBytes heapCapacity r := by
  calc
    normalizeWithRecursiveEntry smallElement elementBytes heapCapacity
        (normalizeWithRecursiveEntry smallElement elementBytes heapCapacity r) =
      RustDebugFullNormalize.normalize
        (normalizeWithRecursiveEntry smallElement elementBytes heapCapacity r) :=
      normalizeWithRecursiveEntry_eq smallElement elementBytes heapCapacity _
    _ = RustDebugFullNormalize.normalize (RustDebugFullNormalize.normalize r) :=
      congrArg RustDebugFullNormalize.normalize
        (normalizeWithRecursiveEntry_eq smallElement elementBytes heapCapacity r)
    _ = RustDebugFullNormalize.normalize r := RustDebugNormalForm.normalize_idempotent r
    _ = normalizeWithRecursiveEntry smallElement elementBytes heapCapacity r :=
      (normalizeWithRecursiveEntry_eq smallElement elementBytes heapCapacity r).symm

end RegexRel.RustQuickSortRecursiveNormalize
