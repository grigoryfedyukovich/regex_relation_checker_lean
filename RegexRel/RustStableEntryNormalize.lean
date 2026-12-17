module

public import RegexRel.RustStableEntryRootSlot
public import RegexRel.RustInsertionSortNormalize

@[expose] public section

/-!
# Full-Debug normalization through the stable-sort entry

This stage returns the integrated stable-sort entry to the expression normalizer.
For any list whose machine-size and workspace obligations are admitted, the
ordinary entry instantiated with complete Debug text is the unique sorted
permutation already used by `RustDebugFullNormalize`.  Therefore the source-
shaped vector deduplication retains exactly the same kind representatives.

This is a functional composition theorem.  The large entry still inherits the
Stage50 extensional `quickSortFn`; replacing that helper by the recursive source
computation is the next algorithmic refinement.
-/

namespace RegexRel.RustStableEntryNormalize

open RustAstAdapter (Expr)
open RustStableEntryWorkspace RustStableSmallSort
open RustDebugFullNormalize (Ordered)

/-- Under the entry's explicit resource premises, full-Debug stable sorting is
exactly the canonical full-Debug sort, including all spans. -/
theorem normalEntry_eq_sort (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (entries : List Expr) (fits : entries.length < RustDriftDriver.scaleBase)
    (heap : stackCapacity elementBytes < requested entries.length elementBytes ->
      requested entries.length elementBytes <= heapCapacity) :
    normalEntry RustDebugFullOrder.exprString smallElement elementBytes heapCapacity entries fits =
      RustDebugFullNormalize.sort entries := by
  have contract := normalEntry_contract RustDebugFullOrder.exprString smallElement
    elementBytes heapCapacity entries fits heap
  apply (RustDebugFullNormalize.sort_eq_of_sorted_perm entries
    (normalEntry RustDebugFullOrder.exprString smallElement elementBytes heapCapacity entries fits)
    contract.perm ?_).symm
  exact contract.sorted.imp (by
    intro a b hab
    exact (RustDebugFullOrder.le_iff a b).mpr hab)

/-- The operational vector loop after an admitted stable entry is exactly the
already-characterized full-Debug alternatives operation. -/
theorem normalEntry_alternatives_eq (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (entries : List Expr) (fits : entries.length < RustDriftDriver.scaleBase)
    (heap : stackCapacity elementBytes < requested entries.length elementBytes ->
      requested entries.length elementBytes <= heapCapacity) :
    RustVecDedup.run Expr.sameKind
        (normalEntry RustDebugFullOrder.exprString smallElement elementBytes heapCapacity entries fits) =
      RustDebugFullNormalize.alternatives entries := by
  rw [normalEntry_eq_sort smallElement elementBytes heapCapacity entries fits heap,
    RustVecDedup.run_eq_dedupAdjacent]
  rfl

/-- Every kind occurring in an admitted entry list has exactly one retained
source-entry representative. -/
theorem normalEntry_alternatives_existsUnique (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (entries : List Expr)
    (fits : entries.length < RustDriftDriver.scaleBase)
    (heap : stackCapacity elementBytes < requested entries.length elementBytes ->
      requested entries.length elementBytes <= heapCapacity)
    {x : Expr} (hx : x ∈ entries) :
    ∃! r,
      r ∈ RustVecDedup.run Expr.sameKind
        (normalEntry RustDebugFullOrder.exprString smallElement elementBytes heapCapacity entries fits) ∧
      r.sameKind x = true := by
  rw [normalEntry_alternatives_eq smallElement elementBytes heapCapacity entries fits heap]
  exact RustDebugKindRepresentatives.alternatives_existsUnique entries hx

/-- The retained source-entry representative is the least complete Debug text
among members of its input kind. -/
theorem normalEntry_alternatives_least_debug (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (entries : List Expr)
    (fits : entries.length < RustDriftDriver.scaleBase)
    (heap : stackCapacity elementBytes < requested entries.length elementBytes ->
      requested entries.length elementBytes <= heapCapacity)
    {r x : Expr}
    (hr : r ∈ RustVecDedup.run Expr.sameKind
      (normalEntry RustDebugFullOrder.exprString smallElement elementBytes heapCapacity entries fits))
    (hx : x ∈ entries) (hk : r.sameKind x = true) :
    RustDebugFullOrder.exprString r <= RustDebugFullOrder.exprString x := by
  rw [normalEntry_alternatives_eq smallElement elementBytes heapCapacity entries fits heap] at hr
  exact RustDebugKindRepresentatives.alternatives_least_debug entries hr hx hk

/-- Exactly one occurrence of every represented kind survives the source-entry
sort/dedup path. -/
theorem normalEntry_alternatives_class_count (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (entries : List Expr)
    (fits : entries.length < RustDriftDriver.scaleBase)
    (heap : stackCapacity elementBytes < requested entries.length elementBytes ->
      requested entries.length elementBytes <= heapCapacity)
    {x : Expr} (hx : x ∈ entries) :
    ((RustVecDedup.run Expr.sameKind
      (normalEntry RustDebugFullOrder.exprString smallElement elementBytes heapCapacity entries fits)).filter
        (fun r => r.sameKind x)).length = 1 := by
  rw [normalEntry_alternatives_eq smallElement elementBytes heapCapacity entries fits heap]
  exact RustDebugKindRepresentatives.alternatives_class_count entries hx

/-- The kinds represented after the admitted source-entry path are exactly the
kinds represented by the input. -/
theorem normalEntry_alternatives_classes_exact (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (entries : List Expr)
    (fits : entries.length < RustDriftDriver.scaleBase)
    (heap : stackCapacity elementBytes < requested entries.length elementBytes ->
      requested entries.length elementBytes <= heapCapacity)
    (x : Expr) :
    (∃ r ∈ RustVecDedup.run Expr.sameKind
        (normalEntry RustDebugFullOrder.exprString smallElement elementBytes heapCapacity entries fits),
        r.sameKind x = true) ↔
      ∃ r ∈ entries, r.sameKind x = true := by
  rw [normalEntry_alternatives_eq smallElement elementBytes heapCapacity entries fits heap]
  exact RustDebugKindRepresentatives.alternatives_classes_exact entries x

end RegexRel.RustStableEntryNormalize
