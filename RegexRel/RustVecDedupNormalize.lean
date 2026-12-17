module

public import RegexRel.RustVecDedup
public import RegexRel.RustDebugNormalForm

@[expose] public section

/-!
# Logical vector deduplication in the complete source normalizer

The vector scan/compaction model replaces the adjacent-list specification.
Agreement is equality of complete span-bearing expressions. Arbitrary supplied
sorting functions preserve this replacement theorem; the sorted-permutation
contract closes the remaining sort parameter against the concrete Debug order.
The source callback is the pure exact-kind comparison, not a mutating callback.
-/

namespace RegexRel.RustVecDedupNormalize

open RustAstAdapter (Expr)
open RustDebugFullNormalize (Ordered)

/-- Full-expression sorting followed by the source-shaped vector loop. -/
def alternatives (entries : List Expr) : List Expr :=
  RustVecDedup.run Expr.sameKind (RustDebugFullNormalize.sort entries)

theorem alternatives_eq (entries : List Expr) :
    alternatives entries = RustDebugFullNormalize.alternatives entries := by
  rw [alternatives, RustVecDedup.run_eq_dedupAdjacent]
  rfl

theorem alternatives_existsUnique (entries : List Expr) {x : Expr} (hx : x ∈ entries) :
    ∃! r, r ∈ alternatives entries ∧ r.sameKind x = true := by
  rw [alternatives_eq]
  exact RustDebugKindRepresentatives.alternatives_existsUnique entries hx

theorem alternatives_least_debug (entries : List Expr) {r x : Expr}
    (hr : r ∈ alternatives entries) (hx : x ∈ entries)
    (hkind : r.sameKind x = true) :
    RustDebugFullOrder.exprString r ≤ RustDebugFullOrder.exprString x := by
  rw [alternatives_eq] at hr
  exact RustDebugKindRepresentatives.alternatives_least_debug entries hr hx hkind

/-- The source constructor cases with the operational vector deduplication. -/
def normalizeWithSort (algorithm : List Expr → List Expr) : Expr → Expr
  | .concat parts span =>
      Expr.collapseConcat span
        ((parts.map (normalizeWithSort algorithm)).flatMap Expr.concatChildren)
  | .alt branches span =>
      Expr.collapseAlt span (RustVecDedup.run Expr.sameKind
        (algorithm (branches.map (normalizeWithSort algorithm))))
  | .repeat body lo hi span => .repeat (normalizeWithSort algorithm body) lo hi span
  | r => r

/-- Replacing list deduplication by the logical vector loop needs no sorting law. -/
theorem normalizeWithSort_agrees (algorithm : List Expr → List Expr) (r : Expr) :
    normalizeWithSort algorithm r = RustDebugFullNormalize.normalizeWithSort algorithm r := by
  induction r using Expr.rec
      (motive_2 := fun rs => rs.map (normalizeWithSort algorithm) =
        rs.map (RustDebugFullNormalize.normalizeWithSort algorithm)) with
  | empty span | literal value span | charSet value span | anchorStart span | anchorEnd span =>
      simp only [normalizeWithSort, RustDebugFullNormalize.normalizeWithSort]
  | concat parts span ih =>
      simp only [normalizeWithSort, RustDebugFullNormalize.normalizeWithSort, ih]
  | alt branches span ih =>
      simp only [normalizeWithSort, RustDebugFullNormalize.normalizeWithSort, ih,
        RustVecDedup.run_eq_dedupAdjacent]
  | «repeat» body lo hi span ih =>
      simp only [normalizeWithSort, RustDebugFullNormalize.normalizeWithSort, ih]
  | nil => rfl
  | cons head tail ihHead ihTail => simp only [List.map_cons, ihHead, ihTail]

/-- Closing the sorting contract yields the previously verified normalizer. -/
theorem normalizeWithSort_eq_normalize (algorithm : List Expr → List Expr)
    (hperm : ∀ entries, (algorithm entries).Perm entries)
    (hordered : ∀ entries, (algorithm entries).Pairwise Ordered) (r : Expr) :
    normalizeWithSort algorithm r = RustDebugFullNormalize.normalize r := by
  rw [normalizeWithSort_agrees,
    RustDebugFullNormalize.normalizeWithSort_agrees algorithm hperm hordered]

def normalize (r : Expr) : Expr := normalizeWithSort RustDebugFullNormalize.sort r

theorem normalize_eq (r : Expr) : normalize r = RustDebugFullNormalize.normalize r := by
  rw [normalize, normalizeWithSort_agrees, RustDebugFullNormalize.normalizeWithSort_sort]

theorem normalize_correct (r : Expr) : (normalize r).denote = r.denote := by
  rw [normalize_eq, RustDebugFullNormalize.normalize_correct]

theorem normalize_normalForm (r : Expr) : RustDebugNormalForm.NormalForm (normalize r) := by
  rw [normalize_eq]
  exact RustDebugNormalForm.normalize_normalForm r

theorem normalize_idempotent (r : Expr) : normalize (normalize r) = normalize r := by
  simp only [normalize_eq, RustDebugNormalForm.normalize_idempotent]

theorem normalForm_iff_normalize_eq_self (r : Expr) :
    RustDebugNormalForm.NormalForm r ↔ normalize r = r := by
  rw [normalize_eq]
  exact RustDebugNormalForm.normalForm_iff_normalize_eq_self r

theorem normalizeWithSort_idempotent (algorithm : List Expr → List Expr)
    (hperm : ∀ entries, (algorithm entries).Perm entries)
    (hordered : ∀ entries, (algorithm entries).Pairwise Ordered) (r : Expr) :
    normalizeWithSort algorithm (normalizeWithSort algorithm r) =
      normalizeWithSort algorithm r := by
  simp only [normalizeWithSort_eq_normalize algorithm hperm hordered,
    RustDebugNormalForm.normalize_idempotent]

end RegexRel.RustVecDedupNormalize
