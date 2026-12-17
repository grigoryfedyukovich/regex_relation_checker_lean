module

public import RegexRel.RustMergeRuns
public import RegexRel.RustDriftCreateRun

@[expose] public section

/-!
# Full-Debug integration of one stable merge

Merging two already ordered halves with sufficient scratch gives the canonical
full-Debug sort of the complete input, including spans. The operational vector
deduplicator therefore retains exactly one least representative per input kind.
Two accepted whole-input run preparations can supply those halves without any
small-sort hypothesis. This component theorem does not prove the enclosing
multi-run driftsort schedule or enlarge the recursive normalizer domain.
-/

namespace RegexRel.RustMergeNormalize

open RustAstAdapter (Expr)
open RustDebugFullNormalize (Ordered)

/-- The successful logical merge with the exact full-Debug comparison adapter. -/
def merge (scratchLength mid : Nat) (entries : List Expr) : List Expr :=
  (RustMergeRuns.run RustInsertionSortNormalize.less scratchLength mid entries).output

theorem merge_perm (scratchLength mid : Nat) (entries : List Expr) :
    (merge scratchLength mid entries).Perm entries :=
  RustMergeRuns.run_perm RustInsertionSortNormalize.less scratchLength mid entries

@[simp] theorem merge_length (scratchLength mid : Nat) (entries : List Expr) :
    (merge scratchLength mid entries).length = entries.length :=
  (merge_perm scratchLength mid entries).length_eq

theorem merge_mem (scratchLength mid : Nat) (entries : List Expr) (r : Expr) :
    r ∈ merge scratchLength mid entries ↔ r ∈ entries :=
  (merge_perm scratchLength mid entries).mem_iff

theorem merge_sorted (scratchLength mid : Nat) (entries : List Expr)
    (hl : (entries.take mid).Pairwise Ordered)
    (hr : (entries.drop mid).Pairwise Ordered)
    (hspace : min mid (entries.length - mid) ≤ scratchLength) :
    (merge scratchLength mid entries).Pairwise Ordered := by
  have hl' := hl.imp (fun {a b} hab => (RustDebugFullOrder.le_iff a b).mp hab)
  have hr' := hr.imp (fun {a b} hab => (RustDebugFullOrder.le_iff a b).mp hab)
  rw [merge, RustInsertionSortNormalize.less_eq_keyLess]
  apply (RustMergeRuns.run_sorted RustDebugFullOrder.exprString scratchLength mid entries
    hl' hr' hspace).imp
  intro a b hab
  exact (RustDebugFullOrder.le_iff a b).mpr hab

theorem merge_eq_sort (scratchLength mid : Nat) (entries : List Expr)
    (hl : (entries.take mid).Pairwise Ordered)
    (hr : (entries.drop mid).Pairwise Ordered)
    (hspace : min mid (entries.length - mid) ≤ scratchLength) :
    merge scratchLength mid entries = RustDebugFullNormalize.sort entries :=
  (RustDebugFullNormalize.sort_eq_of_sorted_perm entries _
    (merge_perm scratchLength mid entries) (merge_sorted scratchLength mid entries hl hr hspace)).symm

/-- Source-shaped kind deduplication after the merged input. -/
def alternatives (scratchLength mid : Nat) (entries : List Expr) : List Expr :=
  RustVecDedup.run Expr.sameKind (merge scratchLength mid entries)

theorem alternatives_eq (scratchLength mid : Nat) (entries : List Expr)
    (hl : (entries.take mid).Pairwise Ordered)
    (hr : (entries.drop mid).Pairwise Ordered)
    (hspace : min mid (entries.length - mid) ≤ scratchLength) :
    alternatives scratchLength mid entries = RustDebugFullNormalize.alternatives entries := by
  rw [alternatives, merge_eq_sort scratchLength mid entries hl hr hspace,
    RustVecDedup.run_eq_dedupAdjacent]
  rfl

theorem alternatives_subset (scratchLength mid : Nat) (entries : List Expr)
    (hl : (entries.take mid).Pairwise Ordered)
    (hr : (entries.drop mid).Pairwise Ordered)
    (hspace : min mid (entries.length - mid) ≤ scratchLength) :
    alternatives scratchLength mid entries ⊆ entries := by
  rw [alternatives_eq scratchLength mid entries hl hr hspace]
  exact RustDebugFullNormalize.alternatives_subset entries

theorem alternatives_pairwise_distinctKinds (scratchLength mid : Nat) (entries : List Expr)
    (hl : (entries.take mid).Pairwise Ordered)
    (hr : (entries.drop mid).Pairwise Ordered)
    (hspace : min mid (entries.length - mid) ≤ scratchLength) :
    (alternatives scratchLength mid entries).Pairwise (fun a b => a.sameKind b = false) := by
  rw [alternatives_eq scratchLength mid entries hl hr hspace]
  exact RustDebugKindRepresentatives.alternatives_pairwise_distinctKinds entries

theorem alternatives_existsUnique (scratchLength mid : Nat) (entries : List Expr)
    (hl : (entries.take mid).Pairwise Ordered)
    (hr : (entries.drop mid).Pairwise Ordered)
    (hspace : min mid (entries.length - mid) ≤ scratchLength)
    {x : Expr} (hx : x ∈ entries) :
    ∃! r, r ∈ alternatives scratchLength mid entries ∧ r.sameKind x = true := by
  rw [alternatives_eq scratchLength mid entries hl hr hspace]
  exact RustDebugKindRepresentatives.alternatives_existsUnique entries hx

theorem alternatives_least_debug (scratchLength mid : Nat) (entries : List Expr)
    (hl : (entries.take mid).Pairwise Ordered)
    (hr : (entries.drop mid).Pairwise Ordered)
    (hspace : min mid (entries.length - mid) ≤ scratchLength)
    {r x : Expr} (hrout : r ∈ alternatives scratchLength mid entries)
    (hx : x ∈ entries) (hkind : r.sameKind x = true) :
    RustDebugFullOrder.exprString r ≤ RustDebugFullOrder.exprString x := by
  rw [alternatives_eq scratchLength mid entries hl hr hspace] at hrout
  exact RustDebugKindRepresentatives.alternatives_least_debug entries hrout hx hkind

theorem mem_alternatives_iff_minimal (scratchLength mid : Nat) (entries : List Expr)
    (hl : (entries.take mid).Pairwise Ordered)
    (hr : (entries.drop mid).Pairwise Ordered)
    (hspace : min mid (entries.length - mid) ≤ scratchLength) (r : Expr) :
    r ∈ alternatives scratchLength mid entries ↔
      r ∈ entries ∧ ∀ x ∈ entries, r.sameKind x = true → RustDebugFullOrder.le r x = true := by
  rw [alternatives_eq scratchLength mid entries hl hr hspace]
  exact RustDebugKindRepresentatives.mem_alternatives_iff_minimal entries r

/-- The representative is one occurrence, not merely a unique value that
could have been repeated at several output positions. -/
theorem alternatives_filter_sameKind (scratchLength mid : Nat) (entries : List Expr)
    (hl : (entries.take mid).Pairwise Ordered)
    (hr : (entries.drop mid).Pairwise Ordered)
    (hspace : min mid (entries.length - mid) ≤ scratchLength)
    {x r : Expr} (hrout : r ∈ alternatives scratchLength mid entries)
    (hkind : r.sameKind x = true) :
    (alternatives scratchLength mid entries).filter (fun s => s.sameKind x) = [r] := by
  rw [alternatives_eq scratchLength mid entries hl hr hspace] at hrout ⊢
  exact RustDebugKindRepresentatives.alternatives_filter_sameKind entries hrout hkind

theorem alternatives_correct (scratchLength mid : Nat) (entries : List Expr)
    (hl : (entries.take mid).Pairwise Ordered)
    (hr : (entries.drop mid).Pairwise Ordered)
    (hspace : min mid (entries.length - mid) ≤ scratchLength) :
    PublicAst.unionLanguages ((alternatives scratchLength mid entries).map Expr.denote) =
      PublicAst.unionLanguages (entries.map Expr.denote) := by
  rw [alternatives_eq scratchLength mid entries hl hr hspace]
  exact RustDebugFullNormalize.alternatives_correct entries

/-- An explicit pair of contiguous runs, joined at the left length. -/
def mergeLists (scratchLength : Nat) (left right : List Expr) : List Expr :=
  merge scratchLength left.length (left ++ right)

theorem mergeLists_eq_sort (scratchLength : Nat) (left right : List Expr)
    (hl : left.Pairwise Ordered) (hr : right.Pairwise Ordered)
    (hspace : min left.length right.length ≤ scratchLength) :
    mergeLists scratchLength left right = RustDebugFullNormalize.sort (left ++ right) := by
  apply merge_eq_sort
  · simpa using hl
  · simpa using hr
  · simpa only [List.length_append, Nat.add_sub_cancel_left] using hspace

/-- Canonically ordered halves compose to canonical full-expression sorting. -/
theorem merge_canonical_halves (scratchLength : Nat) (left right : List Expr)
    (hspace : min left.length right.length ≤ scratchLength) :
    mergeLists scratchLength (RustDebugFullNormalize.sort left) (RustDebugFullNormalize.sort right) =
      RustDebugFullNormalize.sort (left ++ right) := by
  rw [mergeLists_eq_sort scratchLength _ _ (RustDebugFullNormalize.sort_sorted left)
    (RustDebugFullNormalize.sort_sorted right) (by simpa using hspace)]
  exact RustDebugFullNormalize.sort_permutation _ _
    ((RustDebugFullNormalize.sort_perm left).append (RustDebugFullNormalize.sort_perm right))

/-- Stage41's two accepted whole-run preparations discharge both sorted-half
premises. The supplied small-sort function remains unused on these branches. -/
theorem merge_prepared_existing (smallSort : List Expr → List Expr)
    (minimum smallThreshold scratchLength : Nat) (eager : Bool) (left right : List Expr)
    (hleftMinimum : minimum ≤ left.length) (hrightMinimum : minimum ≤ right.length)
    (hleftFull : (RustRunDetection.detect RustInsertionSortNormalize.less left).length = left.length)
    (hrightFull : (RustRunDetection.detect RustInsertionSortNormalize.less right).length = right.length)
    (hspace : min left.length right.length ≤ scratchLength) :
    mergeLists scratchLength
      (RustDriftCreateRun.prepare smallSort minimum smallThreshold eager left).output
      (RustDriftCreateRun.prepare smallSort minimum smallThreshold eager right).output =
        RustDebugFullNormalize.sort (left ++ right) := by
  rw [RustDriftCreateRun.prepare_existing_full_eq_sort smallSort minimum smallThreshold eager
      left hleftMinimum hleftFull,
    RustDriftCreateRun.prepare_existing_full_eq_sort smallSort minimum smallThreshold eager
      right hrightMinimum hrightFull]
  exact merge_canonical_halves scratchLength left right hspace

end RegexRel.RustMergeNormalize
