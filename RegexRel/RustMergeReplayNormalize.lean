module

public import RegexRel.RustMergeReplay
public import RegexRel.RustMergeNormalize

@[expose] public section

/-!
# Full-Debug normalization through numeric merge replay

The expression list is read from the buffer produced by the numeric interpreter.
Its proved equality with Stage42's successful logical merge transfers canonical
sorting and the exactly-one least-kind representative results to this replay.
This closes the logical input/scratch-slot replay connection for one merge;
physical pointers, panic unwinding and the enclosing driftsort schedule remain
separate obligations.
-/

namespace RegexRel.RustMergeReplayNormalize

open RustAstAdapter (Expr)
open RustDebugFullNormalize (Ordered)

def merge (scratchLength mid : Nat) (entries : List Expr) : List Expr :=
  RustMergeReplay.run RustInsertionSortNormalize.less scratchLength mid entries

theorem merge_eq_stage42 (scratchLength mid : Nat) (entries : List Expr) :
    merge scratchLength mid entries = RustMergeNormalize.merge scratchLength mid entries :=
  RustMergeReplay.run_eq RustInsertionSortNormalize.less scratchLength mid entries

theorem merge_perm (scratchLength mid : Nat) (entries : List Expr) :
    (merge scratchLength mid entries).Perm entries := by
  rw [merge_eq_stage42]
  exact RustMergeNormalize.merge_perm scratchLength mid entries

@[simp] theorem merge_length (scratchLength mid : Nat) (entries : List Expr) :
    (merge scratchLength mid entries).length = entries.length :=
  (merge_perm scratchLength mid entries).length_eq

theorem merge_eq_sort (scratchLength mid : Nat) (entries : List Expr)
    (hl : (entries.take mid).Pairwise Ordered)
    (hr : (entries.drop mid).Pairwise Ordered)
    (hspace : min mid (entries.length - mid) ≤ scratchLength) :
    merge scratchLength mid entries = RustDebugFullNormalize.sort entries := by
  rw [merge_eq_stage42]
  exact RustMergeNormalize.merge_eq_sort scratchLength mid entries hl hr hspace

/-- The complete interpreter result contains the canonical initialized input
and no remaining scratch ownership. -/
theorem execute_eq_sort (scratchLength mid : Nat) (entries : List Expr)
    (hl : (entries.take mid).Pairwise Ordered)
    (hr : (entries.drop mid).Pairwise Ordered)
    (hspace : min mid (entries.length - mid) ≤ scratchLength) :
    RustMergeReplay.execute RustInsertionSortNormalize.less scratchLength mid entries =
      RustMergeSlots.Buffer.ofList (RustDebugFullNormalize.sort entries) scratchLength := by
  rw [RustMergeReplay.execute_eq]
  exact congrArg (fun output => RustMergeSlots.Buffer.ofList output scratchLength)
    (RustMergeNormalize.merge_eq_sort scratchLength mid entries hl hr hspace)

def alternatives (scratchLength mid : Nat) (entries : List Expr) : List Expr :=
  RustVecDedup.run Expr.sameKind (merge scratchLength mid entries)

theorem alternatives_eq_stage42 (scratchLength mid : Nat) (entries : List Expr) :
    alternatives scratchLength mid entries = RustMergeNormalize.alternatives scratchLength mid entries := by
  simp only [alternatives, RustMergeNormalize.alternatives, merge_eq_stage42]

theorem alternatives_eq (scratchLength mid : Nat) (entries : List Expr)
    (hl : (entries.take mid).Pairwise Ordered)
    (hr : (entries.drop mid).Pairwise Ordered)
    (hspace : min mid (entries.length - mid) ≤ scratchLength) :
    alternatives scratchLength mid entries = RustDebugFullNormalize.alternatives entries := by
  rw [alternatives_eq_stage42]
  exact RustMergeNormalize.alternatives_eq scratchLength mid entries hl hr hspace

theorem alternatives_subset (scratchLength mid : Nat) (entries : List Expr)
    (hl : (entries.take mid).Pairwise Ordered)
    (hr : (entries.drop mid).Pairwise Ordered)
    (hspace : min mid (entries.length - mid) ≤ scratchLength) :
    alternatives scratchLength mid entries ⊆ entries := by
  rw [alternatives_eq_stage42]
  exact RustMergeNormalize.alternatives_subset scratchLength mid entries hl hr hspace

theorem alternatives_pairwise_distinctKinds (scratchLength mid : Nat) (entries : List Expr)
    (hl : (entries.take mid).Pairwise Ordered)
    (hr : (entries.drop mid).Pairwise Ordered)
    (hspace : min mid (entries.length - mid) ≤ scratchLength) :
    (alternatives scratchLength mid entries).Pairwise (fun a b => a.sameKind b = false) := by
  rw [alternatives_eq_stage42]
  exact RustMergeNormalize.alternatives_pairwise_distinctKinds scratchLength mid entries hl hr hspace

theorem alternatives_existsUnique (scratchLength mid : Nat) (entries : List Expr)
    (hl : (entries.take mid).Pairwise Ordered)
    (hr : (entries.drop mid).Pairwise Ordered)
    (hspace : min mid (entries.length - mid) ≤ scratchLength)
    {x : Expr} (hx : x ∈ entries) :
    ∃! r, r ∈ alternatives scratchLength mid entries ∧ r.sameKind x = true := by
  rw [alternatives_eq_stage42]
  exact RustMergeNormalize.alternatives_existsUnique scratchLength mid entries hl hr hspace hx

theorem alternatives_filter_sameKind (scratchLength mid : Nat) (entries : List Expr)
    (hl : (entries.take mid).Pairwise Ordered)
    (hr : (entries.drop mid).Pairwise Ordered)
    (hspace : min mid (entries.length - mid) ≤ scratchLength)
    {x r : Expr} (hrout : r ∈ alternatives scratchLength mid entries)
    (hkind : r.sameKind x = true) :
    (alternatives scratchLength mid entries).filter (fun s => s.sameKind x) = [r] := by
  rw [alternatives_eq_stage42] at hrout ⊢
  exact RustMergeNormalize.alternatives_filter_sameKind scratchLength mid entries hl hr hspace hrout hkind

theorem alternatives_least_debug (scratchLength mid : Nat) (entries : List Expr)
    (hl : (entries.take mid).Pairwise Ordered)
    (hr : (entries.drop mid).Pairwise Ordered)
    (hspace : min mid (entries.length - mid) ≤ scratchLength)
    {r x : Expr} (hrout : r ∈ alternatives scratchLength mid entries)
    (hx : x ∈ entries) (hkind : r.sameKind x = true) :
    RustDebugFullOrder.exprString r ≤ RustDebugFullOrder.exprString x := by
  rw [alternatives_eq_stage42] at hrout
  exact RustMergeNormalize.alternatives_least_debug scratchLength mid entries hl hr hspace hrout hx hkind

theorem mem_alternatives_iff_minimal (scratchLength mid : Nat) (entries : List Expr)
    (hl : (entries.take mid).Pairwise Ordered)
    (hr : (entries.drop mid).Pairwise Ordered)
    (hspace : min mid (entries.length - mid) ≤ scratchLength) (r : Expr) :
    r ∈ alternatives scratchLength mid entries ↔
      r ∈ entries ∧ ∀ x ∈ entries, r.sameKind x = true → RustDebugFullOrder.le r x = true := by
  rw [alternatives_eq_stage42]
  exact RustMergeNormalize.mem_alternatives_iff_minimal scratchLength mid entries hl hr hspace r

theorem alternatives_correct (scratchLength mid : Nat) (entries : List Expr)
    (hl : (entries.take mid).Pairwise Ordered)
    (hr : (entries.drop mid).Pairwise Ordered)
    (hspace : min mid (entries.length - mid) ≤ scratchLength) :
    PublicAst.unionLanguages ((alternatives scratchLength mid entries).map Expr.denote) =
      PublicAst.unionLanguages (entries.map Expr.denote) := by
  rw [alternatives_eq_stage42]
  exact RustMergeNormalize.alternatives_correct scratchLength mid entries hl hr hspace

def mergeLists (scratchLength : Nat) (left right : List Expr) : List Expr :=
  merge scratchLength left.length (left ++ right)

theorem mergeLists_eq_stage42 (scratchLength : Nat) (left right : List Expr) :
    mergeLists scratchLength left right = RustMergeNormalize.mergeLists scratchLength left right :=
  merge_eq_stage42 scratchLength left.length (left ++ right)

theorem merge_canonical_halves (scratchLength : Nat) (left right : List Expr)
    (hspace : min left.length right.length ≤ scratchLength) :
    mergeLists scratchLength (RustDebugFullNormalize.sort left) (RustDebugFullNormalize.sort right) =
      RustDebugFullNormalize.sort (left ++ right) := by
  rw [mergeLists_eq_stage42]
  exact RustMergeNormalize.merge_canonical_halves scratchLength left right hspace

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
  rw [mergeLists_eq_stage42]
  exact RustMergeNormalize.merge_prepared_existing smallSort minimum smallThreshold scratchLength
    eager left right hleftMinimum hrightMinimum hleftFull hrightFull hspace

end RegexRel.RustMergeReplayNormalize
