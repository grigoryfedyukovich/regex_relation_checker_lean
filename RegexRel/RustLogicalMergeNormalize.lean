module

public import RegexRel.RustLogicalMergeCorrect
public import RegexRel.RustMergeReplayNormalize

@[expose] public section

/-!
# Full-Debug normalization through the logical-merge caller

The physical branch agrees exactly with canonical full-Debug sorting when the
flagged halves and the actually invoked sorter meet their order/permutation
contracts and merge scratch is sufficient. The two-marked-halves specialization
has no sorter hypothesis. Adjacent kind deduplication then inherits exactly-one
least representative and language preservation. A lazy branch only defers work;
it is not claimed to produce a canonical order.
-/

namespace RegexRel.RustLogicalMergeNormalize

open RustAstAdapter (Expr)
open RustDebugFullNormalize (Ordered)
open RustLogicalMerge (QuickSortFn physical stableSort)
open RustLogicalMergeCorrect (CallsMeet PermCalls)

def merge (quickSort : QuickSortFn Expr) (scratchLength mid : Nat)
    (leftSorted rightSorted : Bool) (entries : List Expr) : List Expr :=
  (RustLogicalMerge.run RustInsertionSortNormalize.less quickSort scratchLength mid
    leftSorted rightSorted entries).output

/-- True flags certify full-Debug order; false flags make no order assertion. -/
def MarkedOrdered (mid : Nat) (leftSorted rightSorted : Bool) (entries : List Expr) : Prop :=
  (leftSorted = true → (entries.take mid).Pairwise Ordered) ∧
    (rightSorted = true → (entries.drop mid).Pairwise Ordered)

def OrderedCalls (quickSort : QuickSortFn Expr) (scratchLength mid : Nat)
    (leftSorted rightSorted : Bool) (entries : List Expr) : Prop :=
  CallsMeet (fun half => (stableSort quickSort scratchLength half).Pairwise Ordered)
    scratchLength mid leftSorted rightSorted entries

theorem markedOrdered_key (mid : Nat) (leftSorted rightSorted : Bool) (entries : List Expr)
    (h : MarkedOrdered mid leftSorted rightSorted entries) :
    RustLogicalMergeCorrect.MarkedSorted RustDebugFullOrder.exprString mid leftSorted rightSorted entries := by
  constructor
  · intro hl
    exact (h.1 hl).imp (fun {a b} hab => (RustDebugFullOrder.le_iff a b).mp hab)
  · intro hr
    exact (h.2 hr).imp (fun {a b} hab => (RustDebugFullOrder.le_iff a b).mp hab)

theorem orderedCalls_key (quickSort : QuickSortFn Expr) (scratchLength mid : Nat)
    (leftSorted rightSorted : Bool) (entries : List Expr)
    (h : OrderedCalls quickSort scratchLength mid leftSorted rightSorted entries) :
    RustLogicalMergeCorrect.SortedCalls RustDebugFullOrder.exprString quickSort scratchLength mid
      leftSorted rightSorted entries := by
  intro hphysical
  constructor
  · intro hl
    exact ((h hphysical).1 hl).imp (fun {a b} hab => (RustDebugFullOrder.le_iff a b).mp hab)
  · intro hr
    exact ((h hphysical).2 hr).imp (fun {a b} hab => (RustDebugFullOrder.le_iff a b).mp hab)

theorem merge_perm (quickSort : QuickSortFn Expr) (scratchLength mid : Nat)
    (leftSorted rightSorted : Bool) (entries : List Expr)
    (hp : PermCalls quickSort scratchLength mid leftSorted rightSorted entries) :
    (merge quickSort scratchLength mid leftSorted rightSorted entries).Perm entries :=
  RustLogicalMergeCorrect.run_perm RustInsertionSortNormalize.less quickSort scratchLength mid
    leftSorted rightSorted entries hp

theorem merge_length (quickSort : QuickSortFn Expr) (scratchLength mid : Nat)
    (leftSorted rightSorted : Bool) (entries : List Expr)
    (hp : PermCalls quickSort scratchLength mid leftSorted rightSorted entries) :
    (merge quickSort scratchLength mid leftSorted rightSorted entries).length = entries.length :=
  (merge_perm quickSort scratchLength mid leftSorted rightSorted entries hp).length_eq

def alternatives (quickSort : QuickSortFn Expr) (scratchLength mid : Nat)
    (leftSorted rightSorted : Bool) (entries : List Expr) : List Expr :=
  RustVecDedup.run Expr.sameKind (merge quickSort scratchLength mid leftSorted rightSorted entries)

section Physical

variable (quickSort : QuickSortFn Expr) (scratchLength mid : Nat)
  (leftSorted rightSorted : Bool) (entries : List Expr)
  (hphysical : physical scratchLength entries.length leftSorted rightSorted = true)
  (hmid : mid ≤ entries.length)
  (hmarked : MarkedOrdered mid leftSorted rightSorted entries)
  (hp : PermCalls quickSort scratchLength mid leftSorted rightSorted entries)
  (hs : OrderedCalls quickSort scratchLength mid leftSorted rightSorted entries)
  (hspace : min mid (entries.length - mid) ≤ scratchLength)

include hphysical hmid hmarked hp hs hspace

theorem merge_sorted :
    (merge quickSort scratchLength mid leftSorted rightSorted entries).Pairwise Ordered := by
  rw [merge, RustInsertionSortNormalize.less_eq_keyLess]
  exact (RustLogicalMergeCorrect.run_sorted_of_physical RustDebugFullOrder.exprString quickSort
    scratchLength mid leftSorted rightSorted entries hphysical hmid
    (markedOrdered_key mid leftSorted rightSorted entries hmarked) hp
    (orderedCalls_key quickSort scratchLength mid leftSorted rightSorted entries hs) hspace).imp
    (fun {a b} hab => (RustDebugFullOrder.le_iff a b).mpr hab)

theorem merge_eq_sort :
    merge quickSort scratchLength mid leftSorted rightSorted entries =
      RustDebugFullNormalize.sort entries :=
  (RustDebugFullNormalize.sort_eq_of_sorted_perm entries _
    (merge_perm quickSort scratchLength mid leftSorted rightSorted entries hp)
    (merge_sorted quickSort scratchLength mid leftSorted rightSorted entries
      hphysical hmid hmarked hp hs hspace)).symm

/-- The merge subcall finishes with canonical initialized input and no scratch
ownership. Quicksort's own memory operations remain outside this interpreter. -/
theorem physical_execute_eq_sort :
    RustMergeReplay.execute RustInsertionSortNormalize.less scratchLength mid
      (RustLogicalMerge.prepared quickSort scratchLength mid leftSorted rightSorted entries) =
        RustMergeSlots.Buffer.ofList (RustDebugFullNormalize.sort entries) scratchLength := by
  rw [RustMergeReplay.execute_eq]
  apply congrArg (fun output => RustMergeSlots.Buffer.ofList output scratchLength)
  simpa only [merge, RustLogicalMerge.run, hphysical, ite_true, RustMergeReplay.run_eq] using
    merge_eq_sort quickSort scratchLength mid leftSorted rightSorted entries
      hphysical hmid hmarked hp hs hspace

theorem alternatives_eq :
    alternatives quickSort scratchLength mid leftSorted rightSorted entries =
      RustDebugFullNormalize.alternatives entries := by
  rw [alternatives, merge_eq_sort quickSort scratchLength mid leftSorted rightSorted entries
    hphysical hmid hmarked hp hs hspace, RustVecDedup.run_eq_dedupAdjacent]
  rfl

theorem alternatives_subset :
    alternatives quickSort scratchLength mid leftSorted rightSorted entries ⊆ entries := by
  rw [alternatives_eq quickSort scratchLength mid leftSorted rightSorted entries
    hphysical hmid hmarked hp hs hspace]
  exact RustDebugFullNormalize.alternatives_subset entries

theorem alternatives_pairwise_distinctKinds :
    (alternatives quickSort scratchLength mid leftSorted rightSorted entries).Pairwise
      (fun a b => a.sameKind b = false) := by
  rw [alternatives_eq quickSort scratchLength mid leftSorted rightSorted entries
    hphysical hmid hmarked hp hs hspace]
  exact RustDebugKindRepresentatives.alternatives_pairwise_distinctKinds entries

theorem alternatives_existsUnique {x : Expr} (hx : x ∈ entries) :
    ∃! r, r ∈ alternatives quickSort scratchLength mid leftSorted rightSorted entries ∧
      r.sameKind x = true := by
  rw [alternatives_eq quickSort scratchLength mid leftSorted rightSorted entries
    hphysical hmid hmarked hp hs hspace]
  exact RustDebugKindRepresentatives.alternatives_existsUnique entries hx

theorem alternatives_filter_sameKind {x r : Expr}
    (hrout : r ∈ alternatives quickSort scratchLength mid leftSorted rightSorted entries)
    (hkind : r.sameKind x = true) :
    (alternatives quickSort scratchLength mid leftSorted rightSorted entries).filter
      (fun s => s.sameKind x) = [r] := by
  rw [alternatives_eq quickSort scratchLength mid leftSorted rightSorted entries
    hphysical hmid hmarked hp hs hspace] at hrout ⊢
  exact RustDebugKindRepresentatives.alternatives_filter_sameKind entries hrout hkind

theorem alternatives_least_debug {r x : Expr}
    (hrout : r ∈ alternatives quickSort scratchLength mid leftSorted rightSorted entries)
    (hx : x ∈ entries) (hkind : r.sameKind x = true) :
    RustDebugFullOrder.exprString r ≤ RustDebugFullOrder.exprString x := by
  rw [alternatives_eq quickSort scratchLength mid leftSorted rightSorted entries
    hphysical hmid hmarked hp hs hspace] at hrout
  exact RustDebugKindRepresentatives.alternatives_least_debug entries hrout hx hkind

theorem mem_alternatives_iff_minimal (r : Expr) :
    r ∈ alternatives quickSort scratchLength mid leftSorted rightSorted entries ↔
      r ∈ entries ∧ ∀ x ∈ entries, r.sameKind x = true → RustDebugFullOrder.le r x = true := by
  rw [alternatives_eq quickSort scratchLength mid leftSorted rightSorted entries
    hphysical hmid hmarked hp hs hspace]
  exact RustDebugKindRepresentatives.mem_alternatives_iff_minimal entries r

theorem alternatives_correct :
    PublicAst.unionLanguages
      ((alternatives quickSort scratchLength mid leftSorted rightSorted entries).map Expr.denote) =
        PublicAst.unionLanguages (entries.map Expr.denote) := by
  rw [alternatives_eq quickSort scratchLength mid leftSorted rightSorted entries
    hphysical hmid hmarked hp hs hspace]
  exact RustDebugFullNormalize.alternatives_correct entries

end Physical

/-- Two certified sorted halves skip quicksort regardless of its implementation. -/
theorem merge_both_sorted_eq_sort (quickSort : QuickSortFn Expr) (scratchLength mid : Nat)
    (entries : List Expr) (hl : (entries.take mid).Pairwise Ordered)
    (hr : (entries.drop mid).Pairwise Ordered)
    (hspace : min mid (entries.length - mid) ≤ scratchLength) :
    merge quickSort scratchLength mid true true entries = RustDebugFullNormalize.sort entries := by
  rw [merge, RustLogicalMergeCorrect.run_both_sorted_eq_replay]
  exact RustMergeReplayNormalize.merge_eq_sort scratchLength mid entries hl hr hspace

theorem alternatives_both_sorted_eq (quickSort : QuickSortFn Expr) (scratchLength mid : Nat)
    (entries : List Expr) (hl : (entries.take mid).Pairwise Ordered)
    (hr : (entries.drop mid).Pairwise Ordered)
    (hspace : min mid (entries.length - mid) ≤ scratchLength) :
    alternatives quickSort scratchLength mid true true entries =
      RustDebugFullNormalize.alternatives entries := by
  rw [alternatives, merge_both_sorted_eq_sort quickSort scratchLength mid entries hl hr hspace,
    RustVecDedup.run_eq_dedupAdjacent]
  rfl

def mergeLists (quickSort : QuickSortFn Expr) (scratchLength : Nat)
    (leftSorted rightSorted : Bool) (left right : List Expr) : List Expr :=
  merge quickSort scratchLength left.length leftSorted rightSorted (left ++ right)

theorem merge_canonical_halves (quickSort : QuickSortFn Expr) (scratchLength : Nat)
    (left right : List Expr) (hspace : min left.length right.length ≤ scratchLength) :
    mergeLists quickSort scratchLength true true
      (RustDebugFullNormalize.sort left) (RustDebugFullNormalize.sort right) =
        RustDebugFullNormalize.sort (left ++ right) := by
  rw [mergeLists, merge, RustLogicalMergeCorrect.run_both_sorted_eq_replay]
  exact RustMergeReplayNormalize.merge_canonical_halves scratchLength left right hspace

/-- Accepted whole-run preparations supply both ordered halves, and the caller
uses two true flags. Neither supplied sorter is assumed correct on other calls. -/
theorem merge_prepared_existing (quickSort : QuickSortFn Expr) (smallSort : List Expr → List Expr)
    (minimum smallThreshold scratchLength : Nat) (eager : Bool) (left right : List Expr)
    (hleftMinimum : minimum ≤ left.length) (hrightMinimum : minimum ≤ right.length)
    (hleftFull : (RustRunDetection.detect RustInsertionSortNormalize.less left).length = left.length)
    (hrightFull : (RustRunDetection.detect RustInsertionSortNormalize.less right).length = right.length)
    (hspace : min left.length right.length ≤ scratchLength) :
    mergeLists quickSort scratchLength true true
      (RustDriftCreateRun.prepare smallSort minimum smallThreshold eager left).output
      (RustDriftCreateRun.prepare smallSort minimum smallThreshold eager right).output =
        RustDebugFullNormalize.sort (left ++ right) := by
  rw [mergeLists, merge, RustLogicalMergeCorrect.run_both_sorted_eq_replay]
  exact RustMergeReplayNormalize.merge_prepared_existing smallSort minimum smallThreshold scratchLength
    eager left right hleftMinimum hrightMinimum hleftFull hrightFull hspace

end RegexRel.RustLogicalMergeNormalize
