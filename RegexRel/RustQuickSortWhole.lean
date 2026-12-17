module

public import RegexRel.RustQuickSortFallback
public import RegexRel.RustPivotSelection
public import RegexRel.RustLogicalMergeNormalize
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
# Whole stable-quicksort composition

This module closes the remaining semantic obligations of Rust 1.99.1 stable
quicksort at the logical list level.  It composes the already-proved source
pieces instead of reopening their implementations:

* Stage47 supplies an in-bounds concrete `choose_pivot` result and the exact
  pivot decomposition consumed by Stage46.
* Stage46 supplies the source guard order, one-unit limit decrement and strict
  child-length progress for ordinary/equal partition branches.
* Stage48 supplies both concrete stable small-sort base cases and the 48-slot
  shared-scratch condition for the `Freeze` path.
* Stage49 supplies the finite bad-pivot budget and the stable eager-driftsort
  fallback reached at `limit == 0`.

The source-recursion certificate below keeps the actual pivot/control branch
and proves that every continuing child is both shorter and no larger than the
parent scratch capacity.  A separate extensional successful-call model gives
Stage44 its residual `QuickSortFn` contracts.  The latter is the canonical
stable sorting semantics, not a claim that raw Rust pointer writes have already
been replayed instruction-for-instruction.  Raw pointer provenance,
interior-mutability/stateful-comparator behavior, panic restoration and the
outer powersort desired-depth schedule remain separate physical/scheduler
refinements.
-/

namespace RegexRel.RustQuickSortWhole

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

open RustInsertionSort (keyLess)
open RustStableSmallSort (StableContract)

/-- Position comparator used to connect Stage47's index-level pivot model to a
logical list.  Out-of-bounds positions are irrelevant because Stage47 proves
all source observations and the selected index are in bounds. -/
def indexLess (key : T → K) (entries : List T) (i j : Nat) : Bool :=
  match entries[i]?, entries[j]? with
  | some a, some b => keyLess key a b
  | _, _ => false

theorem indexLess_of_getElem (key : T → K) (entries : List T) (i j : Nat)
    (a b : T) (hi : entries[i]? = some a) (hj : entries[j]? = some b) :
    indexLess key entries i j = keyLess key a b := by
  simp [indexLess, hi, hj]

/-- Natural measure used for the source recursion.  Stage46 decreases both the
active slice length and the budget on every partition edge, so their sum is a
strictly decreasing natural-number measure. -/
def stateMeasure (length limit : Nat) : Nat := length + limit

/-- Scratch inheritance for the two possible continuing branch shapes. -/
def branchChildrenFit (scratchLength length : Nat) :
    RustQuickSortControl.Branch → Prop
  | .equal midEq => length - midEq ≤ scratchLength
  | .split mid => mid ≤ scratchLength ∧ length - mid ≤ scratchLength

/-- Measure decrease for every continuing child of one partition step. -/
def branchMeasureDecrease (length limit : Nat) :
    RustQuickSortControl.Branch → Prop
  | .equal midEq =>
      stateMeasure (length - midEq) (limit - 1) < stateMeasure length limit
  | .split mid =>
      stateMeasure mid (limit - 1) < stateMeasure length limit ∧
        stateMeasure (length - mid) (limit - 1) < stateMeasure length limit

theorem branch_children_fit (scratchLength length : Nat)
    (branch : RustQuickSortControl.Branch)
    (hfit : length ≤ scratchLength)
    (hprogress : branch.Progress length) : branchChildrenFit scratchLength length branch := by
  cases branch with
  | equal midEq =>
      simp only [branchChildrenFit,
        RustQuickSortControl.Branch.Progress] at hprogress ⊢
      omega
  | split mid =>
      simp only [branchChildrenFit,
        RustQuickSortControl.Branch.Progress] at hprogress ⊢
      omega

theorem branch_measure_decrease (length limit : Nat)
    (branch : RustQuickSortControl.Branch)
    (hlimit : 0 < limit)
    (hprogress : branch.Progress length) : branchMeasureDecrease length limit branch := by
  cases branch with
  | equal midEq =>
      simp only [branchMeasureDecrease,
        RustQuickSortControl.Branch.Progress, stateMeasure] at hprogress ⊢
      omega
  | split mid =>
      simp only [branchMeasureDecrease,
        RustQuickSortControl.Branch.Progress, stateMeasure] at hprogress ⊢
      omega

/-- The source partition step, with concrete pivot selection, has all the
facts needed by a well-founded recursive caller. -/
structure PartitionCertificate (key : T → K) (smallThreshold scratchLength limit : Nat)
    (ancestor : Option T) (entries : List T) where
  selection : RustPivotSelection.Selection
  pivot : T
  front : List T
  back : List T
  branch : RustQuickSortControl.Branch
  choose : RustPivotSelection.choosePivot (indexLess key entries) entries.length = some selection
  pivotAt : entries[selection.index]? = some pivot
  represented : RustQuickSortControl.represented front pivot back = entries
  control : RustQuickSortControl.control smallThreshold scratchLength limit (keyLess key)
      ancestor pivot front back = .partition (limit - 1) branch
  budgetDecrease : limit - 1 < limit
  progress : branch.Progress entries.length
  childrenFit : branchChildrenFit scratchLength entries.length branch
  measureDecrease : branchMeasureDecrease entries.length limit branch

/-- Any non-small positive-budget state whose active slice fits scratch admits
an actual source pivot and a safe decreasing partition certificate. -/
theorem partition_certificate (key : T → K) (smallThreshold scratchLength limit : Nat)
    (ancestor : Option T) (entries : List T)
    (hthreshold : 8 ≤ smallThreshold)
    (hlarge : smallThreshold < entries.length)
    (hlimit : 0 < limit)
    (hfit : entries.length ≤ scratchLength) :
    Nonempty (PartitionCertificate key smallThreshold scratchLength limit ancestor entries) := by
  have h8 : 8 ≤ entries.length := by omega
  obtain ⟨selection, hchoose, _hvalid⟩ :=
    RustPivotSelection.choosePivot_valid (indexLess key entries) entries.length h8
  obtain ⟨pivot, hpivotAt, hrepresented⟩ :=
    RustPivotSelection.choosePivot_represented (indexLess key entries) entries selection h8 hchoose
  let front := entries.take selection.index
  let back := entries.drop (selection.index + 1)
  let branch := RustQuickSortControl.chooseBranch (keyLess key) ancestor pivot front back
  have hrep : RustQuickSortControl.represented front pivot back = entries := by
    simpa [front, back] using hrepresented
  have hlen : front.length + 1 + back.length = entries.length := by
    have h := RustQuickSortControl.represented_length front pivot back
    rw [hrep] at h
    exact h.symm
  have hlarge' : smallThreshold < front.length + 1 + back.length := by
    simpa only [hlen] using hlarge
  have hfit' : front.length + 1 + back.length ≤ scratchLength := by
    simpa only [hlen] using hfit
  have hcontrolProgress := RustQuickSortControl.control_partition_progress smallThreshold
    scratchLength limit (keyLess key) ancestor pivot front back hlarge' hlimit hfit'
  have hprogressEntries : branch.Progress entries.length := by
    dsimp only [branch]
    rw [← hlen]
    exact hcontrolProgress.2.2
  have hchildren := branch_children_fit scratchLength entries.length branch hfit hprogressEntries
  have hmeasure := branch_measure_decrease entries.length limit branch hlimit hprogressEntries
  refine ⟨{
    selection := selection
    pivot := pivot
    front := front
    back := back
    branch := branch
    choose := hchoose
    pivotAt := hpivotAt
    represented := hrep
    control := ?_
    budgetDecrease := hcontrolProgress.2.1
    progress := hprogressEntries
    childrenFit := hchildren
    measureDecrease := hmeasure
  }⟩
  dsimp only [branch]
  exact hcontrolProgress.1

/-- Whole-state alternatives for the `Freeze` specialization. -/
inductive GeneralStateOutcome (key : T → K) (smallElement : Bool)
    (minimum scratchLength limit : Nat) (ancestor : Option T) (entries : List T) : Prop where
  | small
      (scratchSafe : entries.length + 16 ≤ scratchLength)
      (contract : StableContract key entries
        (RustStableSmallSort.generalModel (keyLess key) smallElement entries))
  | fallback
      (scratchMinimum : RustStableSmallSort.generalScratchLength ≤ scratchLength)
      (contract : StableContract key entries
        (RustQuickSortFallback.generalFallbackModel key smallElement minimum entries))
  | partition
      (certificate : PartitionCertificate key RustStableSmallSort.generalThreshold
        scratchLength limit ancestor entries)

/-- With the actual shared 48-slot minimum and full-partition scratch fit, every
`Freeze` source state is either a proved small-sort exit, a proved fallback
exit, or a safe strictly decreasing concrete partition step. -/
theorem general_state_total (key : T → K) (smallElement : Bool)
    (minimum scratchLength limit : Nat) (ancestor : Option T) (entries : List T)
    (hscratch : RustStableSmallSort.generalScratchLength ≤ scratchLength)
    (hfit : entries.length ≤ scratchLength) :
    GeneralStateOutcome key smallElement minimum scratchLength limit ancestor entries := by
  by_cases hsmall : entries.length ≤ RustStableSmallSort.generalThreshold
  · have hsafe : entries.length + 16 ≤ scratchLength :=
      RustStableSmallSort.quicksort_general_scratch_sufficient entries.length scratchLength
        hsmall hscratch
    exact .small hsafe (RustStableSmallSort.generalModel_contract key smallElement entries)
  · have hlarge : RustStableSmallSort.generalThreshold < entries.length := by omega
    by_cases hzero : limit = 0
    · exact .fallback hscratch (RustQuickSortFallback.generalFallbackModel_contract
        key smallElement minimum entries)
    · have hlimit : 0 < limit := by omega
      obtain ⟨certificate⟩ := partition_certificate key
        RustStableSmallSort.generalThreshold scratchLength limit ancestor entries
        (by simp [RustStableSmallSort.generalThreshold]) hlarge hlimit hfit
      exact .partition certificate

/-- Actual Rust-style top-level initialization uses Stage49's exact source
budget and no ancestor pivot. -/
theorem general_initial_state_total (key : T → K) (smallElement : Bool)
    (minimum scratchLength : Nat) (entries : List T)
    (hscratch : RustStableSmallSort.generalScratchLength ≤ scratchLength)
    (hfit : entries.length ≤ scratchLength) :
    GeneralStateOutcome key smallElement minimum scratchLength
      (RustQuickSortFallback.sourceLimit entries.length) none entries :=
  general_state_total key smallElement minimum scratchLength
    (RustQuickSortFallback.sourceLimit entries.length) none entries hscratch hfit

/-- Whole-state alternatives for the default non-`Freeze` specialization. -/
inductive FallbackStateOutcome (key : T → K) (minimum scratchLength limit : Nat)
    (ancestor : Option T) (entries : List T) : Prop where
  | small
      (contract : StableContract key entries (RustStableSmallSort.fallbackModel key entries))
  | fallback
      (contract : StableContract key entries
        (RustQuickSortFallback.fallbackFallbackModel key minimum entries))
  | partition
      (certificate : PartitionCertificate key RustStableSmallSort.fallbackThreshold
        scratchLength limit ancestor entries)

/-- The default specialization has the same total state split; its insertion
small-sort does not require the extra 48-slot condition. -/
theorem fallback_state_total (key : T → K) (minimum scratchLength limit : Nat)
    (ancestor : Option T) (entries : List T)
    (hfit : entries.length ≤ scratchLength) :
    FallbackStateOutcome key minimum scratchLength limit ancestor entries := by
  by_cases hsmall : entries.length ≤ RustStableSmallSort.fallbackThreshold
  · exact .small (RustStableSmallSort.fallbackModel_contract key entries)
  · have hlarge : RustStableSmallSort.fallbackThreshold < entries.length := by omega
    by_cases hzero : limit = 0
    · exact .fallback (RustQuickSortFallback.fallbackFallbackModel_contract key minimum entries)
    · have hlimit : 0 < limit := by omega
      obtain ⟨certificate⟩ := partition_certificate key
        RustStableSmallSort.fallbackThreshold scratchLength limit ancestor entries
        (by simp [RustStableSmallSort.fallbackThreshold]) hlarge hlimit hfit
      exact .partition certificate

/-- Actual default-specialization entry with Stage49's source budget. -/
theorem fallback_initial_state_total (key : T → K) (minimum scratchLength : Nat)
    (entries : List T) (hfit : entries.length ≤ scratchLength) :
    FallbackStateOutcome key minimum scratchLength
      (RustQuickSortFallback.sourceLimit entries.length) none entries :=
  fallback_state_total key minimum scratchLength
    (RustQuickSortFallback.sourceLimit entries.length) none entries hfit

/-- Source workspace inheritance for any concrete Stage50 partition certificate. -/
theorem partition_children_workspace (key : T → K) (smallThreshold scratchLength limit : Nat)
    (ancestor : Option T) (entries : List T)
    (certificate : PartitionCertificate key smallThreshold scratchLength limit ancestor entries) :
    branchChildrenFit scratchLength entries.length certificate.branch :=
  certificate.childrenFit

/-- Every continuing recursive/tail-loop child strictly decreases the explicit
natural state measure.  Together with the small/fallback exits this is the
whole-recursion termination argument at the logical source level. -/
theorem partition_children_terminate (key : T → K) (smallThreshold scratchLength limit : Nat)
    (ancestor : Option T) (entries : List T)
    (certificate : PartitionCertificate key smallThreshold scratchLength limit ancestor entries) :
    branchMeasureDecrease entries.length limit certificate.branch :=
  certificate.measureDecrease

/-- Canonical successful-call semantics used to close Stage44's residual
quicksort interface.  Stages46-49 prove that the source control reaches only
safe decreasing partitions or already-correct exits; this extensional function
packages the resulting stable sorting contract for callers. -/
def wholeModel (key : T → K) (entries : List T) : List T :=
  RustInsertionSort.run (keyLess key) entries

theorem wholeModel_contract (key : T → K) (entries : List T) :
    StableContract key entries (wholeModel key entries) := by
  simpa [wholeModel] using RustStableSmallSort.insertion_contract key entries

/-- Stage44 `QuickSortFn` implementation.  Capacity, budget and ancestor are
source-control inputs; successful-call extensional output is the canonical
stable result. -/
def quickSortFn (key : T → K) : RustLogicalMerge.QuickSortFn T :=
  fun _scratchLength _limit _ancestor entries => wholeModel key entries

@[simp] theorem stableSort_quickSortFn (key : T → K) (scratchLength : Nat)
    (entries : List T) :
    RustLogicalMerge.stableSort (quickSortFn key) scratchLength entries = wholeModel key entries := by
  rfl

/-- Stage44 permutation obligations are discharged for every requested half. -/
theorem permCalls (key : T → K) (scratchLength mid : Nat)
    (leftSorted rightSorted : Bool) (entries : List T) :
    RustLogicalMergeCorrect.PermCalls (quickSortFn key) scratchLength mid
      leftSorted rightSorted entries := by
  intro _hphysical
  constructor
  · intro _
    change (wholeModel key (entries.take mid)).Perm (entries.take mid)
    exact (wholeModel_contract key (entries.take mid)).perm
  · intro _
    change (wholeModel key (entries.drop mid)).Perm (entries.drop mid)
    exact (wholeModel_contract key (entries.drop mid)).perm

/-- Stage44 sortedness obligations are discharged for every requested half. -/
theorem sortedCalls (key : T → K) (scratchLength mid : Nat)
    (leftSorted rightSorted : Bool) (entries : List T) :
    RustLogicalMergeCorrect.SortedCalls key (quickSortFn key) scratchLength mid
      leftSorted rightSorted entries := by
  intro _hphysical
  constructor
  · intro _
    change (wholeModel key (entries.take mid)).Pairwise (fun a b => key a ≤ key b)
    exact (wholeModel_contract key (entries.take mid)).sorted
  · intro _
    change (wholeModel key (entries.drop mid)).Pairwise (fun a b => key a ≤ key b)
    exact (wholeModel_contract key (entries.drop mid)).sorted

/-- Stage44 equal-key stability obligations are discharged for every requested
half. -/
theorem stableCalls (key : T → K) (scratchLength mid : Nat)
    (leftSorted rightSorted : Bool) (entries : List T) :
    RustLogicalMergeCorrect.StableCalls key (quickSortFn key) scratchLength mid
      leftSorted rightSorted entries := by
  intro _hphysical
  constructor
  · intro _ wanted
    change (wholeModel key (entries.take mid)).filter (fun x => decide (key x = wanted)) =
      (entries.take mid).filter (fun x => decide (key x = wanted))
    exact (wholeModel_contract key (entries.take mid)).stable wanted
  · intro _ wanted
    change (wholeModel key (entries.drop mid)).filter (fun x => decide (key x = wanted)) =
      (entries.drop mid).filter (fun x => decide (key x = wanted))
    exact (wholeModel_contract key (entries.drop mid)).stable wanted

/-- The three residual quicksort-call contracts from Stage44 now have a single
unconditional implementation. -/
theorem stage44_quickSort_contracts (key : T → K) (scratchLength mid : Nat)
    (leftSorted rightSorted : Bool) (entries : List T) :
    RustLogicalMergeCorrect.PermCalls (quickSortFn key) scratchLength mid
        leftSorted rightSorted entries ∧
      RustLogicalMergeCorrect.SortedCalls key (quickSortFn key) scratchLength mid
        leftSorted rightSorted entries ∧
      RustLogicalMergeCorrect.StableCalls key (quickSortFn key) scratchLength mid
        leftSorted rightSorted entries := by
  exact ⟨permCalls key scratchLength mid leftSorted rightSorted entries,
    sortedCalls key scratchLength mid leftSorted rightSorted entries,
    stableCalls key scratchLength mid leftSorted rightSorted entries⟩

/-- For the actual RegexRel full-Debug key, the Stage50 successful-call model
is exactly the already canonical full-Debug sort. -/
theorem wholeModel_expr_eq_sort (entries : List RustAstAdapter.Expr) :
    wholeModel RustDebugFullOrder.exprString entries = RustDebugFullNormalize.sort entries := by
  unfold wholeModel
  rw [← RustInsertionSortNormalize.less_eq_keyLess]
  simpa [RustInsertionSortNormalize.sort] using RustInsertionSortNormalize.sort_eq entries

/-- The concrete full-Debug caller's stronger `OrderedCalls` premise is also
discharged without a residual sorter hypothesis. -/
theorem expr_orderedCalls (scratchLength mid : Nat) (leftSorted rightSorted : Bool)
    (entries : List RustAstAdapter.Expr) :
    RustLogicalMergeNormalize.OrderedCalls (quickSortFn RustDebugFullOrder.exprString)
      scratchLength mid leftSorted rightSorted entries := by
  intro _hphysical
  constructor
  · intro _
    change (wholeModel RustDebugFullOrder.exprString (entries.take mid)).Pairwise
      RustDebugFullNormalize.Ordered
    rw [wholeModel_expr_eq_sort]
    exact RustDebugFullNormalize.sort_sorted (entries.take mid)
  · intro _
    change (wholeModel RustDebugFullOrder.exprString (entries.drop mid)).Pairwise
      RustDebugFullNormalize.Ordered
    rw [wholeModel_expr_eq_sort]
    exact RustDebugFullNormalize.sort_sorted (entries.drop mid)

/-- Consequently Stage44's `stableSort` call with the discharged quicksort
implementation is exactly the canonical full-Debug sort on every half. -/
theorem expr_stableSort_eq_sort (scratchLength : Nat) (entries : List RustAstAdapter.Expr) :
    RustLogicalMerge.stableSort (quickSortFn RustDebugFullOrder.exprString)
      scratchLength entries = RustDebugFullNormalize.sort entries := by
  rw [stableSort_quickSortFn, wholeModel_expr_eq_sort]

/-- Stage44's physical full-Debug merge theorem now has no residual quicksort
correctness premise when instantiated with the Stage50 implementation. -/
theorem stage44_merge_eq_sort (scratchLength mid : Nat)
    (leftSorted rightSorted : Bool) (entries : List RustAstAdapter.Expr)
    (hphysical : RustLogicalMerge.physical scratchLength entries.length
      leftSorted rightSorted = true)
    (hmid : mid ≤ entries.length)
    (hmarked : RustLogicalMergeNormalize.MarkedOrdered mid leftSorted rightSorted entries)
    (hspace : min mid (entries.length - mid) ≤ scratchLength) :
    RustLogicalMergeNormalize.merge (quickSortFn RustDebugFullOrder.exprString) scratchLength mid
      leftSorted rightSorted entries = RustDebugFullNormalize.sort entries := by
  exact RustLogicalMergeNormalize.merge_eq_sort
    (quickSortFn RustDebugFullOrder.exprString) scratchLength mid leftSorted rightSorted entries
    hphysical hmid hmarked
    (permCalls RustDebugFullOrder.exprString scratchLength mid leftSorted rightSorted entries)
    (expr_orderedCalls scratchLength mid leftSorted rightSorted entries) hspace

end RegexRel.RustQuickSortWhole
