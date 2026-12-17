module

public import RegexRel.RustStablePartition
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
# Stable quicksort control and termination measure

This module composes Stage45's stable-partition progress theorems with the
source-level control split used by Rust 1.99.1 stable quicksort.  It covers the
successful pure-callback fragment after an in-bounds pivot occurrence has been
selected: the left-ancestor test, ordinary partition, zero-left retry with the
reverse comparator, recursive split, limit decrement, small-sort exit,
fallback exit, and the full-partition scratch guard.

The concrete `choose_pivot` implementation, small-sort body, eager-driftsort
fallback, raw pivot copy/interior-mutability behavior, pointer semantics and
panic/unwind behavior remain separate.  In particular, `ancestorRequestsEqual`
records the exact source Boolean test; calling it mathematical equality needs
the later order/ancestor invariant.
-/

namespace RegexRel.RustQuickSortControl

open RustStablePartition

universe u
variable {T : Type u}

/-- Comparator used by the source's equal-class partition:
`|a, b| !is_less(b, a)`. -/
def equalLess (less : T → T → Bool) (a b : T) : Bool := !less b a

/-- Exact source Boolean initialized from the optional left ancestor pivot. -/
def ancestorRequestsEqual (less : T → T → Bool) : Option T → T → Bool
  | none, _ => false
  | some ancestor, pivot => !less ancestor pivot

@[simp] theorem ancestorRequestsEqual_none (less : T → T → Bool) (pivot : T) :
    ancestorRequestsEqual less none pivot = false := rfl

@[simp] theorem ancestorRequestsEqual_some (less : T → T → Bool) (ancestor pivot : T) :
    ancestorRequestsEqual less (some ancestor) pivot = !less ancestor pivot := rfl

/-- The current source slice represented around its already-selected pivot. -/
def represented (front : List T) (pivot : T) (back : List T) : List T :=
  front ++ pivot :: back

@[simp] theorem represented_length (front : List T) (pivot : T) (back : List T) :
    (represented front pivot back).length = front.length + 1 + back.length := by
  simp [represented]
  omega

/-- The represented pivot is exactly at the prefix length. -/
@[simp] theorem represented_pivot (front : List T) (pivot : T) (back : List T) :
    (represented front pivot back)[front.length]? = some pivot := by
  unfold represented
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

/-- Stage45's guarded partition runner agrees exactly with the represented
source slice when full-partition scratch is available. -/
theorem partition_run_represented (less : T → T → Bool) (scratchLength : Nat)
    (pivotGoesLeft : Bool) (front : List T) (pivot : T) (back : List T)
    (hspace : front.length + 1 + back.length ≤ scratchLength) :
    RustStablePartition.run less scratchLength front.length pivotGoesLeft
        (represented front pivot back) =
      some (partition less pivot pivotGoesLeft front back) := by
  have hspace' : (represented front pivot back).length ≤ scratchLength := by
    simpa using hspace
  have htake : (represented front pivot back).take front.length = front := by
    simpa [represented] using
      (List.take_append_length (l₁ := front) (l₂ := pivot :: back))
  have hdrop : (represented front pivot back).drop (front.length + 1) = back := by
    simpa [represented, List.append_assoc] using
      (List.drop_append_length (l₁ := front ++ [pivot]) (l₂ := back))
  have h := RustStablePartition.run_valid less scratchLength front.length pivotGoesLeft
    (represented front pivot back) pivot hspace' (represented_pivot front pivot back)
  simpa [htake, hdrop] using h

/-- The two recursive shapes after a successful partitioning decision.  In the
equal case the prefix is finished and only the suffix continues.  In the split
case the source recurses on the right and then continues its loop on the left. -/
inductive Branch where
  | equal (midEq : Nat)
  | split (mid : Nat)
  deriving DecidableEq, Repr

/-- Strict length decrease required from each active quicksort branch. -/
def Branch.Progress (length : Nat) : Branch → Prop
  | .equal midEq => length - midEq < length
  | .split mid => mid < length ∧ length - mid < length

/-- Exact post-pivot source decision for the pure fragment.  An ancestor hit
skips the ordinary partition.  Otherwise the source first partitions with
`pivot_goes_left = false` and retries with the reverse comparator exactly when
that ordinary left partition is empty. -/
def chooseBranch (less : T → T → Bool) (ancestor : Option T) (pivot : T)
    (front back : List T) : Branch :=
  if ancestorRequestsEqual less ancestor pivot then
    .equal (partition (equalLess less) pivot true front back).numLeft
  else
    let ordinary := partition less pivot false front back
    if ordinary.numLeft = 0 then
      .equal (partition (equalLess less) pivot true front back).numLeft
    else
      .split ordinary.numLeft

theorem chooseBranch_ancestor (less : T → T → Bool) (ancestor : Option T) (pivot : T)
    (front back : List T) (h : ancestorRequestsEqual less ancestor pivot = true) :
    chooseBranch less ancestor pivot front back =
      .equal (partition (equalLess less) pivot true front back).numLeft := by
  simp [chooseBranch, h]

theorem chooseBranch_ordinary_zero (less : T → T → Bool) (ancestor : Option T) (pivot : T)
    (front back : List T) (ha : ancestorRequestsEqual less ancestor pivot = false)
    (hz : (partition less pivot false front back).numLeft = 0) :
    chooseBranch less ancestor pivot front back =
      .equal (partition (equalLess less) pivot true front back).numLeft := by
  simp [chooseBranch, ha, hz]

theorem chooseBranch_ordinary_split (less : T → T → Bool) (ancestor : Option T) (pivot : T)
    (front back : List T) (ha : ancestorRequestsEqual less ancestor pivot = false)
    (hz : (partition less pivot false front back).numLeft ≠ 0) :
    chooseBranch less ancestor pivot front back =
      .split (partition less pivot false front back).numLeft := by
  simp [chooseBranch, ha, hz]

/-- Stage45 closes the well-foundedness obligation of every successful
post-pivot branch.  No ordering law is needed for this length argument: the
pivot's forced side alone makes the continuing subproblem(s) smaller. -/
theorem chooseBranch_progress (less : T → T → Bool) (ancestor : Option T) (pivot : T)
    (front back : List T) :
    (chooseBranch less ancestor pivot front back).Progress
      (front.length + 1 + back.length) := by
  by_cases ha : ancestorRequestsEqual less ancestor pivot = true
  · rw [chooseBranch_ancestor less ancestor pivot front back ha]
    exact RustStablePartition.partition_true_suffix_lt (equalLess less) pivot front back
  · have haf : ancestorRequestsEqual less ancestor pivot = false := by
      cases h : ancestorRequestsEqual less ancestor pivot <;> simp_all
    by_cases hz : (partition less pivot false front back).numLeft = 0
    · rw [chooseBranch_ordinary_zero less ancestor pivot front back haf hz]
      exact RustStablePartition.partition_true_suffix_lt (equalLess less) pivot front back
    · rw [chooseBranch_ordinary_split less ancestor pivot front back haf hz]
      have hpos : 0 < (partition less pivot false front back).numLeft := by omega
      exact RustStablePartition.partition_false_recursive_bounds less pivot front back hpos

/-- Observable control outcome at the top of one quicksort loop iteration.
`abortScratch` is the logical projection of the later `stable_partition` abort
when the active partition does not fit the full scratch slice; it does not
claim the guard is executed before pivot selection in machine code. -/
inductive Step where
  | smallSort
  | fallback
  | abortScratch
  | partition (nextLimit : Nat) (branch : Branch)
  deriving DecidableEq, Repr

/-- Source guard order through the partition outcome, parameterized by the
already selected pivot decomposition. -/
def control (smallThreshold scratchLength limit : Nat) (less : T → T → Bool)
    (ancestor : Option T) (pivot : T) (front back : List T) : Step :=
  let length := front.length + 1 + back.length
  if length ≤ smallThreshold then
    .smallSort
  else if limit = 0 then
    .fallback
  else if length ≤ scratchLength then
    .partition (limit - 1) (chooseBranch less ancestor pivot front back)
  else
    .abortScratch

theorem control_small (smallThreshold scratchLength limit : Nat) (less : T → T → Bool)
    (ancestor : Option T) (pivot : T) (front back : List T)
    (hsmall : front.length + 1 + back.length ≤ smallThreshold) :
    control smallThreshold scratchLength limit less ancestor pivot front back = .smallSort := by
  simp [control, hsmall]

theorem control_fallback (smallThreshold scratchLength : Nat) (less : T → T → Bool)
    (ancestor : Option T) (pivot : T) (front back : List T)
    (hlarge : smallThreshold < front.length + 1 + back.length) :
    control smallThreshold scratchLength 0 less ancestor pivot front back = .fallback := by
  simp [control, Nat.not_le.mpr hlarge]

theorem control_abort_scratch (smallThreshold scratchLength limit : Nat)
    (less : T → T → Bool) (ancestor : Option T) (pivot : T) (front back : List T)
    (hlarge : smallThreshold < front.length + 1 + back.length)
    (hlimit : 0 < limit)
    (hshort : scratchLength < front.length + 1 + back.length) :
    control smallThreshold scratchLength limit less ancestor pivot front back = .abortScratch := by
  simp [control, Nat.not_le.mpr hlarge, Nat.ne_of_gt hlimit, Nat.not_le.mpr hshort]

theorem control_partition (smallThreshold scratchLength limit : Nat)
    (less : T → T → Bool) (ancestor : Option T) (pivot : T) (front back : List T)
    (hlarge : smallThreshold < front.length + 1 + back.length)
    (hlimit : 0 < limit)
    (hspace : front.length + 1 + back.length ≤ scratchLength) :
    control smallThreshold scratchLength limit less ancestor pivot front back =
      .partition (limit - 1) (chooseBranch less ancestor pivot front back) := by
  simp [control, Nat.not_le.mpr hlarge, Nat.ne_of_gt hlimit, hspace]

/-- An active source partition consumes one unit of the bad-pivot budget and
all recursive/tail-loop children are strictly shorter than the current slice. -/
theorem control_partition_progress (smallThreshold scratchLength limit : Nat)
    (less : T → T → Bool) (ancestor : Option T) (pivot : T) (front back : List T)
    (hlarge : smallThreshold < front.length + 1 + back.length)
    (hlimit : 0 < limit)
    (hspace : front.length + 1 + back.length ≤ scratchLength) :
    control smallThreshold scratchLength limit less ancestor pivot front back =
        .partition (limit - 1) (chooseBranch less ancestor pivot front back) ∧
      limit - 1 < limit ∧
      (chooseBranch less ancestor pivot front back).Progress
        (front.length + 1 + back.length) := by
  constructor
  · exact control_partition smallThreshold scratchLength limit less ancestor pivot front back
      hlarge hlimit hspace
  constructor
  · omega
  · exact chooseBranch_progress less ancestor pivot front back

end RegexRel.RustQuickSortControl
