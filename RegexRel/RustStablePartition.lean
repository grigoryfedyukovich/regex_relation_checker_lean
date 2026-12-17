module

public import Lean.Elab.Tactic.Omega
public import Init.Data.List.Lemmas

@[expose] public section

/-!
# Rust stable-partition refinement

This module models the successful, pure-callback portion of Rust 1.99.1's
stable quicksort partition helper.  The physical implementation scans left to
right, writes the left class forward, writes the right class backwards, skips a
self-comparison at the pivot, and reverses the right scratch segment while
copying it back.  The model keeps that reversed-right state explicit.

`run` maps the two source abort guards to `none`: the scratch slice must cover
the complete current partition and the pivot occurrence must be in bounds.
Interior-mutability repair, panic behavior, pointer provenance, and physical
moves remain outside this pure semantic refinement.
-/

namespace RegexRel.RustStablePartition

universe u
variable {T : Type u}

/-- Logical contents of the source `PartitionState`.  `rightRev` is the
right-class scratch segment in the order in which the source stores it. -/
structure State (T : Type u) where
  left : List T
  rightRev : List T
  numLeft : Nat
  scanned : Nat
  deriving Repr

@[simp] def initial : State T := ⟨[], [], 0, 0⟩

/-- One semantic `partition_one` step. -/
def step (state : State T) (value : T) (towardsLeft : Bool) : State T :=
  if towardsLeft then
    ⟨state.left ++ [value], state.rightRev, state.numLeft + 1, state.scanned + 1⟩
  else
    ⟨state.left, value :: state.rightRev, state.numLeft, state.scanned + 1⟩

@[simp] theorem step_true (state : State T) (value : T) :
    step state value true =
      ⟨state.left ++ [value], state.rightRev, state.numLeft + 1, state.scanned + 1⟩ := rfl

@[simp] theorem step_false (state : State T) (value : T) :
    step state value false =
      ⟨state.left, value :: state.rightRev, state.numLeft, state.scanned + 1⟩ := rfl

/-- Left-to-right source scan for all non-pivot occurrences. -/
def scan (decide : T → Bool) : State T → List T → State T
  | state, [] => state
  | state, value :: tail => scan decide (step state value (decide value)) tail

@[simp] theorem scan_nil (decide : T → Bool) (state : State T) :
    scan decide state [] = state := rfl

@[simp] theorem scan_cons (decide : T → Bool) (state : State T) (value : T) (tail : List T) :
    scan decide state (value :: tail) = scan decide (step state value (decide value)) tail := rfl

/-- Filtering cannot increase the number of occurrences.  Kept local so this
component depends only on Lean's standard list and arithmetic libraries. -/
theorem filter_length_le (decide : T → Bool) (entries : List T) :
    (entries.filter decide).length ≤ entries.length := by
  induction entries with
  | nil => simp
  | cons head tail ih =>
      cases h : decide head <;> simp [h]
      all_goals omega

/-- Forward writes preserve occurrence order in the left class. -/
theorem scan_left (decide : T → Bool) (state : State T) (entries : List T) :
    (scan decide state entries).left = state.left ++ entries.filter decide := by
  induction entries generalizing state with
  | nil => simp
  | cons head tail ih =>
      rw [scan_cons, ih]
      cases h : decide head <;> simp [step, h, List.append_assoc]

/-- Reverse scratch writes contain exactly the right class in reverse occurrence order. -/
theorem scan_rightRev (decide : T → Bool) (state : State T) (entries : List T) :
    (scan decide state entries).rightRev =
      (entries.filter (fun value => !decide value)).reverse ++ state.rightRev := by
  induction entries generalizing state with
  | nil => simp
  | cons head tail ih =>
      rw [scan_cons, ih]
      cases h : decide head <;> simp [step, h, List.append_assoc]

/-- `num_left` is the old count plus exactly the true decisions. -/
theorem scan_numLeft (decide : T → Bool) (state : State T) (entries : List T) :
    (scan decide state entries).numLeft =
      state.numLeft + (entries.filter decide).length := by
  induction entries generalizing state with
  | nil => simp
  | cons head tail ih =>
      rw [scan_cons, ih]
      cases h : decide head <;> simp [step, h]
      all_goals omega

/-- Every scan occurrence advances the source scan pointer once. -/
theorem scan_scanned (decide : T → Bool) (state : State T) (entries : List T) :
    (scan decide state entries).scanned = state.scanned + entries.length := by
  induction entries generalizing state with
  | nil => simp
  | cons head tail ih =>
      rw [scan_cons, ih]
      cases h : decide head <;> simp [step, h]
      all_goals omega

structure Result (T : Type u) where
  output : List T
  left : List T
  right : List T
  rightScratchRev : List T
  numLeft : Nat
  scanned : Nat
  compared : List T
  deriving Repr

/-- Source-shaped successful partition after splitting around the selected pivot
occurrence.  The comparator is invoked on `front` and `back`, but not on the
pivot occurrence itself. -/
def partition (less : T → T → Bool) (pivot : T) (pivotGoesLeft : Bool)
    (front back : List T) : Result T :=
  let decide := fun value => less value pivot
  let beforePivot := scan decide initial front
  let withPivot := step beforePivot pivot pivotGoesLeft
  let final := scan decide withPivot back
  let stableRight := final.rightRev.reverse
  ⟨final.left ++ stableRight, final.left, stableRight, final.rightRev,
    final.numLeft, final.scanned, front ++ back⟩

@[simp] theorem partition_output (less : T → T → Bool) (pivot : T) (pivotGoesLeft : Bool)
    (front back : List T) :
    (partition less pivot pivotGoesLeft front back).output =
      (partition less pivot pivotGoesLeft front back).left ++
        (partition less pivot pivotGoesLeft front back).right := by
  rfl

/-- Exact source-order occurrence sequence for the left class. -/
theorem partition_left (less : T → T → Bool) (pivot : T) (pivotGoesLeft : Bool)
    (front back : List T) :
    (partition less pivot pivotGoesLeft front back).left =
      front.filter (fun value => less value pivot) ++
        (if pivotGoesLeft then [pivot] else []) ++
          back.filter (fun value => less value pivot) := by
  cases pivotGoesLeft <;>
    simp [partition, scan_left, scan_rightRev, scan_numLeft, scan_scanned, step, initial,
      List.append_assoc]

/-- Exact source-order occurrence sequence for the right class after the source
reverses the right scratch segment while copying it back. -/
theorem partition_right (less : T → T → Bool) (pivot : T) (pivotGoesLeft : Bool)
    (front back : List T) :
    (partition less pivot pivotGoesLeft front back).right =
      front.filter (fun value => !less value pivot) ++
        (if pivotGoesLeft then [] else [pivot]) ++
          back.filter (fun value => !less value pivot) := by
  cases pivotGoesLeft <;>
    simp [partition, scan_left, scan_rightRev, scan_numLeft, scan_scanned, step, initial,
      List.reverse_append, List.append_assoc]

/-- Before copy-back, the source holds the right class in reverse order. -/
theorem partition_right_scratch (less : T → T → Bool) (pivot : T) (pivotGoesLeft : Bool)
    (front back : List T) :
    (partition less pivot pivotGoesLeft front back).rightScratchRev =
      (partition less pivot pivotGoesLeft front back).right.reverse := by
  simp [partition]

/-- The source calls the comparator on every occurrence except the selected pivot,
in left-to-right occurrence order. -/
@[simp] theorem partition_compared (less : T → T → Bool) (pivot : T) (pivotGoesLeft : Bool)
    (front back : List T) :
    (partition less pivot pivotGoesLeft front back).compared = front ++ back := rfl

@[simp] theorem partition_comparison_count (less : T → T → Bool) (pivot : T)
    (pivotGoesLeft : Bool) (front back : List T) :
    (partition less pivot pivotGoesLeft front back).compared.length + 1 =
      front.length + 1 + back.length := by
  simp [partition]
  omega

/-- `partition_one` is called exactly once per occurrence, including the pivot. -/
@[simp] theorem partition_scanned (less : T → T → Bool) (pivot : T)
    (pivotGoesLeft : Bool) (front back : List T) :
    (partition less pivot pivotGoesLeft front back).scanned =
      front.length + 1 + back.length := by
  cases pivotGoesLeft <;>
    simp [partition, scan_scanned, step, initial]
  all_goals omega

/-- Returned `num_left` is exactly the final stable left-class length. -/
theorem partition_numLeft_eq_left_length (less : T → T → Bool) (pivot : T)
    (pivotGoesLeft : Bool) (front back : List T) :
    (partition less pivot pivotGoesLeft front back).numLeft =
      (partition less pivot pivotGoesLeft front back).left.length := by
  cases pivotGoesLeft <;>
    simp [partition, scan_numLeft, scan_left, step, initial, List.append_assoc]
  all_goals omega

/-- Count formula exposing the forced pivot decision. -/
theorem partition_numLeft (less : T → T → Bool) (pivot : T) (pivotGoesLeft : Bool)
    (front back : List T) :
    (partition less pivot pivotGoesLeft front back).numLeft =
      (front.filter (fun value => less value pivot)).length +
        (if pivotGoesLeft then 1 else 0) +
          (back.filter (fun value => less value pivot)).length := by
  cases pivotGoesLeft <;>
    simp [partition, scan_numLeft, step, initial]
  all_goals omega

/-- The source's `num_left <= len` safety fact. -/
theorem partition_numLeft_le (less : T → T → Bool) (pivot : T) (pivotGoesLeft : Bool)
    (front back : List T) :
    (partition less pivot pivotGoesLeft front back).numLeft ≤
      front.length + 1 + back.length := by
  have hf := filter_length_le (fun value => less value pivot) front
  have hb := filter_length_le (fun value => less value pivot) back
  rw [partition_numLeft]
  cases pivotGoesLeft <;> simp
  all_goals omega

/-- In the ordinary `< pivot` partition the pivot is forced right, so the left
partition is strictly smaller than the current input. -/
theorem partition_false_numLeft_lt (less : T → T → Bool) (pivot : T)
    (front back : List T) :
    (partition less pivot false front back).numLeft < front.length + 1 + back.length := by
  have hf := filter_length_le (fun value => less value pivot) front
  have hb := filter_length_le (fun value => less value pivot) back
  rw [partition_numLeft]
  simp
  omega

/-- In the equal-class partition the pivot is forced left, so `mid_eq` is positive. -/
theorem partition_true_numLeft_pos (less : T → T → Bool) (pivot : T)
    (front back : List T) :
    0 < (partition less pivot true front back).numLeft := by
  rw [partition_numLeft]
  simp
  omega

/-- Exact bounds used by quicksort's ordinary recursive split once the source has
ruled out the empty-left case.  Both pieces are strictly smaller. -/
theorem partition_false_recursive_bounds (less : T → T → Bool) (pivot : T)
    (front back : List T)
    (hleft : 0 < (partition less pivot false front back).numLeft) :
    (partition less pivot false front back).numLeft < front.length + 1 + back.length ∧
      front.length + 1 + back.length -
          (partition less pivot false front back).numLeft < front.length + 1 + back.length := by
  have hlt := partition_false_numLeft_lt less pivot front back
  constructor
  · exact hlt
  · omega

/-- Exact progress bound for the equal-partition path: dropping the nonempty
left/equal prefix strictly shrinks the continuing suffix. -/
theorem partition_true_suffix_lt (less : T → T → Bool) (pivot : T)
    (front back : List T) :
    front.length + 1 + back.length -
        (partition less pivot true front back).numLeft < front.length + 1 + back.length := by
  have hpos := partition_true_numLeft_pos less pivot front back
  have hle := partition_numLeft_le less pivot true front back
  omega

/-- Source-level progress split used by `quicksort`: a zero ordinary left
partition takes the equal-partition path, whose forced pivot makes the
continuing suffix smaller; otherwise both ordinary pieces are smaller. -/
theorem quicksort_partition_progress (less equalLess : T → T → Bool) (pivot : T)
    (front back : List T) :
    ((partition less pivot false front back).numLeft = 0 ∧
        front.length + 1 + back.length -
          (partition equalLess pivot true front back).numLeft < front.length + 1 + back.length) ∨
      (0 < (partition less pivot false front back).numLeft ∧
        (partition less pivot false front back).numLeft < front.length + 1 + back.length ∧
        front.length + 1 + back.length -
          (partition less pivot false front back).numLeft < front.length + 1 + back.length) := by
  by_cases hzero : (partition less pivot false front back).numLeft = 0
  · left
    exact ⟨hzero, partition_true_suffix_lt equalLess pivot front back⟩
  · right
    have hpos : 0 < (partition less pivot false front back).numLeft := by omega
    have hb := partition_false_recursive_bounds less pivot front back hpos
    exact ⟨hpos, hb.1, hb.2⟩

/-- The pure model of the source's two abort guards. -/
def run (less : T → T → Bool) (scratchLength pivotPos : Nat) (pivotGoesLeft : Bool)
    (entries : List T) : Option (Result T) :=
  if entries.length ≤ scratchLength then
    match entries[pivotPos]? with
    | none => none
    | some pivot =>
        some (partition less pivot pivotGoesLeft (entries.take pivotPos)
          (entries.drop (pivotPos + 1)))
  else none

/-- Insufficient full-partition scratch reaches the source abort guard. -/
theorem run_short_scratch (less : T → T → Bool) (scratchLength pivotPos : Nat)
    (pivotGoesLeft : Bool) (entries : List T) (h : scratchLength < entries.length) :
    run less scratchLength pivotPos pivotGoesLeft entries = none := by
  simp [run, Nat.not_le.mpr h]

/-- An out-of-bounds pivot reaches the other source abort guard. -/
theorem run_missing_pivot (less : T → T → Bool) (scratchLength pivotPos : Nat)
    (pivotGoesLeft : Bool) (entries : List T) (hspace : entries.length ≤ scratchLength)
    (hpivot : entries[pivotPos]? = none) :
    run less scratchLength pivotPos pivotGoesLeft entries = none := by
  simp [run, hspace, hpivot]

/-- Under the two source guards, `run` is exactly the successful partition above. -/
theorem run_valid (less : T → T → Bool) (scratchLength pivotPos : Nat)
    (pivotGoesLeft : Bool) (entries : List T) (pivot : T)
    (hspace : entries.length ≤ scratchLength) (hpivot : entries[pivotPos]? = some pivot) :
    run less scratchLength pivotPos pivotGoesLeft entries =
      some (partition less pivot pivotGoesLeft (entries.take pivotPos)
        (entries.drop (pivotPos + 1))) := by
  simp [run, hspace, hpivot]

end RegexRel.RustStablePartition
