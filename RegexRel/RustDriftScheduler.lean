module

public import RegexRel.RustQuickSortWhole
public import RegexRel.RustDriftCreateRun
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Nodup
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
# Driftsort / powersort stack scheduler

This module models the outer Rust 1.99.1 driftsort scheduler after run creation
and logical-merge correctness have already been separated into earlier stages.
The proof representation stores the initialized source stack in reverse order,
so the source's top-of-stack pop is a list-head operation.

The scheduler model keeps the source invariants that matter for memory safety
and termination:

* the active desired depths are strictly ordered;
* desired depths used by non-final merge-tree nodes are below 64;
* a valid stack therefore fits strictly inside the source's 66-slot arrays;
* collapse preserves the total represented run length;
* normal run discovery advances the scan index by a positive bounded run;
* collapse plus push preserves the scan/run-length invariant; and
* the final root-depth collapse terminates with at most the sentinel cell.

`mergeTreeDepthNat` is the natural-number form of the source expression
`leading_zeros((f*x) ^ (f*y))`.  Its `Fin 64` packaging is intentionally
conditional on the xor word being nonzero; the Rust source's separate u64
no-overflow/nonzero arithmetic argument remains a machine-arithmetic
refinement rather than being hidden in this logical scheduler proof.
-/

namespace RegexRel.RustDriftScheduler

universe u

/-- Rust's non-final desired depths are strictly below 64. -/
abbrev Depth := Fin 64

/-- Natural-number counterpart of 64-bit `leading_zeros`, on words already
known to be representable in the source arithmetic. -/
def leadingZeros64 (word : Nat) : Nat :=
  if word = 0 then 64 else 63 - Nat.log2 word

@[simp] theorem leadingZeros64_zero : leadingZeros64 0 = 64 := by
  simp [leadingZeros64]

theorem leadingZeros64_le (word : Nat) : leadingZeros64 word ≤ 64 := by
  unfold leadingZeros64
  split
  · omega
  · exact Nat.le_trans (Nat.sub_le 63 (Nat.log2 word)) (by omega)

theorem leadingZeros64_lt (word : Nat) (hne : word ≠ 0) : leadingZeros64 word < 64 := by
  simp [leadingZeros64, hne]
  exact Nat.lt_of_le_of_lt (Nat.sub_le 63 (Nat.log2 word)) (by omega)

/-- Natural-number form of `ceil(2^62 / n)`.  The source calls this only for
positive whole-slice lengths. -/
def mergeTreeScaleFactor (n : Nat) : Nat :=
  if n = 0 then 0 else (2 ^ 62 + n - 1) / n

@[simp] theorem mergeTreeScaleFactor_zero : mergeTreeScaleFactor 0 = 0 := by
  simp [mergeTreeScaleFactor]

theorem mergeTreeScaleFactor_eq (n : Nat) (hn : n ≠ 0) :
    mergeTreeScaleFactor n = (2 ^ 62 + n - 1) / n := by
  simp [mergeTreeScaleFactor, hn]

/-- The xor word used by Rust's `merge_tree_depth`. -/
def mergeTreeWord (left mid right scaleFactor : Nat) : Nat :=
  Nat.xor (scaleFactor * (left + mid)) (scaleFactor * (mid + right))

/-- Natural-number desired-depth formula corresponding to the Rust source. -/
def mergeTreeDepthNat (left mid right scaleFactor : Nat) : Nat :=
  leadingZeros64 (mergeTreeWord left mid right scaleFactor)

theorem mergeTreeDepthNat_le (left mid right scaleFactor : Nat) :
    mergeTreeDepthNat left mid right scaleFactor ≤ 64 :=
  leadingZeros64_le _

theorem mergeTreeDepthNat_lt (left mid right scaleFactor : Nat)
    (hne : mergeTreeWord left mid right scaleFactor ≠ 0) :
    mergeTreeDepthNat left mid right scaleFactor < 64 :=
  leadingZeros64_lt _ hne

/-- Package a non-final desired depth in the exact scheduler range. -/
def mergeTreeDepth (left mid right scaleFactor : Nat)
    (hne : mergeTreeWord left mid right scaleFactor ≠ 0) : Depth :=
  ⟨mergeTreeDepthNat left mid right scaleFactor,
    mergeTreeDepthNat_lt left mid right scaleFactor hne⟩

@[simp] theorem mergeTreeDepth_val (left mid right scaleFactor : Nat)
    (hne : mergeTreeWord left mid right scaleFactor ≠ 0) :
    (mergeTreeDepth left mid right scaleFactor hne).val =
      mergeTreeDepthNat left mid right scaleFactor := rfl

/-- Logical run descriptor used only by the scheduler. -/
structure Run where
  length : Nat
  sorted : Bool
  deriving DecidableEq, Repr

/-- Exact source descriptor branch of `logical_merge`, abstracting away the
already-proved list transformation itself. -/
def logicalMergeRun (scratchLength : Nat) (left right : Run) : Run :=
  if left.length + right.length ≤ scratchLength ∧ left.sorted = false ∧ right.sorted = false then
    ⟨left.length + right.length, false⟩
  else
    ⟨left.length + right.length, true⟩

@[simp] theorem logicalMergeRun_length (scratchLength : Nat) (left right : Run) :
    (logicalMergeRun scratchLength left right).length = left.length + right.length := by
  unfold logicalMergeRun
  split <;> rfl

/-- A stack cell is a previously completed run together with the desired depth
of the split immediately to its right. -/
structure Cell where
  run : Run
  desiredDepth : Depth
  deriving DecidableEq, Repr

/-- The initialized source stack is represented top-first. -/
def stackRunLength (stack : List Cell) : Nat :=
  (stack.map fun cell => cell.run.length).sum

@[simp] theorem stackRunLength_nil : stackRunLength ([] : List Cell) = 0 := by
  simp [stackRunLength]

@[simp] theorem stackRunLength_cons (cell : Cell) (stack : List Cell) :
    stackRunLength (cell :: stack) = cell.run.length + stackRunLength stack := by
  simp [stackRunLength]

/-- All cells except the final sentinel participate in the strict desired-depth
ordering.  Reversal turns the source's increasing bottom-to-top order into a
decreasing top-to-bottom order. -/
def activeDepths (stack : List Cell) : List Depth :=
  (stack.dropLast.map fun cell => cell.desiredDepth)

@[simp] theorem activeDepths_nil : activeDepths ([] : List Cell) = [] := by
  rfl

@[simp] theorem activeDepths_singleton (cell : Cell) : activeDepths [cell] = [] := by
  simp [activeDepths]

@[simp] theorem activeDepths_cons_cons (top next : Cell) (rest : List Cell) :
    activeDepths (top :: next :: rest) = top.desiredDepth :: activeDepths (next :: rest) := by
  simp [activeDepths]

/-- Source desired-depth stack invariant, in reversed representation. -/
def StrictDepths (stack : List Cell) : Prop :=
  (activeDepths stack).Pairwise (· > ·)

@[simp] theorem strictDepths_nil : StrictDepths ([] : List Cell) := by
  simp [StrictDepths]

@[simp] theorem strictDepths_singleton (cell : Cell) : StrictDepths [cell] := by
  simp [StrictDepths]

/-- The active-depth list has exactly one fewer element than a nonempty source
stack. -/
theorem activeDepths_length (stack : List Cell) :
    (activeDepths stack).length = stack.length - 1 := by
  cases stack with
  | nil => simp [activeDepths]
  | cons head tail => simp [activeDepths]

/-- Strict desired depths alone imply a stronger bound than the source's
66-cell allocation: at most 64 active depths plus the sentinel. -/
theorem strictDepths_stack_capacity (stack : List Cell) (hstrict : StrictDepths stack) :
    stack.length ≤ 65 := by
  have hpair : (activeDepths stack).Pairwise (· > ·) := hstrict
  have hnodup : (activeDepths stack).Nodup := hpair.nodup
  have hcard : (activeDepths stack).length ≤ Fintype.card Depth :=
    hnodup.length_le_card
  have hactive : (activeDepths stack).length ≤ 64 := by
    simpa [Depth] using hcard
  have hlen := activeDepths_length stack
  omega

/-- The source's 66-slot arrays are therefore sufficient before every write. -/
theorem strictDepths_source_capacity (stack : List Cell) (hstrict : StrictDepths stack) :
    stack.length < 66 := by
  have := strictDepths_stack_capacity stack hstrict
  omega

/-- Pop-and-merge loop corresponding to lines 87--96 of `stable/drift.rs`.
The source stack is reversed, so the top cell is the list head. -/
def collapse (scratchLength : Nat) (incomingDepth : Depth) :
    List Cell → Run → List Cell × Run
  | [], prev => ([], prev)
  | [only], prev => ([only], prev)
  | top :: next :: rest, prev =>
      if incomingDepth ≤ top.desiredDepth then
        collapse scratchLength incomingDepth (next :: rest)
          (logicalMergeRun scratchLength top.run prev)
      else
        (top :: next :: rest, prev)

/-- Collapse never increases the represented total run length.  It preserves it
exactly because every logical merge replaces two adjacent runs by their sum. -/
theorem collapse_mass (scratchLength : Nat) (incomingDepth : Depth)
    (stack : List Cell) (prev : Run) :
    stackRunLength (collapse scratchLength incomingDepth stack prev).1 +
        (collapse scratchLength incomingDepth stack prev).2.length =
      stackRunLength stack + prev.length := by
  induction stack generalizing prev with
  | nil => simp [collapse]
  | cons top rest ih =>
      cases rest with
      | nil => simp [collapse]
      | cons next tail =>
          simp only [collapse]
          split
          · have h := ih (prev := logicalMergeRun scratchLength top.run prev)
            simp only [stackRunLength_cons, logicalMergeRun_length] at h ⊢
            omega
          · rfl

/-- Removing top cells preserves the source desired-depth invariant. -/
theorem collapse_strict (scratchLength : Nat) (incomingDepth : Depth)
    (stack : List Cell) (prev : Run) (hstrict : StrictDepths stack) :
    StrictDepths (collapse scratchLength incomingDepth stack prev).1 := by
  induction stack generalizing prev with
  | nil => simp [collapse]
  | cons top rest ih =>
      cases rest with
      | nil => simp [collapse]
      | cons next tail =>
          simp only [collapse]
          split
          · apply ih
            unfold StrictDepths at hstrict ⊢
            rw [activeDepths_cons_cons] at hstrict
            exact hstrict.tail
          · exact hstrict

/-- When collapse stops with at least two cells, the surviving top desired depth
is strictly shallower than the incoming node. -/
def ReadyForPush (incomingDepth : Depth) (stack : List Cell) : Prop :=
  stack.length ≤ 1 ∨
    ∃ top next rest, stack = top :: next :: rest ∧ top.desiredDepth < incomingDepth

theorem collapse_ready (scratchLength : Nat) (incomingDepth : Depth)
    (stack : List Cell) (prev : Run) :
    ReadyForPush incomingDepth (collapse scratchLength incomingDepth stack prev).1 := by
  induction stack generalizing prev with
  | nil => simp [collapse, ReadyForPush]
  | cons top rest ih =>
      cases rest with
      | nil => simp [collapse, ReadyForPush]
      | cons next tail =>
          simp only [collapse]
          split
          · exact ih (prev := logicalMergeRun scratchLength top.run prev)
          · right
            refine ⟨top, next, tail, rfl, ?_⟩
            exact lt_of_not_ge ‹¬ incomingDepth ≤ top.desiredDepth›

/-- Pushing the collapsed previous run restores the strict source ordering. -/
theorem push_strict (incomingDepth : Depth) (prev : Run) (stack : List Cell)
    (hstrict : StrictDepths stack) (hready : ReadyForPush incomingDepth stack) :
    StrictDepths (⟨prev, incomingDepth⟩ :: stack) := by
  cases stack with
  | nil => simp [StrictDepths]
  | cons top rest =>
      cases rest with
      | nil => simp [StrictDepths]
      | cons next tail =>
          rcases hready with hshort | ⟨top', next', tail', heq, htop⟩
          · simp at hshort
          · cases heq
            unfold StrictDepths at hstrict ⊢
            rw [activeDepths_cons_cons] at hstrict
            rw [activeDepths_cons_cons]
            apply List.Pairwise.cons
            · intro depth hmem
              have hcases : depth = top.desiredDepth ∨ depth ∈ activeDepths (next :: tail) :=
                List.mem_cons.mp hmem
              exact hcases.elim
                (fun heq => by
                  subst depth
                  exact htop)
                (fun htail => by
                  have hall := (List.pairwise_cons.mp hstrict).1
                  exact lt_trans (hall depth htail) htop)
            · exact hstrict

/-- Collapse followed by the source push is always within the fixed stack
allocation. -/
theorem collapse_push_capacity (scratchLength : Nat) (incomingDepth : Depth)
    (stack : List Cell) (prev : Run) (hstrict : StrictDepths stack) :
    (⟨(collapse scratchLength incomingDepth stack prev).2, incomingDepth⟩ ::
      (collapse scratchLength incomingDepth stack prev).1).length < 66 := by
  have hs := collapse_strict scratchLength incomingDepth stack prev hstrict
  have hr := collapse_ready scratchLength incomingDepth stack prev
  have hp := push_strict incomingDepth (collapse scratchLength incomingDepth stack prev).2
    (collapse scratchLength incomingDepth stack prev).1 hs hr
  exact strictDepths_source_capacity _ hp

/-- Scheduler state at a loop head. -/
structure State where
  stack : List Cell
  prev : Run
  scan : Nat
  deriving DecidableEq, Repr

/-- The source's run-length accounting invariant at a loop head. -/
def State.LengthInvariant (state : State) : Prop :=
  stackRunLength state.stack + state.prev.length = state.scan

/-- Combined scheduler invariant used by the normal loop step. -/
def State.Valid (state : State) : Prop :=
  StrictDepths state.stack ∧ state.LengthInvariant

/-- Source initialization before the first scheduler iteration. -/
def initialState : State :=
  ⟨[], ⟨0, true⟩, 0⟩

@[simp] theorem initialState_valid : initialState.Valid := by
  simp [initialState, State.Valid, State.LengthInvariant, StrictDepths, stackRunLength]

/-- One non-final loop iteration: collapse, push the previous run, advance by
the newly discovered run, then make that run the new `prev_run`. -/
def normalStep (scratchLength : Nat) (incomingDepth : Depth)
    (nextRun : Run) (state : State) : State :=
  let collapsed := collapse scratchLength incomingDepth state.stack state.prev
  ⟨⟨collapsed.2, incomingDepth⟩ :: collapsed.1,
    nextRun,
    state.scan + nextRun.length⟩

/-- A normal scheduler step preserves all loop-head invariants. -/
theorem normalStep_valid (scratchLength : Nat) (incomingDepth : Depth)
    (nextRun : Run) (state : State) (hvalid : state.Valid) :
    (normalStep scratchLength incomingDepth nextRun state).Valid := by
  rcases hvalid with ⟨hstrict, hlength⟩
  constructor
  · dsimp [normalStep]
    have hs := collapse_strict scratchLength incomingDepth state.stack state.prev hstrict
    have hr := collapse_ready scratchLength incomingDepth state.stack state.prev
    exact push_strict incomingDepth (collapse scratchLength incomingDepth state.stack state.prev).2
      (collapse scratchLength incomingDepth state.stack state.prev).1 hs hr
  · unfold State.LengthInvariant
    dsimp [normalStep]
    have hm := collapse_mass scratchLength incomingDepth state.stack state.prev
    unfold State.LengthInvariant at hlength
    simp only [stackRunLength_cons]
    omega

/-- The source stack write of a normal iteration is always in bounds. -/
theorem normalStep_stack_capacity (scratchLength : Nat) (incomingDepth : Depth)
    (nextRun : Run) (state : State) (hvalid : state.Valid) :
    (normalStep scratchLength incomingDepth nextRun state).stack.length < 66 := by
  exact strictDepths_source_capacity _
    (normalStep_valid scratchLength incomingDepth nextRun state hvalid).1

/-- Positive discovered runs strictly advance `scan_idx`. -/
theorem normalStep_scan_progress (scratchLength : Nat) (incomingDepth : Depth)
    (nextRun : Run) (state : State) (hnext : 0 < nextRun.length) :
    state.scan < (normalStep scratchLength incomingDepth nextRun state).scan := by
  simp [normalStep]
  omega

/-- A discovered run produced by Stage41 is positive whenever the remaining
suffix is nonempty and the stable small-sort threshold is positive. -/
def runOfCreate {T : Type u} (result : RustDriftCreateRun.Result T) : Run :=
  ⟨result.length, result.sorted⟩

@[simp] theorem runOfCreate_length {T : Type u} (result : RustDriftCreateRun.Result T) :
    (runOfCreate result).length = result.length := rfl

/-- Stage41 run construction therefore supplies the exact progress premise used
by `normalStep_scan_progress`. -/
theorem create_run_positive {T : Type u} (less : T → T → Bool)
    (smallSort : List T → List T) (minimum smallThreshold : Nat) (eager : Bool)
    (entries : List T) (hentries : 0 < entries.length) (hsmall : 0 < smallThreshold) :
    0 < (runOfCreate (RustDriftCreateRun.create less smallSort minimum smallThreshold eager entries)).length := by
  exact RustDriftCreateRun.create_length_pos less smallSort minimum smallThreshold eager entries
    hentries hsmall

/-- Root-level desired depth used by the source's final dummy iteration. -/
def rootDepth : Depth := ⟨0, by decide⟩

/-- At root depth zero, every stack with at least two cells is popped; collapse
therefore terminates with at most the sentinel cell. -/
theorem collapse_root_short (scratchLength : Nat) (stack : List Cell) (prev : Run) :
    (collapse scratchLength rootDepth stack prev).1.length ≤ 1 := by
  induction stack generalizing prev with
  | nil => simp [collapse]
  | cons top rest ih =>
      cases rest with
      | nil => simp [collapse]
      | cons next tail =>
          simp only [collapse]
          have hle : rootDepth ≤ top.desiredDepth := by
            exact Fin.zero_le _
          rw [ite_eq_left hle]
          exact ih (prev := logicalMergeRun scratchLength top.run prev)

/-- Final root collapse preserves the total run length represented at the loop
head while reducing the stack to the sentinel boundary. -/
theorem collapse_root_mass (scratchLength : Nat) (stack : List Cell) (prev : Run) :
    stackRunLength (collapse scratchLength rootDepth stack prev).1 +
        (collapse scratchLength rootDepth stack prev).2.length =
      stackRunLength stack + prev.length :=
  collapse_mass scratchLength rootDepth stack prev

/-- Finite sequence of non-final scheduler steps. -/
def runSteps (scratchLength : Nat) : List (Depth × Run) → State → State
  | [], state => state
  | (depth, nextRun) :: rest, state =>
      runSteps scratchLength rest (normalStep scratchLength depth nextRun state)

/-- Every finite sequence of scheduler steps preserves the loop-head invariant. -/
theorem runSteps_valid (scratchLength : Nat) (steps : List (Depth × Run))
    (state : State) (hvalid : state.Valid) :
    (runSteps scratchLength steps state).Valid := by
  induction steps generalizing state with
  | nil => simpa [runSteps] using hvalid
  | cons step rest ih =>
      rcases step with ⟨depth, nextRun⟩
      apply ih
      exact normalStep_valid scratchLength depth nextRun state hvalid

/-- Consequently every finite source schedule remains within the 66-cell
allocation at its next loop head. -/
theorem runSteps_capacity (scratchLength : Nat) (steps : List (Depth × Run))
    (state : State) (hvalid : state.Valid) :
    (runSteps scratchLength steps state).stack.length < 66 :=
  strictDepths_source_capacity _ (runSteps_valid scratchLength steps state hvalid).1

end RegexRel.RustDriftScheduler
