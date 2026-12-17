module

public import RegexRel.RustDriftMergeSpans

@[expose] public section

/-!
# Initialized run/depth cells in the fixed driftsort stack

The source arrays store cells in bottom-to-top order. The tree scheduler
stores them in reverse. This model proves initialization of every cell read
by the collapse loop and capacity of both ordinary and final pushes.
-/

namespace RegexRel.RustDriftStackAccess

open RustDriftDriver RustDriftDiscovery RustDriftRoot RustDriftOuter

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

/-- The defined prefix of a physical pair of 66-entry arrays. -/
def readCell (stack : List (TreeCell T)) (index : Nat) : Option (TreeCell T) :=
  if index < 66 then stack.reverse[index]? else none

theorem stack_capacity (scratchLength : Nat) (state : TreeState T)
    (valid : state.Valid scratchLength) : state.stack.length < 66 := by
  have h := RustDriftScheduler.strictDepths_source_capacity _ valid.1
  simpa only [TreeState.descriptor, List.length_map] using h

theorem read_top (top : TreeCell T) (rest : List (TreeCell T))
    (capacity : (top :: rest).length < 66) :
    readCell (top :: rest) ((top :: rest).length - 1) = some top := by
  have hindex : rest.length < 66 := by
    simp only [List.length_cons] at capacity
    omega
  have hslot : (top :: rest).length - 1 = rest.length := by simp
  rw [hslot, readCell, ite_eq_left hindex, List.reverse_cons]
  rw [List.getElem?_append_right (by simp only [List.length_reverse, Nat.le_refl])]
  simp

/-- The top-depth lookup is safe even if it causes the loop to stop. When
it selects a pop, reading the descriptor of the same cell is safe as well. -/
def CollapseReads (incoming : RustDriftScheduler.Depth) : List (TreeCell T) → Prop
  | [] | [_] => True
  | top :: next :: rest =>
      readCell (top :: next :: rest) ((top :: next :: rest).length - 1) = some top ∧
        (incoming ≤ top.desiredDepth → CollapseReads incoming (next :: rest))

theorem collapse_reads_of_capacity (incoming : RustDriftScheduler.Depth)
    (stack : List (TreeCell T)) (capacity : stack.length < 66) :
    CollapseReads incoming stack := by
  induction stack with
  | nil => trivial
  | cons top tail ih =>
      cases tail with
      | nil => trivial
      | cons next rest =>
          refine ⟨read_top top (next :: rest) capacity, fun _ => ih ?_⟩
          simp only [List.length_cons] at capacity ⊢
          omega

theorem loop_head_collapse_reads {key : T → K} {entries remaining : List T}
    {scratchLength : Nat} {state : TreeState T}
    (head : LoopHead key entries scratchLength state remaining)
    (incoming : RustDriftScheduler.Depth) :
    CollapseReads incoming state.stack :=
  collapse_reads_of_capacity incoming _ (stack_capacity scratchLength state head.valid)

/-- The exact ordinary source push writes at the number of surviving cells. -/
theorem normal_push_index (scratchLength : Nat) (incoming : RustDriftScheduler.Depth)
    (nextTree : MergeTree T) (state : TreeState T) (valid : state.Valid scratchLength) :
    (collapseTrees scratchLength incoming state.stack state.prev).1.length < 66 := by
  have h := stack_capacity scratchLength _ (normalTreeStep_valid scratchLength incoming nextTree state valid)
  change (⟨(collapseTrees scratchLength incoming state.stack state.prev).2, incoming⟩ ::
    (collapseTrees scratchLength incoming state.stack state.prev).1).length < 66 at h
  simp only [List.length_cons] at h
  omega

/-- Root collapse retains just the sentinel, so the final push writes slot 1. -/
theorem final_push_index (scratchLength : Nat) (state : TreeState T)
    (sentinel : HasSentinel state) :
    (collapseTrees scratchLength RustDriftScheduler.rootDepth state.stack state.prev).1.length = 1 ∧
      (finalStack scratchLength state).length = 2 := by
  obtain ⟨rest, depth, hbottom⟩ := sentinel
  have hcollapse : (collapseTrees scratchLength RustDriftScheduler.rootDepth state.stack state.prev).1 =
      [⟨dummyTree, depth⟩] := by
    rw [hbottom, collapseTrees_root_bottom]
  constructor
  · simp [hcollapse]
  · simp [finalStack_of_sentinel scratchLength state rest depth hbottom]

end RegexRel.RustDriftStackAccess
