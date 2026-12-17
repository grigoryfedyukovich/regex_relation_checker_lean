module

public import RegexRel.RustDriftParallelOps

@[expose] public section

/-!
# Collapse decisions computed from the separate run/depth arrays

The executable loop in this module receives only numeric state: the two
arrays, their active count, the previous run descriptor, the incoming depth,
and scratch capacity. It reads the current top pair and decides whether to
pop from that depth. Neither a semantic stack nor a discovery trace supplies
the decisions. The semantic stack occurs only in the correspondence proofs.

Popping retains the arrays and decreases the active count, so stale cells
remain outside the active prefix. A checked final push requires a destination
in both arrays. Under the existing initialization invariant, the independent
loop returns exactly the accepted tree collapse's surviving count and merged
descriptor, and its push initializes the same logical stack.

This is a descriptor/control refinement. Run discovery, incoming-depth
calculation, element transfers, raw pointers, and unwinding remain separate.
The paired read obtains the run even when the depth comparison stops the
loop; agreement concerns initialized-array decisions and results, not the
source's exact depth-first raw read trace or malformed-storage behavior.
Counts zero and one perform no reads, so success alone is not a certificate
that a supplied active prefix is initialized. Preservation theorems use
`ParallelInitialized` explicitly.
-/

namespace RegexRel.RustDriftParallelCollapse

open RustDriftDriver RustDriftOuter RustDriftParallelStack
open RustDriftRoot RustDriftDiscovery RustDriftStackAccess
open RustDriftParallelOps (Arrays)

universe u
variable {T : Type u}

/-- Independently execute the pop loop. Counts zero and one perform no read;
a one-cell prefix retains its bottom cell. Every further iteration reads the actual top pair;
an absent run or depth rejects the operation. -/
def collapse (scratch : Nat) (incoming : RustDriftScheduler.Depth)
    (arrays : Arrays) : Nat → RustDriftScheduler.Run →
      Option (Nat × RustDriftScheduler.Run)
  | 0, prev => some (0, prev)
  | 1, prev => some (1, prev)
  | Nat.succ (Nat.succ active), prev =>
      match RustDriftParallelOps.read arrays (active + 1) with
      | none => none
      | some (run, depth) =>
          if incoming ≤ depth then
            collapse scratch incoming arrays (Nat.succ active)
              (RustDriftScheduler.logicalMergeRun scratch run prev)
          else
            some (active + 2, prev)

@[simp] theorem collapse_zero (scratch : Nat) (incoming : RustDriftScheduler.Depth)
    (arrays : Arrays) (prev : RustDriftScheduler.Run) :
    collapse scratch incoming arrays 0 prev = some (0, prev) := rfl

@[simp] theorem collapse_one (scratch : Nat) (incoming : RustDriftScheduler.Depth)
    (arrays : Arrays) (prev : RustDriftScheduler.Run) :
    collapse scratch incoming arrays 1 prev = some (1, prev) := rfl

/-- Missing paired storage is rejected before a depth comparison or merge. -/
theorem collapse_missing (scratch : Nat) (incoming : RustDriftScheduler.Depth)
    (arrays : Arrays) (active : Nat) (prev : RustDriftScheduler.Run)
    (missing : RustDriftParallelOps.read arrays (active + 1) = none) :
    collapse scratch incoming arrays (active + 2) prev = none := by
  simp only [collapse, missing]

/-- The stop decision comes from the depth read at the current numeric top. -/
theorem collapse_stop (scratch : Nat) (incoming : RustDriftScheduler.Depth)
    (arrays : Arrays) (active : Nat) (prev run : RustDriftScheduler.Run)
    (depth : RustDriftScheduler.Depth)
    (observed : RustDriftParallelOps.read arrays (active + 1) = some (run, depth))
    (stop : ¬ incoming ≤ depth) :
    collapse scratch incoming arrays (active + 2) prev = some (active + 2, prev) := by
  simp only [collapse, observed, if_neg stop]

/-- A pop consumes the descriptor read from the same physical top cell and
strictly decreases the numeric active count. -/
theorem collapse_pop (scratch : Nat) (incoming : RustDriftScheduler.Depth)
    (arrays : Arrays) (active : Nat) (prev run : RustDriftScheduler.Run)
    (depth : RustDriftScheduler.Depth)
    (observed : RustDriftParallelOps.read arrays (active + 1) = some (run, depth))
    (pop : incoming ≤ depth) :
    collapse scratch incoming arrays (active + 2) prev =
      collapse scratch incoming arrays (active + 1)
        (RustDriftScheduler.logicalMergeRun scratch run prev) := by
  simp only [collapse, observed, if_pos pop]

/-- Every successful numeric execution returns no more active cells than it
received, even for arrays not covered by a semantic initialization invariant. -/
theorem collapse_count_le (scratch : Nat) (incoming : RustDriftScheduler.Depth)
    (arrays : Arrays) (active : Nat) (prev : RustDriftScheduler.Run)
    (surviving : Nat) (merged : RustDriftScheduler.Run)
    (finished : collapse scratch incoming arrays active prev = some (surviving, merged)) :
    surviving ≤ active := by
  induction active using Nat.strong_induction_on generalizing prev surviving merged with
  | ind active ih =>
      cases active with
      | zero =>
          have count := congrArg Prod.fst (Option.some.inj finished)
          change 0 = surviving at count
          omega
      | succ active =>
          cases active with
          | zero =>
              have count := congrArg Prod.fst (Option.some.inj finished)
              change 1 = surviving at count
              omega
          | succ active =>
              cases observed : RustDriftParallelOps.read arrays (active + 1) with
              | none =>
                  rw [collapse_missing scratch incoming arrays active prev observed] at finished
                  cases finished
              | some pair =>
                  rcases pair with ⟨run, depth⟩
                  by_cases pop : incoming ≤ depth
                  · rw [collapse_pop scratch incoming arrays active prev run depth observed pop] at finished
                    have lower := ih (active + 1) (by omega)
                      (RustDriftScheduler.logicalMergeRun scratch run prev) surviving merged finished
                    omega
                  · rw [collapse_stop scratch incoming arrays active prev run depth observed pop] at finished
                    have count := congrArg Prod.fst (Option.some.inj finished)
                    change active + 2 = surviving at count
                    omega

/-- An initialized semantic top supplies exactly the independently observed
run descriptor and depth; no comparison result is supplied by this lemma. -/
theorem read_top {scratch : Nat} {arrays : Arrays}
    {top : TreeCell T} {rest : List (TreeCell T)}
    (initialized : ParallelInitialized scratch arrays.1 arrays.2 (top :: rest)) :
    RustDriftParallelOps.read arrays rest.length =
      some (MergeTree.descriptor scratch top.tree, top.desiredDepth) := by
  have observed := RustDriftParallelOps.top_slots initialized
  simp only [RustDriftParallelOps.read, observed.1, observed.2]

/-- The independent array loop computes the same survivor count and merged
descriptor as the accepted semantic collapse. -/
theorem collapse_eq_trees (scratch : Nat) (incoming : RustDriftScheduler.Depth)
    (arrays : Arrays) (stack : List (TreeCell T)) (prev : MergeTree T)
    (initialized : ParallelInitialized scratch arrays.1 arrays.2 stack) :
    collapse scratch incoming arrays stack.length (MergeTree.descriptor scratch prev) =
      some ((collapseTrees scratch incoming stack prev).1.length,
        MergeTree.descriptor scratch (collapseTrees scratch incoming stack prev).2) := by
  induction stack generalizing prev with
  | nil => rfl
  | cons top rest ih =>
      cases rest with
      | nil => rfl
      | cons next tail =>
          have observed : RustDriftParallelOps.read arrays (tail.length + 1) =
              some (MergeTree.descriptor scratch top.tree, top.desiredDepth) :=
            read_top initialized
          change collapse scratch incoming arrays (tail.length + 2)
              (MergeTree.descriptor scratch prev) = _
          by_cases pop : incoming ≤ top.desiredDepth
          · rw [collapse_pop scratch incoming arrays tail.length
              (MergeTree.descriptor scratch prev) (MergeTree.descriptor scratch top.tree)
              top.desiredDepth observed pop]
            have lower := ih (.node top.tree prev)
              (RustDriftParallelOps.pop_preserves initialized)
            have collapsed :
                collapseTrees scratch incoming (top :: next :: tail) prev =
                  collapseTrees scratch incoming (next :: tail) (.node top.tree prev) := by
              change (if incoming ≤ top.desiredDepth then
                collapseTrees scratch incoming (next :: tail) (.node top.tree prev)
                else (top :: next :: tail, prev)) = _
              exact if_pos pop
            rw [collapsed]
            exact lower
          · rw [collapse_stop scratch incoming arrays tail.length
              (MergeTree.descriptor scratch prev) (MergeTree.descriptor scratch top.tree)
              top.desiredDepth observed pop]
            simp only [collapseTrees, if_neg pop, List.length_cons]

/-- The arrays continue to represent the surviving active prefix; popped
cells are left untouched and can retain stale values. -/
theorem collapse_initialized (scratch : Nat) (incoming : RustDriftScheduler.Depth)
    (arrays : Arrays) (stack : List (TreeCell T)) (prev : MergeTree T)
    (initialized : ParallelInitialized scratch arrays.1 arrays.2 stack) :
    ParallelInitialized scratch arrays.1 arrays.2
      (collapseTrees scratch incoming stack prev).1 := by
  induction stack generalizing prev with
  | nil => exact initialized
  | cons top rest ih =>
      cases rest with
      | nil => exact initialized
      | cons next tail =>
          have lower := ih (.node top.tree prev)
            (RustDriftParallelOps.pop_preserves initialized)
          by_cases pop : incoming ≤ top.desiredDepth
          · simpa only [collapseTrees, if_pos pop] using lower
          · simpa only [collapseTrees, if_neg pop] using initialized

/-- The survivor bound follows from the actual successful numeric execution. -/
theorem collapse_stack_length_le (scratch : Nat) (incoming : RustDriftScheduler.Depth)
    (arrays : Arrays) (stack : List (TreeCell T)) (prev : MergeTree T)
    (initialized : ParallelInitialized scratch arrays.1 arrays.2 stack) :
    (collapseTrees scratch incoming stack prev).1.length ≤ stack.length := by
  exact collapse_count_le scratch incoming arrays stack.length
    (MergeTree.descriptor scratch prev) _ _
    (collapse_eq_trees scratch incoming arrays stack prev initialized)

/-- Collapse using array observations, then guard the destination in both
arrays before writing the merged descriptor and incoming depth. -/
def collapseAndPush (scratch : Nat) (incoming : RustDriftScheduler.Depth)
    (arrays : Arrays) (active : Nat) (prev : RustDriftScheduler.Run) :
    Option (Arrays × Nat) :=
  match collapse scratch incoming arrays active prev with
  | none => none
  | some (surviving, merged) =>
      if surviving < arrays.1.length ∧ surviving < arrays.2.length then
        some (RustDriftParallelOps.write arrays surviving merged incoming, surviving + 1)
      else none

theorem collapseAndPush_of_collapse (scratch : Nat) (incoming : RustDriftScheduler.Depth)
    (arrays : Arrays) (active : Nat) (prev : RustDriftScheduler.Run)
    (surviving : Nat) (merged : RustDriftScheduler.Run)
    (finished : collapse scratch incoming arrays active prev = some (surviving, merged))
    (runBound : surviving < arrays.1.length) (depthBound : surviving < arrays.2.length) :
    collapseAndPush scratch incoming arrays active prev =
      some (RustDriftParallelOps.write arrays surviving merged incoming, surviving + 1) := by
  simp only [collapseAndPush, finished, if_pos (And.intro runBound depthBound)]

theorem collapseAndPush_missing (scratch : Nat) (incoming : RustDriftScheduler.Depth)
    (arrays : Arrays) (active : Nat) (prev : RustDriftScheduler.Run)
    (failed : collapse scratch incoming arrays active prev = none) :
    collapseAndPush scratch incoming arrays active prev = none := by
  simp only [collapseAndPush, failed]

/-- A missing destination in either array rejects the push. -/
theorem collapseAndPush_out_of_bounds (scratch : Nat) (incoming : RustDriftScheduler.Depth)
    (arrays : Arrays) (active : Nat) (prev : RustDriftScheduler.Run)
    (surviving : Nat) (merged : RustDriftScheduler.Run)
    (finished : collapse scratch incoming arrays active prev = some (surviving, merged))
    (outside : ¬ (surviving < arrays.1.length ∧ surviving < arrays.2.length)) :
    collapseAndPush scratch incoming arrays active prev = none := by
  simp only [collapseAndPush, finished, if_neg outside]

/-- The checked independent loop and push agree with the accepted push after
semantic collapse. Capacity premises admit the checked destination. -/
theorem collapseAndPush_eq_trees (scratch : Nat) (incoming : RustDriftScheduler.Depth)
    (arrays : Arrays) (stack : List (TreeCell T)) (prev : MergeTree T)
    (initialized : ParallelInitialized scratch arrays.1 arrays.2 stack)
    (room : (collapseTrees scratch incoming stack prev).1.length < 66) :
    let collapsed := collapseTrees scratch incoming stack prev
    collapseAndPush scratch incoming arrays stack.length (MergeTree.descriptor scratch prev) =
      some (RustDriftParallelOps.push scratch arrays collapsed incoming, collapsed.1.length + 1) := by
  dsimp only
  have runBound : (collapseTrees scratch incoming stack prev).1.length < arrays.1.length := by
    simpa only [initialized.runCapacity] using room
  have depthBound : (collapseTrees scratch incoming stack prev).1.length < arrays.2.length := by
    simpa only [initialized.depthCapacity] using room
  exact collapseAndPush_of_collapse scratch incoming arrays stack.length
    (MergeTree.descriptor scratch prev)
    (collapseTrees scratch incoming stack prev).1.length
    (MergeTree.descriptor scratch (collapseTrees scratch incoming stack prev).2)
    (collapse_eq_trees scratch incoming arrays stack prev initialized) runBound depthBound

/-- A successful initialized collapse-and-push preserves the exact logical
stack, both capacities, the new top read, and every other physical cell. -/
theorem collapseAndPush_contract (scratch : Nat) (incoming : RustDriftScheduler.Depth)
    (arrays : Arrays) (stack : List (TreeCell T)) (prev : MergeTree T)
    (initialized : ParallelInitialized scratch arrays.1 arrays.2 stack)
    (room : (collapseTrees scratch incoming stack prev).1.length < 66) :
    let collapsed := collapseTrees scratch incoming stack prev
    ∃ updated,
      collapseAndPush scratch incoming arrays stack.length (MergeTree.descriptor scratch prev) =
          some (updated, collapsed.1.length + 1) ∧
        ParallelInitialized scratch updated.1 updated.2
          (⟨collapsed.2, incoming⟩ :: collapsed.1) ∧
        updated.1.length = 66 ∧ updated.2.length = 66 ∧
        RustDriftParallelOps.read updated collapsed.1.length =
          some (MergeTree.descriptor scratch collapsed.2, incoming) ∧
        (∀ query, query ≠ collapsed.1.length →
          updated.1[query]? = arrays.1[query]? ∧ updated.2[query]? = arrays.2[query]?) := by
  dsimp only
  let collapsed := collapseTrees scratch incoming stack prev
  let updated := RustDriftParallelOps.push scratch arrays collapsed incoming
  have survived := collapse_initialized scratch incoming arrays stack prev initialized
  have represented := RustDriftParallelOps.push_preserves collapsed incoming survived room
  have runBound : collapsed.1.length < arrays.1.length := by
    simpa only [initialized.runCapacity] using room
  have depthBound : collapsed.1.length < arrays.2.length := by
    simpa only [initialized.depthCapacity] using room
  refine ⟨updated, collapseAndPush_eq_trees scratch incoming arrays stack prev initialized room,
    represented, represented.runCapacity, represented.depthCapacity, ?_, ?_⟩
  · exact RustDriftParallelOps.read_write arrays collapsed.1.length
      (MergeTree.descriptor scratch collapsed.2) incoming runBound depthBound
  · intro query other
    exact RustDriftParallelOps.write_frames arrays collapsed.1.length
      (MergeTree.descriptor scratch collapsed.2) incoming query other

/-- Ordinary valid scheduler states supply the checked push capacity without
an extra room hypothesis. -/
theorem ordinary_state (scratch : Nat) (incoming : RustDriftScheduler.Depth)
    (arrays : Arrays) (state : TreeState T) (valid : state.Valid scratch)
    (initialized : ParallelInitialized scratch arrays.1 arrays.2 state.stack) :
    let collapsed := collapseTrees scratch incoming state.stack state.prev
    collapseAndPush scratch incoming arrays state.stack.length
        (MergeTree.descriptor scratch state.prev) =
      some (RustDriftParallelOps.push scratch arrays collapsed incoming, collapsed.1.length + 1) := by
  have room : (collapseTrees scratch incoming state.stack state.prev).1.length < 66 :=
    Nat.lt_of_le_of_lt
      (collapse_stack_length_le scratch incoming arrays state.stack state.prev initialized)
      (stack_capacity scratch state valid)
  exact collapseAndPush_eq_trees scratch incoming arrays state.stack state.prev initialized room

/-- At final depth the independently computed survivor count is one, so the
checked push writes the final root descriptor and depth at source slot one. -/
theorem final_root (scratch : Nat) (arrays : Arrays) (state : TreeState T)
    (sentinel : HasSentinel state)
    (initialized : ParallelInitialized scratch arrays.1 arrays.2 state.stack) :
    collapseAndPush scratch RustDriftScheduler.rootDepth arrays state.stack.length
        (MergeTree.descriptor scratch state.prev) =
      some (RustDriftParallelOps.write arrays 1
        (MergeTree.descriptor scratch (finalTree scratch state)) RustDriftScheduler.rootDepth, 2) := by
  have count := (final_push_index scratch state sentinel).1
  have room : (collapseTrees scratch RustDriftScheduler.rootDepth state.stack state.prev).1.length < 66 := by
    rw [count]
    omega
  have result := collapseAndPush_eq_trees scratch RustDriftScheduler.rootDepth arrays
    state.stack state.prev initialized room
  simpa only [RustDriftParallelOps.push, count, finalTree] using result

/-- The independent final root write represents the same final stack, while
retaining both fixed capacities through the initialization invariant. -/
theorem final_root_initialized (scratch : Nat) (arrays : Arrays) (state : TreeState T)
    (sentinel : HasSentinel state)
    (initialized : ParallelInitialized scratch arrays.1 arrays.2 state.stack) :
    let updated := RustDriftParallelOps.write arrays 1
      (MergeTree.descriptor scratch (finalTree scratch state)) RustDriftScheduler.rootDepth
    ParallelInitialized scratch updated.1 updated.2 (finalStack scratch state) := by
  dsimp only
  have count := (final_push_index scratch state sentinel).1
  have room : (collapseTrees scratch RustDriftScheduler.rootDepth state.stack state.prev).1.length < 66 := by
    rw [count]
    omega
  have survived := collapse_initialized scratch RustDriftScheduler.rootDepth arrays
    state.stack state.prev initialized
  have represented := RustDriftParallelOps.push_preserves
    (collapseTrees scratch RustDriftScheduler.rootDepth state.stack state.prev)
    RustDriftScheduler.rootDepth survived room
  simpa only [RustDriftParallelOps.push, count, finalStack, finalTree] using represented

end RegexRel.RustDriftParallelCollapse
