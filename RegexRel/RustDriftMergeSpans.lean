module

public import RegexRel.RustDriftDiscovery

@[expose] public section

/-!
# Exact source intervals in the driftsort pop loop

Each popped neighbor and previous run are the adjacent suffix of the scanned
prefix. The subtraction used for the Rust unchecked merge slice is therefore
in bounds, and the slice contains precisely those two represented sources.
-/

namespace RegexRel.RustDriftMergeSpans

open RustDriftDriver RustDriftDiscovery RustDriftOuter

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

theorem LoopHead_prefix {key : T → K} {entries remaining : List T} {scratchLength : Nat}
    {state : TreeState T} (head : LoopHead key entries scratchLength state remaining) :
    state.source = entries.take state.scan := by
  rw [← source_length_eq_scan scratchLength state head.valid, ← head.partition]
  exact List.take_left.symm

/-- The subtraction used for the left merge-depth coordinate reads exactly
the previous run's source span. -/
theorem previous_run_span {key : T → K} {entries remaining : List T} {scratchLength : Nat}
    {state : TreeState T} (head : LoopHead key entries scratchLength state remaining) :
    (MergeTree.descriptor scratchLength state.prev).length ≤ state.scan ∧
      (entries.take state.scan).drop (splitLeft scratchLength state) = state.prev.source := by
  have hmass : (stackSource state.stack).length + state.prev.source.length = state.scan := by
    simpa only [TreeState.source, List.length_append] using
      source_length_eq_scan scratchLength state head.valid
  have hoffset : splitLeft scratchLength state = (stackSource state.stack).length := by
    unfold splitLeft
    rw [treeDescriptor_length]
    omega
  constructor
  · rw [treeDescriptor_length]
    omega
  · rw [hoffset, ← LoopHead_prefix head]
    exact List.drop_left

structure MergeSpan (entries : List T) (scan : Nat) (left right : MergeTree T) : Prop where
  noUnderflow : left.source.length + right.source.length ≤ scan
  withinInput : scan ≤ entries.length
  source : (entries.take scan).drop (scan - (left.source.length + right.source.length)) =
    left.source ++ right.source

private theorem mergeSpan_of_prefix (entries older : List T) (scan : Nat) (left right : MergeTree T)
    (hwithin : scan ≤ entries.length)
    (hprefix : older ++ left.source ++ right.source = entries.take scan) :
    MergeSpan entries scan left right := by
  have hmass := congrArg List.length hprefix
  rw [List.length_take_of_le hwithin] at hmass
  simp only [List.length_append] at hmass
  have hoffset : scan - (left.source.length + right.source.length) = older.length := by omega
  refine ⟨by omega, hwithin, ?_⟩
  rw [hoffset, ← hprefix, List.append_assoc]
  exact List.drop_left

/-- Slice requirement for each actually selected pop. Its branch and next
merge tree are exactly the ones used by `collapseTrees`. -/
def PopsSafe (entries : List T) (scan : Nat) (incoming : RustDriftScheduler.Depth) :
    List (TreeCell T) → MergeTree T → Prop
  | [], _ => True
  | [_], _ => True
  | top :: next :: rest, prev =>
      if incoming ≤ top.desiredDepth then
        MergeSpan entries scan top.tree prev ∧
          PopsSafe entries scan incoming (next :: rest) (.node top.tree prev)
      else True

theorem popsSafe_of_prefix (entries : List T) (scan : Nat) (incoming : RustDriftScheduler.Depth)
    (stack : List (TreeCell T)) (prev : MergeTree T)
    (hwithin : scan ≤ entries.length)
    (hprefix : stackSource stack ++ prev.source = entries.take scan) :
    PopsSafe entries scan incoming stack prev := by
  induction stack generalizing prev with
  | nil => trivial
  | cons top tail ih =>
      cases tail with
      | nil => trivial
      | cons next rest =>
          by_cases hpop : incoming ≤ top.desiredDepth
          · rw [PopsSafe, ite_eq_left hpop]
            constructor
            · exact mergeSpan_of_prefix entries (stackSource (next :: rest)) scan top.tree prev hwithin
                (by simpa only [stackSource_cons] using hprefix)
            · exact ih (.node top.tree prev) (by
                simpa only [MergeTree.source, stackSource_cons, List.append_assoc] using hprefix)
          · simp [PopsSafe, hpop]

/-- Every intermediate pop in either a normal or root collapse has a valid
source interval under the exact discovery invariant. -/
theorem popsSafe_at_loop_head {key : T → K} {entries remaining : List T} {scratchLength : Nat}
    {state : TreeState T} (head : LoopHead key entries scratchLength state remaining)
    (incoming : RustDriftScheduler.Depth) :
    PopsSafe entries state.scan incoming state.stack state.prev := by
  have hmass := head.scan_add_remaining
  exact popsSafe_of_prefix entries state.scan incoming state.stack state.prev
    (by omega) (LoopHead_prefix head)

end RegexRel.RustDriftMergeSpans
