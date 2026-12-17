module

public import RegexRel.RustDriftStackAccess

@[expose] public section

/-!
# Current slice contents during driftsort collapse

The stack and previous run carry both an immutable original interval
and its currently materialized value list. Each selected merge reads and
replaces exactly the current value window ending at the scan index.
-/

namespace RegexRel.RustDriftMutableSlice

open RustDriftDriver RustDriftDiscovery RustDriftRoot RustDriftOuter RustDriftMergeSpans

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

def treeOutput (key : T → K) (scratchLength : Nat) (tree : MergeTree T) : List T :=
  (tree.eval key scratchLength).output

def stackOutput (key : T → K) (scratchLength : Nat) : List (TreeCell T) → List T
  | [] => []
  | head :: rest => stackOutput key scratchLength rest ++ treeOutput key scratchLength head.tree

theorem treeOutput_length (key : T → K) (scratchLength : Nat) (tree : MergeTree T)
    (valid : tree.LeavesValid key) (size : tree.source.length ≤ 2 * scratchLength) :
    (treeOutput key scratchLength tree).length = tree.source.length := by
  have h := (tree.eval_valid key scratchLength valid
    (workspace_of_length key scratchLength tree valid size)).length_eq
  simpa [treeOutput, MergeTree.eval_source] using h

theorem stackOutput_length (key : T → K) (scratchLength : Nat) (stack : List (TreeCell T))
    (valid : ∀ cell ∈ stack, cell.tree.LeavesValid key)
    (size : (stackSource stack).length ≤ 2 * scratchLength) :
    (stackOutput key scratchLength stack).length = (stackSource stack).length := by
  induction stack with
  | nil => rfl
  | cons head rest ih =>
      simp only [stackSource_cons, List.length_append] at size ⊢
      rw [stackOutput, List.length_append,
        treeOutput_length key scratchLength head.tree (valid head (List.mem_cons_self ..)) (by omega),
        ih (fun cell member => valid cell (List.mem_cons_of_mem _ member)) (by omega)]

def currentSlice (key : T → K) (scratchLength : Nat) (stack : List (TreeCell T))
    (prev : MergeTree T) (untouched : List T) : List T :=
  stackOutput key scratchLength stack ++ treeOutput key scratchLength prev ++ untouched

def window (values : List T) (start width : Nat) : List T :=
  (values.drop start).take width

def replaceWindow (values : List T) (start finish : Nat) (replacement : List T) : List T :=
  values.take start ++ replacement ++ values.drop finish

structure ExactPop (key : T → K) (scratchLength scan : Nat) (untouched : List T)
    (stack : List (TreeCell T)) (left right : MergeTree T) : Prop where
  reads :
    window (stackOutput key scratchLength stack ++ treeOutput key scratchLength left ++
      treeOutput key scratchLength right ++ untouched)
      (scan - (left.source.length + right.source.length)) (left.source.length + right.source.length) =
        treeOutput key scratchLength left ++ treeOutput key scratchLength right
  writes :
    replaceWindow (stackOutput key scratchLength stack ++ treeOutput key scratchLength left ++
      treeOutput key scratchLength right ++ untouched)
      (scan - (left.source.length + right.source.length)) scan
      (treeOutput key scratchLength (.node left right)) =
        currentSlice key scratchLength stack (.node left right) untouched

theorem exactPop_of_lengths (key : T → K) (scratchLength scan : Nat) (untouched : List T)
    (stack : List (TreeCell T)) (left right : MergeTree T)
    (hprefix : (stackOutput key scratchLength stack).length + left.source.length +
      right.source.length = scan)
    (hleft : (treeOutput key scratchLength left).length = left.source.length)
    (hright : (treeOutput key scratchLength right).length = right.source.length) :
    ExactPop key scratchLength scan untouched stack left right := by
  let earlier := stackOutput key scratchLength stack
  let pair := treeOutput key scratchLength left ++ treeOutput key scratchLength right
  have hstart : scan - (left.source.length + right.source.length) = earlier.length := by
    change earlier.length + left.source.length + right.source.length = scan at hprefix
    omega
  have hwidth : left.source.length + right.source.length = pair.length := by
    simp [pair, hleft, hright]
  have hend : scan = (earlier ++ pair).length := by
    simp only [List.length_append, ← hwidth]
    change earlier.length + left.source.length + right.source.length = scan at hprefix
    omega
  have hinput : stackOutput key scratchLength stack ++ treeOutput key scratchLength left ++
      treeOutput key scratchLength right ++ untouched = (earlier ++ pair) ++ untouched := by
    simp only [earlier, pair, List.append_assoc]
  constructor
  · rw [hinput, hstart, hwidth]
    unfold window
    rw [List.append_assoc, List.drop_left, List.take_left]
  · rw [hinput, hstart, hend]
    unfold replaceWindow
    have leading : ((earlier ++ pair) ++ untouched).take earlier.length = earlier := by
      rw [List.append_assoc, List.take_left]
    rw [List.drop_left, leading] <;> rfl

/-- The exact branch recursion of the source's collapse. Each actual merge
sees the current values of both adjacent runs and leaves the exterior framed. -/
def CollapseWindows (key : T → K) (scratchLength scan : Nat) (untouched : List T)
    (incoming : RustDriftScheduler.Depth) : List (TreeCell T) → MergeTree T → Prop
  | [], _ => True
  | [_], _ => True
  | top :: next :: rest, prev =>
      if incoming ≤ top.desiredDepth then
        ExactPop key scratchLength scan untouched (next :: rest) top.tree prev ∧
          CollapseWindows key scratchLength scan untouched incoming (next :: rest) (.node top.tree prev)
      else True

theorem collapseWindows_of_mass (key : T → K) (scratchLength scan : Nat) (untouched : List T)
    (incoming : RustDriftScheduler.Depth) (stack : List (TreeCell T)) (prev : MergeTree T)
    (valid : ForestValid key stack prev)
    (mass : (stackSource stack).length + prev.source.length = scan)
    (workspace : scan ≤ 2 * scratchLength) :
    CollapseWindows key scratchLength scan untouched incoming stack prev := by
  induction stack generalizing prev with
  | nil => trivial
  | cons top tail ih =>
      cases tail with
      | nil => trivial
      | cons next rest =>
          by_cases hpop : incoming ≤ top.desiredDepth
          · rw [CollapseWindows, ite_eq_left hpop]
            have htail := fun cell member => valid.1 cell (List.mem_cons_of_mem top member)
            have htop := valid.1 top (List.mem_cons_self ..)
            rw [stackSource_cons, List.length_append] at mass
            constructor
            · exact exactPop_of_lengths key scratchLength scan untouched (next :: rest) top.tree prev
                (by rw [stackOutput_length key scratchLength _ htail (by omega)]; exact mass)
                (treeOutput_length key scratchLength top.tree htop (by omega))
                (treeOutput_length key scratchLength prev valid.2 (by omega))
            · exact ih (.node top.tree prev) ⟨htail, htop, valid.2⟩
                (by simp only [MergeTree.source, List.length_append]; omega)
          · simp [CollapseWindows, hpop]

/-- The full-input ceiling-half bound suffices for the current value window
at every pop of the exact suffix-discovery loop. -/
theorem loop_head_collapse_windows {key : T → K} {entries remaining : List T}
    {scratchLength : Nat} {state : TreeState T}
    (head : LoopHead key entries scratchLength state remaining)
    (workspace : entries.length - entries.length / 2 ≤ scratchLength)
    (incoming : RustDriftScheduler.Depth) :
    CollapseWindows key scratchLength state.scan remaining incoming state.stack state.prev := by
  have hlen := source_length_eq_scan scratchLength state head.valid
  have hpart := head.scan_add_remaining
  exact collapseWindows_of_mass key scratchLength state.scan remaining incoming state.stack state.prev
    head.leaves (by simpa only [TreeState.source, List.length_append] using hlen) (by omega)

end RegexRel.RustDriftMutableSlice
