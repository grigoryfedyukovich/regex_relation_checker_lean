module

public import RegexRel.RustDriftScheduler
public import RegexRel.RustLogicalMergeCorrect
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
# Outer driftsort semantic composition

This module lifts the descriptor scheduler from Stage51 to the actual list
segments manipulated by Rust 1.99.1 driftsort.  A semantic segment records the
source slice represented by a logical run, its current list contents, and the
source sorted flag.  Stage41 run construction supplies valid leaves, Stage44
logical merge combines adjacent leaves, and Stage50 supplies every conditional
quicksort call plus the final unsorted-run quicksort.

The powersort merge order is represented by an adjacent binary merge tree.  The
correctness result is deliberately schedule independent: every tree whose
leaves satisfy the run-construction contract and whose physical merge nodes
have the documented shorter-side scratch space evaluates to a stable sorted
permutation of the leaf sources.  Stage51 establishes that the actual source
scheduler performs exactly such adjacent merges and that its fixed descriptor
stack is safe.
-/

namespace RegexRel.RustDriftOuter

universe u v

variable {T : Type u} {K : Type v} [LinearOrder K]

open RegexRel.RustStableSmallSort

/-- Actual list segment represented by one source logical-run descriptor. -/
structure Segment (T : Type u) where
  source : List T
  output : List T
  sorted : Bool

/-- Projection to the descriptor consumed by the Stage51 scheduler.  Source
length is used because a valid segment proves current output length equality. -/
def Segment.descriptor (segment : Segment T) : RustDriftScheduler.Run :=
  ⟨segment.source.length, segment.sorted⟩

/-- The semantic invariant carried by every concrete logical run. -/
structure SegmentValid (key : T → K) (segment : Segment T) : Prop where
  perm : segment.output.Perm segment.source
  sorted : segment.sorted = true →
    segment.output.Pairwise (fun a b => key a ≤ key b)
  stable : ∀ wanted,
    segment.output.filter (fun x => decide (key x = wanted)) =
      segment.source.filter (fun x => decide (key x = wanted))

theorem SegmentValid.length_eq {key : T → K} {segment : Segment T}
    (hvalid : SegmentValid key segment) :
    segment.output.length = segment.source.length :=
  hvalid.perm.length_eq

/-- Turn the prefix selected by Stage41 `create_run` into a semantic run. -/
def Segment.ofCreate (entries : List T) (result : RustDriftCreateRun.Result T) : Segment T :=
  ⟨entries.take result.length, result.output.take result.length, result.sorted⟩

/-- Generic prefix-lifting lemma.  Whole-suffix permutation/stability together
with exact suffix preservation cancel to the selected run prefix. -/
theorem Segment.ofCreate_valid (key : T → K) (entries : List T)
    (result : RustDriftCreateRun.Result T)
    (hperm : result.output.Perm entries)
    (hsuffix : result.output.drop result.length = entries.drop result.length)
    (hsorted : result.sorted = true →
      (result.output.take result.length).Pairwise (fun a b => key a ≤ key b))
    (hstable : ∀ wanted,
      result.output.filter (fun x => decide (key x = wanted)) =
        entries.filter (fun x => decide (key x = wanted))) :
    SegmentValid key (Segment.ofCreate entries result) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := hperm
    rw [← List.take_append_drop result.length result.output,
      ← List.take_append_drop result.length entries] at h
    rw [hsuffix] at h
    exact (List.perm_append_right_iff _).mp h
  · exact hsorted
  · intro wanted
    have h := hstable wanted
    rw [← List.take_append_drop result.length result.output,
      ← List.take_append_drop result.length entries,
      List.filter_append, List.filter_append] at h
    rw [hsuffix] at h
    exact List.append_cancel_right h

/-- Stage41 run construction as a concrete semantic segment. -/
def createSegment (key : T → K) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List T) : Segment T :=
  Segment.ofCreate entries
    (RustDriftCreateRun.create (RustInsertionSort.keyLess key) smallSort
      minimum smallThreshold eager entries)

/-- Stage41's three residual small-sort interfaces are exactly enough to make a
created run semantically valid. -/
theorem createSegment_valid (key : T → K) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List T)
    (hp : RustDriftCreateRun.SmallPerm smallSort smallThreshold)
    (hs : RustDriftCreateRun.SmallSorted key smallSort smallThreshold)
    (hst : RustDriftCreateRun.SmallStable key smallSort smallThreshold) :
    SegmentValid key (createSegment key smallSort minimum smallThreshold eager entries) := by
  apply Segment.ofCreate_valid key entries
  · exact RustDriftCreateRun.create_perm (RustInsertionSort.keyLess key) smallSort
      minimum smallThreshold eager entries hp
  · exact RustDriftCreateRun.create_suffix (RustInsertionSort.keyLess key) smallSort
      minimum smallThreshold eager entries hp
  · exact RustDriftCreateRun.create_sorted key smallSort minimum smallThreshold eager entries hp hs
  · intro wanted
    exact RustDriftCreateRun.create_filter_key key wanted smallSort
      minimum smallThreshold eager entries hst

/-- A created segment projects to the exact Stage51 source descriptor. -/
theorem createSegment_descriptor (key : T → K) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List T) :
    (createSegment key smallSort minimum smallThreshold eager entries).descriptor =
      RustDriftScheduler.runOfCreate
        (RustDriftCreateRun.create (RustInsertionSort.keyLess key) smallSort
          minimum smallThreshold eager entries) := by
  have hlen := RustDriftCreateRun.create_length_le (RustInsertionSort.keyLess key) smallSort
    minimum smallThreshold eager entries
  simp [createSegment, Segment.ofCreate, Segment.descriptor,
    RustDriftScheduler.runOfCreate, List.length_take, Nat.min_eq_left hlen]

/-- The concrete Freeze/general-small-sort leaf closes Stage41 without any
residual run-construction hypothesis. -/
theorem createSegment_general_valid (key : T → K) (smallElement : Bool)
    (minimum : Nat) (eager : Bool) (entries : List T) :
    SegmentValid key
      (createSegment key (generalModel (RustInsertionSort.keyLess key) smallElement)
        minimum generalThreshold eager entries) := by
  exact createSegment_valid key _ minimum generalThreshold eager entries
    (driftsort_general_smallPerm (RustInsertionSort.keyLess key) smallElement)
    (driftsort_general_smallSorted key smallElement)
    (driftsort_general_smallStable key smallElement)

/-- The default non-Freeze small-sort specialization likewise closes Stage41. -/
theorem createSegment_fallback_valid (key : T → K) (minimum : Nat)
    (eager : Bool) (entries : List T) :
    SegmentValid key
      (createSegment key (fallbackModel key) minimum fallbackThreshold eager entries) := by
  exact createSegment_valid key _ minimum fallbackThreshold eager entries
    (driftsort_fallback_smallPerm key)
    (driftsort_fallback_smallSorted key)
    (driftsort_fallback_smallStable key)

/-- Actual Stage44 logical-merge invocation on two adjacent semantic runs. -/
def mergeResult (key : T → K) (scratchLength : Nat) (left right : Segment T) :
    RustLogicalMerge.Result T :=
  RustLogicalMerge.run (RustInsertionSort.keyLess key) (RustQuickSortWhole.quickSortFn key)
    scratchLength left.output.length left.sorted right.sorted (left.output ++ right.output)

/-- Merge two adjacent semantic runs.  Their represented source intervals are
concatenated in source order. -/
def mergeSegment (key : T → K) (scratchLength : Nat)
    (left right : Segment T) : Segment T :=
  ⟨left.source ++ right.source,
    (mergeResult key scratchLength left right).output,
    (mergeResult key scratchLength left right).sorted⟩

/-- Source truth of the two positive run flags. -/
theorem markedSorted_append (key : T → K) (left right : Segment T)
    (hl : SegmentValid key left) (hr : SegmentValid key right) :
    RustLogicalMergeCorrect.MarkedSorted key left.output.length left.sorted right.sorted
      (left.output ++ right.output) := by
  constructor
  · intro hflag
    simpa using hl.sorted hflag
  · intro hflag
    simpa using hr.sorted hflag

/-- The Stage44 result length matches the concatenated represented source. -/
theorem mergeSegment_length_eq (key : T → K) (scratchLength : Nat)
    (left right : Segment T) (hl : SegmentValid key left) (hr : SegmentValid key right) :
    (mergeSegment key scratchLength left right).output.length =
      (mergeSegment key scratchLength left right).source.length := by
  have hp := RustQuickSortWhole.permCalls key scratchLength left.output.length
    left.sorted right.sorted (left.output ++ right.output)
  have hout := RustLogicalMergeCorrect.run_length (RustInsertionSort.keyLess key)
    (RustQuickSortWhole.quickSortFn key) scratchLength left.output.length
    left.sorted right.sorted (left.output ++ right.output) hp
  simpa [mergeSegment, mergeResult, hl.length_eq, hr.length_eq] using hout

/-- Stage44 plus Stage50 preserves the complete semantic run invariant at every
physical or deferred logical merge. -/
theorem mergeSegment_valid (key : T → K) (scratchLength : Nat)
    (left right : Segment T) (hl : SegmentValid key left) (hr : SegmentValid key right)
    (hspace : min left.output.length right.output.length ≤ scratchLength) :
    SegmentValid key (mergeSegment key scratchLength left right) := by
  have hmid : left.output.length ≤ (left.output ++ right.output).length := by simp
  have hmergeSpace :
      min left.output.length ((left.output ++ right.output).length - left.output.length) ≤
        scratchLength := by
    simpa using hspace
  have hmarked := markedSorted_append key left right hl hr
  have hp := RustQuickSortWhole.permCalls key scratchLength left.output.length
    left.sorted right.sorted (left.output ++ right.output)
  have hs := RustQuickSortWhole.sortedCalls key scratchLength left.output.length
    left.sorted right.sorted (left.output ++ right.output)
  have hst := RustQuickSortWhole.stableCalls key scratchLength left.output.length
    left.sorted right.sorted (left.output ++ right.output)
  refine ⟨?_, ?_, ?_⟩
  · have hrun := RustLogicalMergeCorrect.run_perm (RustInsertionSort.keyLess key)
      (RustQuickSortWhole.quickSortFn key) scratchLength left.output.length
      left.sorted right.sorted (left.output ++ right.output) hp
    exact hrun.trans (hl.perm.append hr.perm)
  · intro hflag
    exact RustLogicalMergeCorrect.run_sorted_of_flag key (RustQuickSortWhole.quickSortFn key)
      scratchLength left.output.length left.sorted right.sorted (left.output ++ right.output)
      hmid hmarked hp hs hmergeSpace hflag
  · intro wanted
    calc
      (mergeSegment key scratchLength left right).output.filter
          (fun x => decide (key x = wanted)) =
        (left.output ++ right.output).filter (fun x => decide (key x = wanted)) := by
          exact RustLogicalMergeCorrect.run_filter_key key wanted
            (RustQuickSortWhole.quickSortFn key) scratchLength left.output.length
            left.sorted right.sorted (left.output ++ right.output)
            hmid hmarked hp hs hst
      _ = left.output.filter (fun x => decide (key x = wanted)) ++
          right.output.filter (fun x => decide (key x = wanted)) := by
            rw [List.filter_append]
      _ = left.source.filter (fun x => decide (key x = wanted)) ++
          right.source.filter (fun x => decide (key x = wanted)) := by
            rw [hl.stable wanted, hr.stable wanted]
      _ = (left.source ++ right.source).filter (fun x => decide (key x = wanted)) := by
            rw [List.filter_append]

/-- The Boolean dispatch of an actual Stage44 merge is exactly the descriptor
branch modeled by Stage51. -/
theorem mergeSegment_descriptor (key : T → K) (scratchLength : Nat)
    (left right : Segment T) (hl : SegmentValid key left) (hr : SegmentValid key right) :
    (mergeSegment key scratchLength left right).descriptor =
      RustDriftScheduler.logicalMergeRun scratchLength left.descriptor right.descriptor := by
  have hllen := hl.length_eq
  have hrlen := hr.length_eq
  by_cases hcond :
      left.source.length + right.source.length ≤ scratchLength ∧
        left.sorted = false ∧ right.sorted = false
  · rcases hcond with ⟨hfit, hleft, hright⟩
    have hphysicalFalse : RustLogicalMerge.physical scratchLength
        (left.output.length + right.output.length) false false = false := by
      apply (RustLogicalMerge.physical_eq_false_iff scratchLength
        (left.output.length + right.output.length) false false).2
      constructor
      · simpa [hllen, hrlen] using hfit
      · exact ⟨rfl, rfl⟩
    simp [mergeSegment, Segment.descriptor, RustDriftScheduler.logicalMergeRun,
      mergeResult, RustLogicalMerge.run_sorted, hfit, hleft, hright, hphysicalFalse]
  · have hphysicalTrue : RustLogicalMerge.physical scratchLength
        (left.output.length + right.output.length) left.sorted right.sorted = true := by
      cases hphysical : RustLogicalMerge.physical scratchLength
          (left.output.length + right.output.length) left.sorted right.sorted with
      | false =>
          exfalso
          apply hcond
          have hfalse := (RustLogicalMerge.physical_eq_false_iff scratchLength
            (left.output.length + right.output.length) left.sorted right.sorted).1 hphysical
          rcases hfalse with ⟨hfit, hleft, hright⟩
          exact ⟨by simpa [hllen, hrlen] using hfit, hleft, hright⟩
      | true => rfl
    simp [mergeSegment, Segment.descriptor, RustDriftScheduler.logicalMergeRun,
      mergeResult, RustLogicalMerge.run_sorted, hcond, hphysicalTrue]

/-- Adjacent binary merge tree selected by the powersort scheduler. -/
inductive MergeTree (T : Type u) where
  | leaf (segment : Segment T)
  | node (left right : MergeTree T)

/-- Original source interval represented by a merge tree. -/
def MergeTree.source : MergeTree T → List T
  | .leaf segment => segment.source
  | .node left right => MergeTree.source left ++ MergeTree.source right

/-- Evaluate the tree using the actual Stage44/Stage50 logical merge. -/
def MergeTree.eval (key : T → K) (scratchLength : Nat) : MergeTree T → Segment T
  | .leaf segment => segment
  | .node left right =>
      mergeSegment key scratchLength (MergeTree.eval key scratchLength left) (MergeTree.eval key scratchLength right)

@[simp] theorem MergeTree.eval_source (key : T → K) (scratchLength : Nat)
    (tree : MergeTree T) :
    (MergeTree.eval key scratchLength tree).source = MergeTree.source tree := by
  induction tree with
  | leaf segment => rfl
  | node left right ihl ihr =>
      simp [MergeTree.eval, MergeTree.source, mergeSegment, ihl, ihr]

/-- Every discovered leaf already carries the Stage41 semantic contract. -/
def MergeTree.LeavesValid (key : T → K) : MergeTree T → Prop
  | .leaf segment => SegmentValid key segment
  | .node left right => MergeTree.LeavesValid key left ∧ MergeTree.LeavesValid key right

/-- Exact shorter-side workspace premise used by the Stage43 physical merge at
every internal node. -/
def MergeTree.Workspace (key : T → K) (scratchLength : Nat) : MergeTree T → Prop
  | .leaf _ => True
  | .node left right =>
      MergeTree.Workspace key scratchLength left ∧ MergeTree.Workspace key scratchLength right ∧
        min (MergeTree.eval key scratchLength left).output.length
          (MergeTree.eval key scratchLength right).output.length ≤ scratchLength

/-- Any legal adjacent powersort merge tree preserves permutation, stable
same-key order, and truthful sorted flags. -/
theorem MergeTree.eval_valid (key : T → K) (scratchLength : Nat) :
    ∀ tree : MergeTree T, MergeTree.LeavesValid key tree →
      MergeTree.Workspace key scratchLength tree →
      SegmentValid key (MergeTree.eval key scratchLength tree)
  | .leaf segment, hleaves, _ => hleaves
  | .node left right, hleaves, hspace => by
      rcases hleaves with ⟨hl, hr⟩
      rcases hspace with ⟨hwl, hwr, hnode⟩
      exact mergeSegment_valid key scratchLength _ _
        (MergeTree.eval_valid key scratchLength left hl hwl)
        (MergeTree.eval_valid key scratchLength right hr hwr) hnode

/-- Every internal semantic merge projects to the same descriptor operation as
Stage51. -/
def MergeTree.descriptor (scratchLength : Nat) : MergeTree T → RustDriftScheduler.Run
  | .leaf segment => segment.descriptor
  | .node left right =>
      RustDriftScheduler.logicalMergeRun scratchLength
        (MergeTree.descriptor scratchLength left) (MergeTree.descriptor scratchLength right)

/-- Whole-tree descriptor correspondence between the Stage52 list semantics and
Stage51's scheduler algebra. -/
theorem MergeTree.eval_descriptor (key : T → K) (scratchLength : Nat) :
    ∀ tree : MergeTree T, MergeTree.LeavesValid key tree →
      MergeTree.Workspace key scratchLength tree →
      (MergeTree.eval key scratchLength tree).descriptor =
        MergeTree.descriptor scratchLength tree
  | .leaf segment, _, _ => rfl
  | .node left right, hleaves, hspace => by
      rcases hleaves with ⟨hl, hr⟩
      rcases hspace with ⟨hwl, hwr, _hnode⟩
      have hvl := MergeTree.eval_valid key scratchLength left hl hwl
      have hvr := MergeTree.eval_valid key scratchLength right hr hwr
      simp only [MergeTree.eval, MergeTree.descriptor]
      rw [mergeSegment_descriptor key scratchLength _ _ hvl hvr,
        MergeTree.eval_descriptor key scratchLength left hl hwl,
        MergeTree.eval_descriptor key scratchLength right hr hwr]

/-- Source final branch after scheduler collapse: a sorted `prev_run` is kept;
an unsorted one receives Stage50 stable quicksort over the whole represented
segment. -/
def finalizeSegment (key : T → K) (segment : Segment T) : Segment T :=
  if segment.sorted then segment
  else ⟨segment.source, RustQuickSortWhole.wholeModel key segment.output, true⟩

@[simp] theorem finalizeSegment_sorted (key : T → K) (segment : Segment T) :
    (finalizeSegment key segment).sorted = true := by
  cases h : segment.sorted <;> simp [finalizeSegment, h]

/-- The final `!prev_run.sorted()` quicksort preserves the complete run
invariant and makes its sorted flag unconditional. -/
theorem finalizeSegment_valid (key : T → K) (segment : Segment T)
    (hvalid : SegmentValid key segment) :
    SegmentValid key (finalizeSegment key segment) := by
  cases hflag : segment.sorted with
  | true => simpa [finalizeSegment, hflag] using hvalid
  | false =>
      have hsort := RustQuickSortWhole.wholeModel_contract key segment.output
      refine ⟨?_, ?_, ?_⟩
      · simpa [finalizeSegment, hflag] using hsort.perm.trans hvalid.perm
      · intro _
        simpa [finalizeSegment, hflag] using hsort.sorted
      · intro wanted
        simp only [finalizeSegment, hflag, Bool.false_eq_true, ite_false]
        calc
          (RustQuickSortWhole.wholeModel key segment.output).filter
              (fun x => decide (key x = wanted)) =
            segment.output.filter (fun x => decide (key x = wanted)) := hsort.stable wanted
          _ = segment.source.filter (fun x => decide (key x = wanted)) := hvalid.stable wanted

/-- The final source branch therefore exposes the ordinary stable-sort contract. -/
theorem finalizeSegment_contract (key : T → K) (segment : Segment T)
    (hvalid : SegmentValid key segment) :
    StableContract key segment.source (finalizeSegment key segment).output := by
  have hv := finalizeSegment_valid key segment hvalid
  have hsource : (finalizeSegment key segment).source = segment.source := by
    cases hflag : segment.sorted <;> simp [finalizeSegment, hflag]
  refine ⟨?_, hv.sorted (finalizeSegment_sorted key segment), ?_⟩
  · simpa only [hsource] using hv.perm
  · intro wanted
    simpa only [hsource] using hv.stable wanted

/-- Complete list-level driftsort semantics for an arbitrary legal powersort
adjacent-merge tree.  The schedule affects only the tree shape, not the result
contract. -/
def driftTreeModel (key : T → K) (scratchLength : Nat) (tree : MergeTree T) : List T :=
  (finalizeSegment key (MergeTree.eval key scratchLength tree)).output

theorem driftTreeModel_contract (key : T → K) (scratchLength : Nat)
    (tree : MergeTree T) (hleaves : MergeTree.LeavesValid key tree)
    (hspace : MergeTree.Workspace key scratchLength tree) :
    StableContract key (MergeTree.source tree) (driftTreeModel key scratchLength tree) := by
  have hv := MergeTree.eval_valid key scratchLength tree hleaves hspace
  have hc := finalizeSegment_contract key (MergeTree.eval key scratchLength tree) hv
  simpa [driftTreeModel, MergeTree.eval_source] using hc

/-- Once Stage41 run creation has partitioned the actual source slice into the
leaf sources, Stage52 closes the full outer driftsort stable-sorting contract. -/
theorem driftTreeModel_input_contract (key : T → K) (scratchLength : Nat)
    (tree : MergeTree T) (entries : List T) (hleaves : MergeTree.LeavesValid key tree)
    (hspace : MergeTree.Workspace key scratchLength tree) (hsource : MergeTree.source tree = entries) :
    StableContract key entries (driftTreeModel key scratchLength tree) := by
  simpa [hsource] using driftTreeModel_contract key scratchLength tree hleaves hspace

end RegexRel.RustDriftOuter
