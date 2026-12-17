module

public import RegexRel.RustStableSmallSort
public import RegexRel.RustLogicalMergeCorrect
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
# Stable quicksort fallback and recursion-budget accounting

This module closes the semantic `limit == 0` exit of Rust 1.99.1 stable
quicksort.  The source is `library/core/src/slice/sort/stable/quicksort.rs`
and `library/core/src/slice/sort/stable/drift.rs` at Rust commit
`58cf8f9c35b355199727627d07ae34a4e2846d67`.

The proof has two deliberately separate parts.

* The quicksort budget starts at `2 * floor(log2(len | 1))`; every ordinary
  pivot iteration consumes one unit.  A finite trace therefore cannot execute
  more pivot iterations than its initial budget, and exact exhaustion reaches
  the source fallback branch.
* In eager driftsort mode every freshly created run is marked sorted.  Stage48
  supplies the actual stable small-sort contract used by eager `create_run`,
  while Stage44 shows that merging two marked-sorted runs performs only the
  physical stable merge and does not call quicksort.  A fuel-indexed semantic
  collapse of these runs is a stable sorted permutation of the original input.

The powersort desired-depth policy and exact stack schedule are intentionally
not replayed here.  Their choice cannot change the proved stable sorting
contract because every eager leaf and every adjacent merge satisfies that
contract.  Exact scheduler correspondence remains with the enclosing
powersort/driftsort stage.
-/

namespace RegexRel.RustQuickSortFallback

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

open RustInsertionSort (keyLess)
open RustStableSmallSort (StableContract)

/-- The natural-number form of Rust's
`2 * (v.len() | 1).ilog2()` initialization. -/
def sourceLimit (length : Nat) : Nat := RustLogicalMerge.quickLimit length

@[simp] theorem sourceLimit_zero : sourceLimit 0 = 0 := by
  exact RustLogicalMerge.quickLimit_zero

@[simp] theorem sourceLimit_one : sourceLimit 1 = 0 := by
  exact RustLogicalMerge.quickLimit_one

theorem sourceLimit_eq (length : Nat) :
    sourceLimit length = 2 * Nat.log2 (length ||| 1) := rfl

/-- A path records only source pivot iterations.  Small-sort and fallback exits
end the trace.  Each recorded iteration is required to start with positive
budget and passes exactly `limit - 1` to every continuing child. -/
inductive BudgetTrace : Nat → Nat → Nat → Prop where
  | done (limit : Nat) : BudgetTrace limit limit 0
  | step {limit finish count : Nat} (positive : 0 < limit)
      (tail : BudgetTrace (limit - 1) finish count) :
      BudgetTrace limit finish (count + 1)

/-- The final budget plus the number of consumed pivot iterations is exactly
its starting budget. -/
theorem BudgetTrace.finish_add_count {start finish count : Nat}
    (trace : BudgetTrace start finish count) : finish + count = start := by
  induction trace with
  | done limit => simp
  | step positive tail ih => omega

/-- No quicksort branch can perform more pivot iterations than its initial
source budget. -/
theorem BudgetTrace.count_le_start {start finish count : Nat}
    (trace : BudgetTrace start finish count) : count ≤ start := by
  have h := BudgetTrace.finish_add_count trace
  omega

/-- Repeated source partition iterations exhaust any finite budget after
exactly that many iterations. -/
theorem budget_exhausts (limit : Nat) : BudgetTrace limit 0 limit := by
  induction limit with
  | zero => exact .done 0
  | succ limit ih =>
      have positive : 0 < limit + 1 := by omega
      have hsub : limit + 1 - 1 = limit := by omega
      simpa only [hsub] using BudgetTrace.step positive ih

/-- In particular, the source initialization can always be exhausted, and the
number of pivot iterations before exhaustion is bounded by that initialization. -/
theorem source_budget_exhausts (length : Nat) :
    BudgetTrace (sourceLimit length) 0 (sourceLimit length) :=
  budget_exhausts (sourceLimit length)

/-- Stage46's one-step partition result is the concrete budget transition used
by `BudgetTrace`. -/
theorem control_partition_consumes_budget (smallThreshold scratchLength limit : Nat)
    (less : T → T → Bool) (ancestor : Option T) (pivot : T) (front back : List T)
    (hlarge : smallThreshold < front.length + 1 + back.length)
    (hlimit : 0 < limit)
    (hspace : front.length + 1 + back.length ≤ scratchLength) :
    RustQuickSortControl.control smallThreshold scratchLength limit less ancestor pivot front back =
        .partition (limit - 1) (RustQuickSortControl.chooseBranch less ancestor pivot front back) ∧
      limit - 1 < limit := by
  have h := RustQuickSortControl.control_partition_progress smallThreshold scratchLength limit
    less ancestor pivot front back hlarge hlimit hspace
  exact ⟨h.1, h.2.1⟩

/-- Eager `create_run` never emits an unsorted descriptor. -/
theorem eager_create_sorted_flag (less : T → T → Bool) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (entries : List T) :
    (RustDriftCreateRun.create less smallSort minimum smallThreshold true entries).sorted = true := by
  unfold RustDriftCreateRun.create
  dsimp only
  split
  · split
    · rfl
    · simp [RustDriftCreateRun.fallback]
  · simp [RustDriftCreateRun.fallback]

/-- The semantic facts needed from one source eager `create_run` call.  The
whole list remains a stable permutation, its returned prefix is sorted, and
its suffix is untouched. -/
structure EagerCreateContract (key : T → K) (entries : List T)
    (result : RustDriftCreateRun.Result T) : Prop where
  sortedFlag : result.sorted = true
  perm : result.output.Perm entries
  prefixSorted : (result.output.take result.length).Pairwise (fun a b => key a ≤ key b)
  stable : ∀ wanted,
    result.output.filter (fun x => decide (key x = wanted)) =
      entries.filter (fun x => decide (key x = wanted))
  suffix : result.output.drop result.length = entries.drop result.length

/-- Stage41's residual contracts are sufficient for a complete eager
`create_run` semantic contract. -/
theorem eager_create_contract (key : T → K) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (entries : List T)
    (hp : RustDriftCreateRun.SmallPerm smallSort smallThreshold)
    (hs : RustDriftCreateRun.SmallSorted key smallSort smallThreshold)
    (hst : RustDriftCreateRun.SmallStable key smallSort smallThreshold) :
    EagerCreateContract key entries
      (RustDriftCreateRun.create (keyLess key) smallSort minimum smallThreshold true entries) := by
  have hflag := eager_create_sorted_flag (keyLess key) smallSort minimum smallThreshold entries
  refine ⟨hflag, ?_, ?_, ?_, ?_⟩
  · exact RustDriftCreateRun.create_perm (keyLess key) smallSort minimum smallThreshold true
      entries hp
  · exact RustDriftCreateRun.create_sorted key smallSort minimum smallThreshold true entries
      hp hs hflag
  · intro wanted
    exact RustDriftCreateRun.create_filter_key key wanted smallSort minimum smallThreshold true
      entries hst
  · exact RustDriftCreateRun.create_suffix (keyLess key) smallSort minimum smallThreshold true
      entries hp

/-- A nonempty eager `create_run` advances by a positive amount. -/
theorem eager_create_length_pos (less : T → T → Bool) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (entries : List T)
    (hentries : 0 < entries.length) (hsmall : 0 < smallThreshold) :
    0 < (RustDriftCreateRun.create less smallSort minimum smallThreshold true entries).length :=
  RustDriftCreateRun.create_length_pos less smallSort minimum smallThreshold true entries
    hentries hsmall

/-- Every eager general-small-sort request has enough scratch under the actual
48-slot shared minimum proved in Stage48. -/
theorem eager_general_small_request_safe (key : T → K) (smallElement : Bool)
    (minimum scratchLength length : Nat) (entries : List T)
    (hscratch : RustStableSmallSort.generalScratchLength ≤ scratchLength)
    (hcall :
      (RustDriftCreateRun.create (keyLess key)
        (RustStableSmallSort.generalModel (keyLess key) smallElement)
        minimum RustStableSmallSort.generalThreshold true entries).action =
          some (.smallSort length)) :
    length + 16 ≤ scratchLength := by
  have request := RustDriftCreateRun.create_smallSort_request (keyLess key)
    (RustStableSmallSort.generalModel (keyLess key) smallElement)
    minimum RustStableSmallSort.generalThreshold true entries length hcall
  exact RustStableSmallSort.quicksort_general_scratch_sufficient length scratchLength
    request.2.2 hscratch

/-- Stage48 instantiates the eager create-run contract for the `Freeze` stable
small-sort path. -/
theorem eager_create_general_contract (key : T → K) (smallElement : Bool)
    (minimum : Nat) (entries : List T) :
    EagerCreateContract key entries
      (RustDriftCreateRun.create (keyLess key)
        (RustStableSmallSort.generalModel (keyLess key) smallElement)
        minimum RustStableSmallSort.generalThreshold true entries) := by
  exact eager_create_contract key
    (RustStableSmallSort.generalModel (keyLess key) smallElement)
    minimum RustStableSmallSort.generalThreshold entries
    (RustStableSmallSort.driftsort_general_smallPerm (keyLess key) smallElement)
    (RustStableSmallSort.driftsort_general_smallSorted key smallElement)
    (RustStableSmallSort.driftsort_general_smallStable key smallElement)

/-- Stage48 also instantiates eager create-run for the default non-`Freeze`
16-element insertion path. -/
theorem eager_create_fallback_contract (key : T → K) (minimum : Nat) (entries : List T) :
    EagerCreateContract key entries
      (RustDriftCreateRun.create (keyLess key) (RustStableSmallSort.fallbackModel key)
        minimum RustStableSmallSort.fallbackThreshold true entries) := by
  exact eager_create_contract key (RustStableSmallSort.fallbackModel key)
    minimum RustStableSmallSort.fallbackThreshold entries
    (RustStableSmallSort.driftsort_fallback_smallPerm key)
    (RustStableSmallSort.driftsort_fallback_smallSorted key)
    (RustStableSmallSort.driftsort_fallback_smallStable key)

/-- A dummy sorter used only to expose the source fact that `logical_merge`
never invokes quicksort when both descriptors are already marked sorted. -/
def noQuickSort : RustLogicalMerge.QuickSortFn T := fun _ _ _ entries => entries

/-- With two eager sorted runs, the source `logical_merge` action list contains
only the physical merge. -/
theorem eager_merge_only_merge (key : T → K) (scratchLength mid : Nat)
    (entries : List T) :
    (RustLogicalMerge.run (keyLess key) (noQuickSort (T := T)) scratchLength mid true true entries).actions =
      [.merge mid] := by
  rw [RustLogicalMerge.run_both_sorted]

/-- The result descriptor of an eager merge remains marked sorted. -/
theorem eager_merge_sorted_flag (key : T → K) (scratchLength mid : Nat)
    (entries : List T) :
    (RustLogicalMerge.run (keyLess key) (noQuickSort (T := T)) scratchLength mid true true entries).sorted =
      true := by
  simp [RustLogicalMerge.run_sorted, RustLogicalMerge.physical]

/-- Stage44's exact physical merge replay gives the complete stable sorting
contract for two adjacent eager runs. -/
theorem eager_merge_contract (key : T → K) (scratchLength mid : Nat)
    (entries : List T)
    (hl : (entries.take mid).Pairwise (fun a b => key a ≤ key b))
    (hr : (entries.drop mid).Pairwise (fun a b => key a ≤ key b))
    (hspace : min mid (entries.length - mid) ≤ scratchLength) :
    StableContract key entries
      (RustLogicalMerge.run (keyLess key) (noQuickSort (T := T)) scratchLength mid true true entries).output := by
  refine ⟨?_, ?_, ?_⟩
  · exact RustLogicalMergeCorrect.run_both_sorted_perm (keyLess key) (noQuickSort (T := T))
      scratchLength mid entries
  · exact RustLogicalMergeCorrect.run_both_sorted_sorted key (noQuickSort (T := T))
      scratchLength mid entries hl hr hspace
  · intro wanted
    exact RustLogicalMergeCorrect.run_both_sorted_filter_key key wanted (noQuickSort (T := T))
      scratchLength mid entries hl hr

/-- A source-shaped eager fallback model.  Each nonempty suffix performs exactly
one Stage41 eager `create_run`, then recursively processes the untouched suffix
and stably merges the sorted prefix with the recursive result.  The explicit
fuel mirrors source progress but avoids committing to powersort's merge-depth
schedule; the final stable result is independent of that schedule. -/
def eagerModelAux (key : T → K) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) : Nat → List T → List T
  | 0, entries => entries
  | _ + 1, [] => []
  | fuel + 1, head :: tail =>
      let entries := head :: tail
      let created := RustDriftCreateRun.create (keyLess key) smallSort
        minimum smallThreshold true entries
      let left := created.output.take created.length
      let right := created.output.drop created.length
      RustStableMerge.forward (keyLess key) left
        (eagerModelAux key smallSort minimum smallThreshold fuel right)

/-- The eager model satisfies the complete stable sorting contract whenever the
supplied small-sort satisfies Stage41's residual contracts. -/
theorem eagerModelAux_contract (key : T → K) (smallSort : List T → List T)
    (minimum smallThreshold fuel : Nat) (entries : List T)
    (hp : RustDriftCreateRun.SmallPerm smallSort smallThreshold)
    (hs : RustDriftCreateRun.SmallSorted key smallSort smallThreshold)
    (hst : RustDriftCreateRun.SmallStable key smallSort smallThreshold)
    (hsmall : 0 < smallThreshold)
    (hlen : entries.length ≤ fuel) :
    StableContract key entries
      (eagerModelAux key smallSort minimum smallThreshold fuel entries) := by
  induction fuel generalizing entries with
  | zero =>
      cases entries with
      | nil =>
          refine ⟨List.Perm.refl [], ?_, ?_⟩
          · exact List.Pairwise.nil
          · intro wanted
            rfl
      | cons head tail =>
          simp only [List.length_cons] at hlen
          omega
  | succ fuel ih =>
      cases entries with
      | nil =>
          refine ⟨List.Perm.refl [], ?_, ?_⟩
          · exact List.Pairwise.nil
          · intro wanted
            rfl
      | cons head tail =>
          let entries : List T := head :: tail
          let created := RustDriftCreateRun.create (keyLess key) smallSort
            minimum smallThreshold true entries
          let left := created.output.take created.length
          let right := created.output.drop created.length
          have hentries : 0 < entries.length := by simp [entries]
          have hinputLe : entries.length ≤ fuel + 1 := by
            dsimp only [entries]
            simpa only [List.length_cons] using hlen
          have hcreatedPos : 0 < created.length := by
            dsimp only [created]
            exact RustDriftCreateRun.create_length_pos (keyLess key) smallSort
              minimum smallThreshold true entries hentries hsmall
          have hcreatedPerm : created.output.Perm entries := by
            dsimp only [created]
            exact RustDriftCreateRun.create_perm (keyLess key) smallSort minimum
              smallThreshold true entries hp
          have hcreatedLength : created.output.length = entries.length :=
            hcreatedPerm.length_eq
          have hflag : created.sorted = true := by
            dsimp only [created]
            exact eager_create_sorted_flag (keyLess key) smallSort minimum smallThreshold entries
          have hleftSorted : left.Pairwise (fun a b => key a ≤ key b) := by
            dsimp only [left, created]
            exact RustDriftCreateRun.create_sorted key smallSort minimum smallThreshold true entries
              hp hs (eager_create_sorted_flag (keyLess key) smallSort minimum smallThreshold entries)
          have hrightLength : right.length ≤ fuel := by
            dsimp only [right]
            rw [List.length_drop, hcreatedLength]
            omega
          have hrec : StableContract key right
              (eagerModelAux key smallSort minimum smallThreshold fuel right) :=
            ih right hrightLength
          have hcreateStable : ∀ wanted,
              created.output.filter (fun x => decide (key x = wanted)) =
                entries.filter (fun x => decide (key x = wanted)) := by
            intro wanted
            dsimp only [created]
            exact RustDriftCreateRun.create_filter_key key wanted smallSort minimum
              smallThreshold true entries hst
          have hsplit : left ++ right = created.output := by
            dsimp only [left, right]
            exact List.take_append_drop created.length created.output
          have hleftRightPerm : (left ++ right).Perm entries := by
            rw [hsplit]
            exact hcreatedPerm
          have hmergedPerm := RustStableMerge.forward_perm (keyLess key) left
            (eagerModelAux key smallSort minimum smallThreshold fuel right)
          have hreplaceRight :
              (left ++ eagerModelAux key smallSort minimum smallThreshold fuel right).Perm
                (left ++ right) :=
            (List.Perm.refl left).append hrec.perm
          change StableContract key entries
            (RustStableMerge.forward (keyLess key) left
              (eagerModelAux key smallSort minimum smallThreshold fuel right))
          refine ⟨hmergedPerm.trans (hreplaceRight.trans hleftRightPerm), ?_, ?_⟩
          · exact RustStableMerge.forward_sorted key left
              (eagerModelAux key smallSort minimum smallThreshold fuel right)
              hleftSorted hrec.sorted
          · intro wanted
            rw [RustStableMerge.forward_filter_key key wanted left
              (eagerModelAux key smallSort minimum smallThreshold fuel right)
              hleftSorted hrec.sorted]
            rw [hrec.stable wanted]
            rw [← List.filter_append, hsplit]
            exact hcreateStable wanted

/-- Top-level semantic eager fallback.  The source progress theorem guarantees
that input length is sufficient fuel. -/
def eagerFallbackModel (key : T → K) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (entries : List T) : List T :=
  eagerModelAux key smallSort minimum smallThreshold entries.length entries

theorem eagerFallbackModel_contract (key : T → K) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (entries : List T)
    (hp : RustDriftCreateRun.SmallPerm smallSort smallThreshold)
    (hs : RustDriftCreateRun.SmallSorted key smallSort smallThreshold)
    (hst : RustDriftCreateRun.SmallStable key smallSort smallThreshold)
    (hsmall : 0 < smallThreshold) :
    StableContract key entries
      (eagerFallbackModel key smallSort minimum smallThreshold entries) := by
  exact eagerModelAux_contract key smallSort minimum smallThreshold entries.length entries
    hp hs hst hsmall (Nat.le_refl _)

/-- Concrete `Freeze` eager-driftsort fallback semantics. -/
def generalFallbackModel (key : T → K) (smallElement : Bool) (minimum : Nat)
    (entries : List T) : List T :=
  eagerFallbackModel key (RustStableSmallSort.generalModel (keyLess key) smallElement)
    minimum RustStableSmallSort.generalThreshold entries

theorem generalFallbackModel_contract (key : T → K) (smallElement : Bool)
    (minimum : Nat) (entries : List T) :
    StableContract key entries (generalFallbackModel key smallElement minimum entries) := by
  exact eagerFallbackModel_contract key
    (RustStableSmallSort.generalModel (keyLess key) smallElement)
    minimum RustStableSmallSort.generalThreshold entries
    (RustStableSmallSort.driftsort_general_smallPerm (keyLess key) smallElement)
    (RustStableSmallSort.driftsort_general_smallSorted key smallElement)
    (RustStableSmallSort.driftsort_general_smallStable key smallElement)
    (by simp [RustStableSmallSort.generalThreshold])

/-- Concrete non-`Freeze` eager-driftsort fallback semantics. -/
def fallbackFallbackModel (key : T → K) (minimum : Nat) (entries : List T) : List T :=
  eagerFallbackModel key (RustStableSmallSort.fallbackModel key)
    minimum RustStableSmallSort.fallbackThreshold entries

theorem fallbackFallbackModel_contract (key : T → K) (minimum : Nat) (entries : List T) :
    StableContract key entries (fallbackFallbackModel key minimum entries) := by
  exact eagerFallbackModel_contract key (RustStableSmallSort.fallbackModel key)
    minimum RustStableSmallSort.fallbackThreshold entries
    (RustStableSmallSort.driftsort_fallback_smallPerm key)
    (RustStableSmallSort.driftsort_fallback_smallSorted key)
    (RustStableSmallSort.driftsort_fallback_smallStable key)
    (by simp [RustStableSmallSort.fallbackThreshold])

/-- Stage46's `limit == 0` exit is now paired with a proved stable eager
fallback contract for the `Freeze` implementation. -/
theorem quicksort_general_fallback_exit (key : T → K) (smallElement : Bool)
    (minimum scratchLength : Nat) (ancestor : Option T) (pivot : T)
    (front back : List T)
    (hlarge : RustStableSmallSort.generalThreshold < front.length + 1 + back.length) :
    RustQuickSortControl.control RustStableSmallSort.generalThreshold scratchLength 0
        (keyLess key) ancestor pivot front back = .fallback ∧
      StableContract key (RustQuickSortControl.represented front pivot back)
        (generalFallbackModel key smallElement minimum
          (RustQuickSortControl.represented front pivot back)) := by
  constructor
  · exact RustQuickSortControl.control_fallback RustStableSmallSort.generalThreshold
      scratchLength (keyLess key) ancestor pivot front back hlarge
  · exact generalFallbackModel_contract key smallElement minimum
      (RustQuickSortControl.represented front pivot back)

/-- The default non-`Freeze` path has the same proved fallback exit at its
16-element threshold. -/
theorem quicksort_fallback_fallback_exit (key : T → K) (minimum scratchLength : Nat)
    (ancestor : Option T) (pivot : T) (front back : List T)
    (hlarge : RustStableSmallSort.fallbackThreshold < front.length + 1 + back.length) :
    RustQuickSortControl.control RustStableSmallSort.fallbackThreshold scratchLength 0
        (keyLess key) ancestor pivot front back = .fallback ∧
      StableContract key (RustQuickSortControl.represented front pivot back)
        (fallbackFallbackModel key minimum (RustQuickSortControl.represented front pivot back)) := by
  constructor
  · exact RustQuickSortControl.control_fallback RustStableSmallSort.fallbackThreshold
      scratchLength (keyLess key) ancestor pivot front back hlarge
  · exact fallbackFallbackModel_contract key minimum
      (RustQuickSortControl.represented front pivot back)

end RegexRel.RustQuickSortFallback
