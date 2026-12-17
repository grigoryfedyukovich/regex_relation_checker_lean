module

public import RegexRel.RustLogicalMerge

@[expose] public section

/-!
# Conditional correctness of the lazy logical-merge caller

Only sorter invocations actually requested by the physical branch carry a
contract. A true input flag certifies the corresponding half's order; a false
flag does not assert disorder. The lazy branch preserves its complete input.
Physical merging preserves occurrences and equal-key order, and produces a
sorted output when the marked halves, invoked sorter and merge workspace meet
their separate contracts. This module does not prove stable_quicksort itself.
-/

namespace RegexRel.RustLogicalMergeCorrect

open RustLogicalMerge

universe u v
variable {T : Type u}

/-- A property is required on precisely the two possible quicksort inputs,
and only when the caller physically merges and that half is unmarked. -/
def CallsMeet (contract : List T → Prop) (scratchLength mid : Nat)
    (leftSorted rightSorted : Bool) (entries : List T) : Prop :=
  physical scratchLength entries.length leftSorted rightSorted = true →
    (leftSorted = false → contract (entries.take mid)) ∧
      (rightSorted = false → contract (entries.drop mid))

def PermCalls (quickSort : QuickSortFn T) (scratchLength mid : Nat)
    (leftSorted rightSorted : Bool) (entries : List T) : Prop :=
  CallsMeet (fun half => (stableSort quickSort scratchLength half).Perm half)
    scratchLength mid leftSorted rightSorted entries

theorem callsMeet_lazy (contract : List T → Prop) (scratchLength mid : Nat)
    (leftSorted rightSorted : Bool) (entries : List T)
    (h : physical scratchLength entries.length leftSorted rightSorted = false) :
    CallsMeet contract scratchLength mid leftSorted rightSorted entries := by
  intro hp
  simp_all

theorem callsMeet_both_sorted (contract : List T → Prop) (scratchLength mid : Nat)
    (entries : List T) : CallsMeet contract scratchLength mid true true entries := by
  intro _
  simp

theorem prepare_perm (quickSort : QuickSortFn T) (scratchLength : Nat)
    (isSorted : Bool) (entries : List T)
    (hp : isSorted = false → (stableSort quickSort scratchLength entries).Perm entries) :
    (prepare quickSort scratchLength isSorted entries).Perm entries := by
  cases isSorted with
  | false => simpa only [prepare, Bool.false_eq_true, ite_false] using hp rfl
  | true => exact List.Perm.refl _

theorem prepared_perm (quickSort : QuickSortFn T) (scratchLength mid : Nat)
    (leftSorted rightSorted : Bool) (entries : List T)
    (hl : leftSorted = false →
      (stableSort quickSort scratchLength (entries.take mid)).Perm (entries.take mid))
    (hr : rightSorted = false →
      (stableSort quickSort scratchLength (entries.drop mid)).Perm (entries.drop mid)) :
    (prepared quickSort scratchLength mid leftSorted rightSorted entries).Perm entries := by
  simpa only [prepared, List.take_append_drop] using
    (prepare_perm quickSort scratchLength leftSorted (entries.take mid) hl).append
      (prepare_perm quickSort scratchLength rightSorted (entries.drop mid) hr)

theorem prepared_take (quickSort : QuickSortFn T) (scratchLength mid : Nat)
    (leftSorted rightSorted : Bool) (entries : List T) (hmid : mid ≤ entries.length)
    (hl : leftSorted = false →
      (stableSort quickSort scratchLength (entries.take mid)).Perm (entries.take mid)) :
    (prepared quickSort scratchLength mid leftSorted rightSorted entries).take mid =
      prepare quickSort scratchLength leftSorted (entries.take mid) := by
  have hlen : (prepare quickSort scratchLength leftSorted (entries.take mid)).length = mid := by
    rw [(prepare_perm quickSort scratchLength leftSorted (entries.take mid) hl).length_eq]
    simp only [List.length_take, Nat.min_eq_left hmid]
  simpa only [prepared, hlen] using
    (List.take_append_length
      (l₁ := prepare quickSort scratchLength leftSorted (entries.take mid))
      (l₂ := prepare quickSort scratchLength rightSorted (entries.drop mid)))

theorem prepared_drop (quickSort : QuickSortFn T) (scratchLength mid : Nat)
    (leftSorted rightSorted : Bool) (entries : List T) (hmid : mid ≤ entries.length)
    (hl : leftSorted = false →
      (stableSort quickSort scratchLength (entries.take mid)).Perm (entries.take mid)) :
    (prepared quickSort scratchLength mid leftSorted rightSorted entries).drop mid =
      prepare quickSort scratchLength rightSorted (entries.drop mid) := by
  have hlen : (prepare quickSort scratchLength leftSorted (entries.take mid)).length = mid := by
    rw [(prepare_perm quickSort scratchLength leftSorted (entries.take mid) hl).length_eq]
    simp only [List.length_take, Nat.min_eq_left hmid]
  simpa only [prepared, hlen] using
    (List.drop_append_length
      (l₁ := prepare quickSort scratchLength leftSorted (entries.take mid))
      (l₂ := prepare quickSort scratchLength rightSorted (entries.drop mid)))

theorem run_perm (less : T → T → Bool) (quickSort : QuickSortFn T)
    (scratchLength mid : Nat) (leftSorted rightSorted : Bool) (entries : List T)
    (hp : PermCalls quickSort scratchLength mid leftSorted rightSorted entries) :
    (run less quickSort scratchLength mid leftSorted rightSorted entries).output.Perm entries := by
  cases hphysical : physical scratchLength entries.length leftSorted rightSorted with
  | false => simp only [run, hphysical, Bool.false_eq_true, ite_false]; exact List.Perm.refl _
  | true =>
      have hc := hp hphysical
      simpa only [run, hphysical, ite_true, RustMergeReplay.run_eq] using
        (RustMergeRuns.run_perm less scratchLength mid
          (prepared quickSort scratchLength mid leftSorted rightSorted entries)).trans
          (prepared_perm quickSort scratchLength mid leftSorted rightSorted entries hc.1 hc.2)

theorem run_length (less : T → T → Bool) (quickSort : QuickSortFn T)
    (scratchLength mid : Nat) (leftSorted rightSorted : Bool) (entries : List T)
    (hp : PermCalls quickSort scratchLength mid leftSorted rightSorted entries) :
    (run less quickSort scratchLength mid leftSorted rightSorted entries).output.length =
      entries.length :=
  (run_perm less quickSort scratchLength mid leftSorted rightSorted entries hp).length_eq

theorem run_mem (less : T → T → Bool) (quickSort : QuickSortFn T)
    (scratchLength mid : Nat) (leftSorted rightSorted : Bool) (entries : List T)
    (hp : PermCalls quickSort scratchLength mid leftSorted rightSorted entries) (value : T) :
    value ∈ (run less quickSort scratchLength mid leftSorted rightSorted entries).output ↔
      value ∈ entries :=
  (run_perm less quickSort scratchLength mid leftSorted rightSorted entries hp).mem_iff

/-- A deferred result is the unchanged complete input and fits in scratch.
This does not establish the workspace needs of any future quicksort call. -/
theorem run_deferred (less : T → T → Bool) (quickSort : QuickSortFn T)
    (scratchLength mid : Nat) (leftSorted rightSorted : Bool) (entries : List T)
    (hflag : (run less quickSort scratchLength mid leftSorted rightSorted entries).sorted = false) :
    (run less quickSort scratchLength mid leftSorted rightSorted entries).output = entries ∧
      (run less quickSort scratchLength mid leftSorted rightSorted entries).output.length ≤ scratchLength := by
  have hphysical : physical scratchLength entries.length leftSorted rightSorted = false := by
    simpa only [RustLogicalMerge.run_sorted] using hflag
  have hfit := ((physical_eq_false_iff scratchLength entries.length leftSorted rightSorted).mp hphysical).1
  rw [run_lazy less quickSort scratchLength mid leftSorted rightSorted entries hphysical]
  exact ⟨rfl, hfit⟩

/-- With both flags set, the sorter function is entirely irrelevant. -/
theorem run_both_sorted_eq_replay (less : T → T → Bool) (quickSort : QuickSortFn T)
    (scratchLength mid : Nat) (entries : List T) :
    (run less quickSort scratchLength mid true true entries).output =
      RustMergeReplay.run less scratchLength mid entries := by
  simp [run, physical, prepared, prepare]

theorem run_both_sorted_perm (less : T → T → Bool) (quickSort : QuickSortFn T)
    (scratchLength mid : Nat) (entries : List T) :
    (run less quickSort scratchLength mid true true entries).output.Perm entries := by
  rw [run_both_sorted_eq_replay, RustMergeReplay.run_eq]
  exact RustMergeRuns.run_perm less scratchLength mid entries

section Keys

variable {K : Type v} [LinearOrder K]

/-- A flag is a certificate, not a test characterizing all sorted lists. -/
def MarkedSorted (key : T → K) (mid : Nat) (leftSorted rightSorted : Bool)
    (entries : List T) : Prop :=
  (leftSorted = true → (entries.take mid).Pairwise (fun a b => key a ≤ key b)) ∧
    (rightSorted = true → (entries.drop mid).Pairwise (fun a b => key a ≤ key b))

theorem markedSorted_false_false (key : T → K) (mid : Nat) (entries : List T) :
    MarkedSorted key mid false false entries := by
  simp [MarkedSorted]

def SortedCalls (key : T → K) (quickSort : QuickSortFn T) (scratchLength mid : Nat)
    (leftSorted rightSorted : Bool) (entries : List T) : Prop :=
  CallsMeet (fun half => (stableSort quickSort scratchLength half).Pairwise
    (fun a b => key a ≤ key b)) scratchLength mid leftSorted rightSorted entries

def StableCalls (key : T → K) (quickSort : QuickSortFn T) (scratchLength mid : Nat)
    (leftSorted rightSorted : Bool) (entries : List T) : Prop :=
  CallsMeet (fun half => ∀ wanted,
    (stableSort quickSort scratchLength half).filter (fun x => decide (key x = wanted)) =
      half.filter (fun x => decide (key x = wanted)))
    scratchLength mid leftSorted rightSorted entries

theorem prepare_sorted (key : T → K) (quickSort : QuickSortFn T) (scratchLength : Nat)
    (isSorted : Bool) (entries : List T)
    (hmarked : isSorted = true → entries.Pairwise (fun a b => key a ≤ key b))
    (hcall : isSorted = false →
      (stableSort quickSort scratchLength entries).Pairwise (fun a b => key a ≤ key b)) :
    (prepare quickSort scratchLength isSorted entries).Pairwise (fun a b => key a ≤ key b) := by
  cases isSorted with
  | false => simpa only [prepare, Bool.false_eq_true, ite_false] using hcall rfl
  | true => exact hmarked rfl

theorem prepare_filter_key (key : T → K) (wanted : K) (quickSort : QuickSortFn T)
    (scratchLength : Nat) (isSorted : Bool) (entries : List T)
    (hcall : isSorted = false →
      (stableSort quickSort scratchLength entries).filter (fun x => decide (key x = wanted)) =
        entries.filter (fun x => decide (key x = wanted))) :
    (prepare quickSort scratchLength isSorted entries).filter (fun x => decide (key x = wanted)) =
      entries.filter (fun x => decide (key x = wanted)) := by
  cases isSorted with
  | false => simpa only [prepare, Bool.false_eq_true, ite_false] using hcall rfl
  | true => rfl

theorem prepared_filter_key (key : T → K) (wanted : K) (quickSort : QuickSortFn T)
    (scratchLength mid : Nat) (leftSorted rightSorted : Bool) (entries : List T)
    (hl : leftSorted = false →
      (stableSort quickSort scratchLength (entries.take mid)).filter (fun x => decide (key x = wanted)) =
        (entries.take mid).filter (fun x => decide (key x = wanted)))
    (hr : rightSorted = false →
      (stableSort quickSort scratchLength (entries.drop mid)).filter (fun x => decide (key x = wanted)) =
        (entries.drop mid).filter (fun x => decide (key x = wanted))) :
    (prepared quickSort scratchLength mid leftSorted rightSorted entries).filter
      (fun x => decide (key x = wanted)) = entries.filter (fun x => decide (key x = wanted)) := by
  rw [prepared, List.filter_append,
    prepare_filter_key key wanted quickSort scratchLength leftSorted (entries.take mid) hl,
    prepare_filter_key key wanted quickSort scratchLength rightSorted (entries.drop mid) hr,
    ← List.filter_append, List.take_append_drop]

theorem run_sorted_of_physical (key : T → K) (quickSort : QuickSortFn T)
    (scratchLength mid : Nat) (leftSorted rightSorted : Bool) (entries : List T)
    (hphysical : physical scratchLength entries.length leftSorted rightSorted = true)
    (hmid : mid ≤ entries.length)
    (hmarked : MarkedSorted key mid leftSorted rightSorted entries)
    (hp : PermCalls quickSort scratchLength mid leftSorted rightSorted entries)
    (hs : SortedCalls key quickSort scratchLength mid leftSorted rightSorted entries)
    (hspace : min mid (entries.length - mid) ≤ scratchLength) :
    (run (RustInsertionSort.keyLess key) quickSort scratchLength mid leftSorted rightSorted entries).output.Pairwise
      (fun a b => key a ≤ key b) := by
  have hpc := hp hphysical
  have hsc := hs hphysical
  have hl := prepare_sorted key quickSort scratchLength leftSorted (entries.take mid) hmarked.1 hsc.1
  have hr := prepare_sorted key quickSort scratchLength rightSorted (entries.drop mid) hmarked.2 hsc.2
  have hlen := (prepared_perm quickSort scratchLength mid leftSorted rightSorted entries hpc.1 hpc.2).length_eq
  simp only [run, hphysical, ite_true, RustMergeReplay.run_eq]
  apply RustMergeRuns.run_sorted key
  · rwa [prepared_take quickSort scratchLength mid leftSorted rightSorted entries hmid hpc.1]
  · rwa [prepared_drop quickSort scratchLength mid leftSorted rightSorted entries hmid hpc.1]
  · simpa only [hlen] using hspace

theorem run_sorted_of_flag (key : T → K) (quickSort : QuickSortFn T)
    (scratchLength mid : Nat) (leftSorted rightSorted : Bool) (entries : List T)
    (hmid : mid ≤ entries.length)
    (hmarked : MarkedSorted key mid leftSorted rightSorted entries)
    (hp : PermCalls quickSort scratchLength mid leftSorted rightSorted entries)
    (hs : SortedCalls key quickSort scratchLength mid leftSorted rightSorted entries)
    (hspace : min mid (entries.length - mid) ≤ scratchLength)
    (hflag : (run (RustInsertionSort.keyLess key) quickSort scratchLength mid leftSorted rightSorted entries).sorted = true) :
    (run (RustInsertionSort.keyLess key) quickSort scratchLength mid leftSorted rightSorted entries).output.Pairwise
      (fun a b => key a ≤ key b) := by
  have hphysical : physical scratchLength entries.length leftSorted rightSorted = true := by
    cases h : physical scratchLength entries.length leftSorted rightSorted <;> simp_all [run]
  exact run_sorted_of_physical key quickSort scratchLength mid leftSorted rightSorted entries
    hphysical hmid hmarked hp hs hspace

/-- Logical descriptor consistency, a one-way order certificate, and the
scratch-fit invariant for results whose sorting has been deferred. -/
def ResultInvariant (key : T → K) (scratchLength : Nat) (result : Result T) : Prop :=
  result.output.length = result.length ∧
    (result.sorted = true → result.output.Pairwise (fun a b => key a ≤ key b)) ∧
      (result.sorted = false → result.length ≤ scratchLength)

theorem run_invariant (key : T → K) (quickSort : QuickSortFn T)
    (scratchLength mid : Nat) (leftSorted rightSorted : Bool) (entries : List T)
    (hmid : mid ≤ entries.length)
    (hmarked : MarkedSorted key mid leftSorted rightSorted entries)
    (hp : PermCalls quickSort scratchLength mid leftSorted rightSorted entries)
    (hs : SortedCalls key quickSort scratchLength mid leftSorted rightSorted entries)
    (hspace : min mid (entries.length - mid) ≤ scratchLength) :
    ResultInvariant key scratchLength
      (run (RustInsertionSort.keyLess key) quickSort scratchLength mid leftSorted rightSorted entries) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [run_length (RustInsertionSort.keyLess key) quickSort scratchLength mid leftSorted rightSorted entries hp,
      RustLogicalMerge.run_length]
  · exact run_sorted_of_flag key quickSort scratchLength mid leftSorted rightSorted entries
      hmid hmarked hp hs hspace
  · intro hflag
    rw [RustLogicalMerge.run_length]
    exact ((run_unsorted_iff (RustInsertionSort.keyLess key) quickSort scratchLength mid
      leftSorted rightSorted entries).mp hflag).1

theorem run_filter_key (key : T → K) (wanted : K) (quickSort : QuickSortFn T)
    (scratchLength mid : Nat) (leftSorted rightSorted : Bool) (entries : List T)
    (hmid : mid ≤ entries.length)
    (hmarked : MarkedSorted key mid leftSorted rightSorted entries)
    (hp : PermCalls quickSort scratchLength mid leftSorted rightSorted entries)
    (hs : SortedCalls key quickSort scratchLength mid leftSorted rightSorted entries)
    (hstable : StableCalls key quickSort scratchLength mid leftSorted rightSorted entries) :
    (run (RustInsertionSort.keyLess key) quickSort scratchLength mid leftSorted rightSorted entries).output.filter
      (fun x => decide (key x = wanted)) = entries.filter (fun x => decide (key x = wanted)) := by
  cases hphysical : physical scratchLength entries.length leftSorted rightSorted with
  | false => simp only [run, hphysical, Bool.false_eq_true, ite_false]
  | true =>
      have hpc := hp hphysical
      have hsc := hs hphysical
      have hstablec := hstable hphysical
      have hl := prepare_sorted key quickSort scratchLength leftSorted (entries.take mid) hmarked.1 hsc.1
      have hr := prepare_sorted key quickSort scratchLength rightSorted (entries.drop mid) hmarked.2 hsc.2
      have htake := prepared_take quickSort scratchLength mid leftSorted rightSorted entries hmid hpc.1
      have hdrop := prepared_drop quickSort scratchLength mid leftSorted rightSorted entries hmid hpc.1
      simp only [run, hphysical, ite_true, RustMergeReplay.run_eq]
      rw [RustMergeRuns.run_filter_key key wanted scratchLength mid _
        (by simpa only [htake] using hl) (by simpa only [hdrop] using hr)]
      exact prepared_filter_key key wanted quickSort scratchLength mid leftSorted rightSorted entries
        (fun h => hstablec.1 h wanted) (fun h => hstablec.2 h wanted)

/-- No correctness, stability or termination premise for quicksort appears. -/
theorem run_both_sorted_sorted (key : T → K) (quickSort : QuickSortFn T)
    (scratchLength mid : Nat) (entries : List T)
    (hl : (entries.take mid).Pairwise (fun a b => key a ≤ key b))
    (hr : (entries.drop mid).Pairwise (fun a b => key a ≤ key b))
    (hspace : min mid (entries.length - mid) ≤ scratchLength) :
    (run (RustInsertionSort.keyLess key) quickSort scratchLength mid true true entries).output.Pairwise
      (fun a b => key a ≤ key b) := by
  rw [run_both_sorted_eq_replay, RustMergeReplay.run_eq]
  exact RustMergeRuns.run_sorted key scratchLength mid entries hl hr hspace

theorem run_both_sorted_filter_key (key : T → K) (wanted : K) (quickSort : QuickSortFn T)
    (scratchLength mid : Nat) (entries : List T)
    (hl : (entries.take mid).Pairwise (fun a b => key a ≤ key b))
    (hr : (entries.drop mid).Pairwise (fun a b => key a ≤ key b)) :
    (run (RustInsertionSort.keyLess key) quickSort scratchLength mid true true entries).output.filter
      (fun x => decide (key x = wanted)) = entries.filter (fun x => decide (key x = wanted)) := by
  rw [run_both_sorted_eq_replay, RustMergeReplay.run_eq]
  exact RustMergeRuns.run_filter_key key wanted scratchLength mid entries hl hr

end Keys

end RegexRel.RustLogicalMergeCorrect
