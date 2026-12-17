module

public import RegexRel.RustRunDetection
public import RegexRel.RustInsertionSortNormalize
public import RegexRel.RustDriftRunWord

@[expose] public section

/-!
# Driftsort logical run construction

The successful pure-callback model scans only when the remaining suffix meets
its minimum, accepts and orients a sufficiently long existing run, otherwise
calls the supplied small-sort on the capped eager prefix or returns an unchanged
lazy run. Small-sort execution, the enclosing merge stack and physical reversal
remain explicit interfaces. All slicing positions here are natural numbers.
-/

namespace RegexRel.RustDriftCreateRun

universe u v
variable {T : Type u}

inductive Action where
  | reversePrefix (length : Nat)
  | smallSort (length : Nat)
  deriving DecidableEq

structure Result (T : Type u) where
  output : List T
  length : Nat
  sorted : Bool
  events : List (RustRunDetection.Event T)
  action : Option Action

/-- The callback denotes the quicksort entry with limit zero and no ancestor;
its internal small-sort branch is not replaced by the insertion algorithm. -/
def fallback (smallSort : List T → List T) (minimum smallThreshold : Nat)
    (eager : Bool) (entries : List T) (events : List (RustRunDetection.Event T)) : Result T :=
  if eager then
    let length := min smallThreshold entries.length
    ⟨smallSort (entries.take length) ++ entries.drop length, length, true,
      events, some (.smallSort length)⟩
  else
    ⟨entries, min minimum entries.length, false, events, none⟩

def create (less : T → T → Bool) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List T) : Result T :=
  if minimum ≤ entries.length then
    let found := RustRunDetection.detect less entries
    if minimum ≤ found.length then
      ⟨RustRunDetection.orientedPrefix less entries ++ entries.drop found.length,
        found.length, true, found.events,
        if found.reversed then some (.reversePrefix found.length) else none⟩
    else fallback smallSort minimum smallThreshold eager entries found.events
  else fallback smallSort minimum smallThreshold eager entries []

theorem create_existing (less : T → T → Bool) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List T)
    (hscan : minimum ≤ entries.length)
    (haccept : minimum ≤ (RustRunDetection.detect less entries).length) :
    create less smallSort minimum smallThreshold eager entries =
      ⟨RustRunDetection.orientedPrefix less entries ++
          entries.drop (RustRunDetection.detect less entries).length,
        (RustRunDetection.detect less entries).length, true,
        (RustRunDetection.detect less entries).events,
        if (RustRunDetection.detect less entries).reversed then
          some (.reversePrefix (RustRunDetection.detect less entries).length) else none⟩ := by
  simp [create, hscan, haccept]

theorem create_scan_rejected (less : T → T → Bool) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List T)
    (hscan : minimum ≤ entries.length)
    (hreject : (RustRunDetection.detect less entries).length < minimum) :
    create less smallSort minimum smallThreshold eager entries =
      fallback smallSort minimum smallThreshold eager entries (RustRunDetection.detect less entries).events := by
  simp [create, hscan, Nat.not_le.mpr hreject]

theorem create_scan_skipped (less : T → T → Bool) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List T)
    (hskip : entries.length < minimum) :
    create less smallSort minimum smallThreshold eager entries =
      fallback smallSort minimum smallThreshold eager entries [] := by
  simp [create, Nat.not_le.mpr hskip]

theorem fallback_length_le (smallSort : List T → List T) (minimum smallThreshold : Nat)
    (eager : Bool) (entries : List T) (events : List (RustRunDetection.Event T)) :
    (fallback smallSort minimum smallThreshold eager entries events).length ≤ entries.length := by
  cases eager <;> simp [fallback]

theorem create_length_le (less : T → T → Bool) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List T) :
    (create less smallSort minimum smallThreshold eager entries).length ≤ entries.length := by
  unfold create
  dsimp only
  split
  · split
    · exact RustRunDetection.detect_length_le less entries
    · exact fallback_length_le smallSort minimum smallThreshold eager entries _
  · exact fallback_length_le smallSort minimum smallThreshold eager entries _

theorem create_length_pos (less : T → T → Bool) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List T)
    (hentries : 0 < entries.length) (hsmall : 0 < smallThreshold) :
    0 < (create less smallSort minimum smallThreshold eager entries).length := by
  unfold create
  dsimp only
  split
  · split
    · exact RustRunDetection.detect_length_pos less entries hentries
    · have hf := RustRunDetection.detect_length_pos less entries hentries
      cases eager <;> simp only [fallback, Bool.false_eq_true, ite_false, ite_true]
      all_goals omega
  · cases eager <;> simp only [fallback, Bool.false_eq_true, ite_false, ite_true]
    all_goals omega

/-- A larger remaining suffix advances by a positive, bounded run length. -/
theorem create_next_bounds (less : T → T → Bool) (smallSort : List T → List T)
    (minimum smallThreshold start : Nat) (eager : Bool) (entries : List T)
    (hentries : 0 < entries.length) (hsmall : 0 < smallThreshold) :
    start < start + (create less smallSort minimum smallThreshold eager entries).length ∧
      start + (create less smallSort minimum smallThreshold eager entries).length ≤ start + entries.length := by
  have hp := create_length_pos less smallSort minimum smallThreshold eager entries hentries hsmall
  have hl := create_length_le less smallSort minimum smallThreshold eager entries
  omega

/-- The residual interface needs permutation only on prefixes the call can use. -/
def SmallPerm (smallSort : List T → List T) (threshold : Nat) : Prop :=
  ∀ entries, entries.length ≤ threshold → (smallSort entries).Perm entries

theorem prefix_small_length (entries : List T) (threshold : Nat) :
    (entries.take (min threshold entries.length)).length ≤ threshold := by
  simp only [List.length_take]
  omega

theorem fallback_perm (smallSort : List T → List T) (minimum smallThreshold : Nat)
    (eager : Bool) (entries : List T) (events : List (RustRunDetection.Event T))
    (hp : SmallPerm smallSort smallThreshold) :
    (fallback smallSort minimum smallThreshold eager entries events).output.Perm entries := by
  cases eager with
  | false => exact List.Perm.refl _
  | true =>
      have hs := (hp _ (prefix_small_length entries smallThreshold)).append_right
        (entries.drop (min smallThreshold entries.length))
      simpa only [fallback, ite_true, List.take_append_drop] using hs

theorem create_perm (less : T → T → Bool) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List T)
    (hp : SmallPerm smallSort smallThreshold) :
    (create less smallSort minimum smallThreshold eager entries).output.Perm entries := by
  unfold create
  dsimp only
  split
  · split
    · simpa only [List.take_append_drop] using
        (RustRunDetection.orientedPrefix_perm less entries).append_right
          (entries.drop (RustRunDetection.detect less entries).length)
    · exact fallback_perm smallSort minimum smallThreshold eager entries _ hp
  · exact fallback_perm smallSort minimum smallThreshold eager entries _ hp

theorem create_output_length (less : T → T → Bool) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List T)
    (hp : SmallPerm smallSort smallThreshold) :
    (create less smallSort minimum smallThreshold eager entries).output.length = entries.length :=
  (create_perm less smallSort minimum smallThreshold eager entries hp).length_eq

theorem take_append_length {front suffix : List T} {length : Nat} (h : front.length = length) :
    (front ++ suffix).take length = front := by
  rw [← h]
  simp

theorem drop_append_length {front suffix : List T} {length : Nat} (h : front.length = length) :
    (front ++ suffix).drop length = suffix := by
  rw [← h]
  simp

theorem fallback_suffix (smallSort : List T → List T) (minimum smallThreshold : Nat)
    (eager : Bool) (entries : List T) (events : List (RustRunDetection.Event T))
    (hp : SmallPerm smallSort smallThreshold) :
    (fallback smallSort minimum smallThreshold eager entries events).output.drop
      (fallback smallSort minimum smallThreshold eager entries events).length =
        entries.drop (fallback smallSort minimum smallThreshold eager entries events).length := by
  cases eager with
  | false => rfl
  | true =>
      apply drop_append_length
      have hs := (hp _ (prefix_small_length entries smallThreshold)).length_eq
      simpa only [fallback, ite_true, List.length_take, Nat.min_eq_left (Nat.min_le_right _ _)] using hs

theorem create_suffix (less : T → T → Bool) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List T)
    (hp : SmallPerm smallSort smallThreshold) :
    (create less smallSort minimum smallThreshold eager entries).output.drop
      (create less smallSort minimum smallThreshold eager entries).length =
        entries.drop (create less smallSort minimum smallThreshold eager entries).length := by
  unfold create
  dsimp only
  split
  · split
    · apply drop_append_length
      have hs := (RustRunDetection.orientedPrefix_perm less entries).length_eq
      simpa only [List.length_take,
        Nat.min_eq_left (RustRunDetection.detect_length_le less entries)] using hs
    · exact fallback_suffix smallSort minimum smallThreshold eager entries _ hp
  · exact fallback_suffix smallSort minimum smallThreshold eager entries _ hp

/-- Rejected scans remain observable; skipped scans produce no observations. -/
theorem create_events (less : T → T → Bool) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List T) :
    (create less smallSort minimum smallThreshold eager entries).events =
      if minimum ≤ entries.length then (RustRunDetection.detect less entries).events else [] := by
  by_cases hscan : minimum ≤ entries.length <;>
    by_cases haccept : minimum ≤ (RustRunDetection.detect less entries).length <;>
    cases eager <;> simp [create, fallback, hscan, haccept]

theorem create_events_valid (less : T → T → Bool) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List T)
    (event : RustRunDetection.Event T)
    (he : event ∈ (create less smallSort minimum smallThreshold eager entries).events) :
    RustRunDetection.Event.Valid less entries event := by
  rw [create_events] at he
  split at he
  · exact RustRunDetection.detect_events_valid less entries event he
  · simp at he

theorem create_comparisons (less : T → T → Bool) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List T) :
    (create less smallSort minimum smallThreshold eager entries).events.length =
      if minimum ≤ entries.length then
        min (RustRunDetection.detect less entries).length (entries.length - 1) else 0 := by
  rw [create_events]
  split <;> simp only [RustRunDetection.detect_comparisons, List.length_nil]

theorem create_smallSort_request (less : T → T → Bool) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List T) (length : Nat)
    (hcall : (create less smallSort minimum smallThreshold eager entries).action = some (.smallSort length)) :
    eager = true ∧ length = min smallThreshold entries.length ∧ length ≤ smallThreshold := by
  have hf (events : List (RustRunDetection.Event T))
      (h : (fallback smallSort minimum smallThreshold eager entries events).action =
        some (.smallSort length)) :
      eager = true ∧ length = min smallThreshold entries.length ∧ length ≤ smallThreshold := by
    cases eager <;> simp_all [fallback]
    omega
  by_cases hscan : minimum ≤ entries.length
  · by_cases haccept : minimum ≤ (RustRunDetection.detect less entries).length
    · rw [create_existing less smallSort minimum smallThreshold eager entries hscan haccept] at hcall
      cases hrev : (RustRunDetection.detect less entries).reversed <;> simp [hrev] at hcall
    · rw [create_scan_rejected less smallSort minimum smallThreshold eager entries hscan
          (Nat.lt_of_not_ge haccept)] at hcall
      exact hf _ hcall
  · rw [create_scan_skipped less smallSort minimum smallThreshold eager entries
        (Nat.lt_of_not_ge hscan)] at hcall
    exact hf _ hcall

/-- Native packed descriptor used for the natural result's length and flag. -/
def descriptor (result : Result T) : RustDriftRunWord.Run :=
  RustDriftRunWord.encode result.length result.sorted

theorem create_descriptor_length (less : T → T → Bool) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List T)
    (hfit : entries.length < USize.size / 2) :
    (RustDriftRunWord.len (descriptor
      (create less smallSort minimum smallThreshold eager entries))).toNat =
        (create less smallSort minimum smallThreshold eager entries).length := by
  apply RustDriftRunWord.encode_len_toNat
  exact lt_of_le_of_lt (create_length_le less smallSort minimum smallThreshold eager entries) hfit

theorem create_descriptor_sorted (less : T → T → Bool) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List T)
    (hfit : entries.length < USize.size / 2) :
    RustDriftRunWord.sorted (descriptor
      (create less smallSort minimum smallThreshold eager entries)) =
        (create less smallSort minimum smallThreshold eager entries).sorted := by
  apply RustDriftRunWord.encode_sorted
  exact lt_of_le_of_lt (create_length_le less smallSort minimum smallThreshold eager entries) hfit

theorem create_descriptor_raw (less : T → T → Bool) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List T)
    (hfit : entries.length < USize.size / 2) :
    (descriptor (create less smallSort minimum smallThreshold eager entries)).raw.toNat =
      2 * (create less smallSort minimum smallThreshold eager entries).length +
        if (create less smallSort minimum smallThreshold eager entries).sorted then 1 else 0 := by
  apply RustDriftRunWord.encode_raw_toNat
  exact lt_of_le_of_lt (create_length_le less smallSort minimum smallThreshold eager entries) hfit

section Keys

variable {K : Type v} [LinearOrder K]

def SmallSorted (key : T → K) (smallSort : List T → List T) (threshold : Nat) : Prop :=
  ∀ entries, entries.length ≤ threshold → (smallSort entries).Pairwise (fun a b => key a ≤ key b)

def SmallStable (key : T → K) (smallSort : List T → List T) (threshold : Nat) : Prop :=
  ∀ entries, entries.length ≤ threshold → ∀ wanted,
    (smallSort entries).filter (fun x => decide (key x = wanted)) =
      entries.filter (fun x => decide (key x = wanted))

theorem fallback_sorted (key : T → K) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List T)
    (events : List (RustRunDetection.Event T))
    (hp : SmallPerm smallSort smallThreshold) (hs : SmallSorted key smallSort smallThreshold)
    (hflag : (fallback smallSort minimum smallThreshold eager entries events).sorted = true) :
    ((fallback smallSort minimum smallThreshold eager entries events).output.take
      (fallback smallSort minimum smallThreshold eager entries events).length).Pairwise
        (fun a b => key a ≤ key b) := by
  cases eager with
  | false => simp [fallback] at hflag
  | true =>
      have hl := (hp _ (prefix_small_length entries smallThreshold)).length_eq
      have he : (smallSort (entries.take (min smallThreshold entries.length))).length =
          min smallThreshold entries.length := by
        simpa only [List.length_take, Nat.min_eq_left (Nat.min_le_right _ _)] using hl
      change ((smallSort (entries.take (min smallThreshold entries.length)) ++
        entries.drop (min smallThreshold entries.length)).take (min smallThreshold entries.length)).Pairwise _
      rw [take_append_length he]
      exact hs _ (prefix_small_length entries smallThreshold)

theorem create_sorted (key : T → K) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List T)
    (hp : SmallPerm smallSort smallThreshold) (hs : SmallSorted key smallSort smallThreshold)
    (hflag : (create (RustInsertionSort.keyLess key) smallSort minimum smallThreshold eager entries).sorted = true) :
    ((create (RustInsertionSort.keyLess key) smallSort minimum smallThreshold eager entries).output.take
      (create (RustInsertionSort.keyLess key) smallSort minimum smallThreshold eager entries).length).Pairwise
        (fun a b => key a ≤ key b) := by
  by_cases hscan : minimum ≤ entries.length
  · by_cases haccept : minimum ≤ (RustRunDetection.detect (RustInsertionSort.keyLess key) entries).length
    · rw [create_existing _ _ _ _ _ _ hscan haccept]
      dsimp only
      rw [take_append_length (RustRunDetection.orientedPrefix_length _ entries)]
      exact RustRunDetection.orientedPrefix_sorted key entries
    · simp only [create, hscan, ite_true, haccept, ite_false] at hflag ⊢
      exact fallback_sorted key smallSort minimum smallThreshold eager entries _ hp hs hflag
  · simp only [create, hscan, ite_false] at hflag ⊢
    exact fallback_sorted key smallSort minimum smallThreshold eager entries _ hp hs hflag

theorem fallback_filter_key (key : T → K) (wanted : K) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List T)
    (events : List (RustRunDetection.Event T)) (hs : SmallStable key smallSort smallThreshold) :
    (fallback smallSort minimum smallThreshold eager entries events).output.filter
      (fun x => decide (key x = wanted)) = entries.filter (fun x => decide (key x = wanted)) := by
  cases eager with
  | false => rfl
  | true =>
      simp only [fallback, ite_true, List.filter_append]
      rw [hs _ (prefix_small_length entries smallThreshold) wanted,
        ← List.filter_append, List.take_append_drop]

theorem create_filter_key (key : T → K) (wanted : K) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List T)
    (hs : SmallStable key smallSort smallThreshold) :
    (create (RustInsertionSort.keyLess key) smallSort minimum smallThreshold eager entries).output.filter
      (fun x => decide (key x = wanted)) = entries.filter (fun x => decide (key x = wanted)) := by
  unfold create
  dsimp only
  split
  · split
    · simp only [List.filter_append]
      rw [RustRunDetection.orientedPrefix_filter_key key wanted entries,
        ← List.filter_append, List.take_append_drop]
    · exact fallback_filter_key key wanted smallSort minimum smallThreshold eager entries _ hs
  · exact fallback_filter_key key wanted smallSort minimum smallThreshold eager entries _ hs

/-- An accepted whole-input run needs no property of the unused small-sort. -/
theorem create_existing_full_sorted (key : T → K) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List T)
    (hminimum : minimum ≤ entries.length)
    (hfull : (RustRunDetection.detect (RustInsertionSort.keyLess key) entries).length = entries.length) :
    (create (RustInsertionSort.keyLess key) smallSort minimum smallThreshold eager entries).output.Pairwise
      (fun a b => key a ≤ key b) := by
  rw [create_existing _ _ _ _ _ _ hminimum (by simpa only [hfull] using hminimum)]
  simpa only [hfull, List.drop_length, List.append_nil] using
    RustRunDetection.orientedPrefix_sorted key entries

end Keys

/-- No small-sort premise is needed when an existing run covers the input. -/
theorem create_existing_full_perm (less : T → T → Bool) (smallSort : List T → List T)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List T)
    (hminimum : minimum ≤ entries.length)
    (hfull : (RustRunDetection.detect less entries).length = entries.length) :
    (create less smallSort minimum smallThreshold eager entries).output.Perm entries := by
  rw [create_existing _ _ _ _ _ _ hminimum (by simpa only [hfull] using hminimum)]
  simpa only [hfull, List.drop_length, List.append_nil, List.take_length] using
    RustRunDetection.orientedPrefix_perm less entries

section Expressions

open RustAstAdapter (Expr)

def prepare (smallSort : List Expr → List Expr) (minimum smallThreshold : Nat)
    (eager : Bool) (entries : List Expr) : Result Expr :=
  create RustInsertionSortNormalize.less smallSort minimum smallThreshold eager entries

theorem prepare_existing_full_eq_sort (smallSort : List Expr → List Expr)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List Expr)
    (hminimum : minimum ≤ entries.length)
    (hfull : (RustRunDetection.detect RustInsertionSortNormalize.less entries).length = entries.length) :
    (prepare smallSort minimum smallThreshold eager entries).output =
      RustDebugFullNormalize.sort entries := by
  apply (RustDebugFullNormalize.sort_eq_of_sorted_perm entries _
    (create_existing_full_perm _ _ _ _ _ _ hminimum hfull) _).symm
  rw [RustInsertionSortNormalize.less_eq_keyLess] at hfull ⊢
  apply (create_existing_full_sorted RustDebugFullOrder.exprString smallSort
    minimum smallThreshold eager entries hminimum hfull).imp
  intro a b hab
  exact (RustDebugFullOrder.le_iff a b).mpr hab

def alternatives (smallSort : List Expr → List Expr) (minimum smallThreshold : Nat)
    (eager : Bool) (entries : List Expr) : List Expr :=
  RustVecDedup.run Expr.sameKind (prepare smallSort minimum smallThreshold eager entries).output

theorem alternatives_existing_full_eq (smallSort : List Expr → List Expr)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List Expr)
    (hminimum : minimum ≤ entries.length)
    (hfull : (RustRunDetection.detect RustInsertionSortNormalize.less entries).length = entries.length) :
    alternatives smallSort minimum smallThreshold eager entries = RustDebugFullNormalize.alternatives entries := by
  rw [alternatives, prepare_existing_full_eq_sort _ _ _ _ _ hminimum hfull,
    RustVecDedup.run_eq_dedupAdjacent]
  rfl

theorem alternatives_existing_full_existsUnique (smallSort : List Expr → List Expr)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List Expr)
    (hminimum : minimum ≤ entries.length)
    (hfull : (RustRunDetection.detect RustInsertionSortNormalize.less entries).length = entries.length)
    {x : Expr} (hx : x ∈ entries) :
    ∃! r, r ∈ alternatives smallSort minimum smallThreshold eager entries ∧ r.sameKind x = true := by
  rw [alternatives_existing_full_eq _ _ _ _ _ hminimum hfull]
  exact RustDebugKindRepresentatives.alternatives_existsUnique entries hx

theorem alternatives_existing_full_least_debug (smallSort : List Expr → List Expr)
    (minimum smallThreshold : Nat) (eager : Bool) (entries : List Expr)
    (hminimum : minimum ≤ entries.length)
    (hfull : (RustRunDetection.detect RustInsertionSortNormalize.less entries).length = entries.length)
    {r x : Expr} (hr : r ∈ alternatives smallSort minimum smallThreshold eager entries)
    (hx : x ∈ entries) (hk : r.sameKind x = true) :
    RustDebugFullOrder.exprString r ≤ RustDebugFullOrder.exprString x := by
  rw [alternatives_existing_full_eq _ _ _ _ _ hminimum hfull] at hr
  exact RustDebugKindRepresentatives.alternatives_least_debug entries hr hx hk

end Expressions

end RegexRel.RustDriftCreateRun
