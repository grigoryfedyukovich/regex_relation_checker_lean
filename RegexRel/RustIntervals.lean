module

public import RegexRel.Alphabet
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# The interval-vector membership adapter

`CharSet.contains` in Rust finds the insertion point for `start ≤ value` and
tests the upper endpoint of the preceding interval. This file models that
insertion point by its mathematical prefix, and proves the resulting test
equal to interval-union membership. The required interval invariant is stated
explicitly. Sorted starts alone do not suffice: an earlier, longer interval
could otherwise contain a value missed by its successor.

The prefix traversal is an executable reference for the partition-point
contract, not a claim about the instructions or running time of Rust's binary
search. `containsByIndex` exposes the same predecessor-index expression as the
Rust source. Scalars constrain query values, not every integer inside a stored
interval: a valid range can straddle the surrogate gap. Membership does not
silently clip a public character class to ASCII.
-/

namespace RegexRel.RustIntervals

/-- Every closed interval has ordered endpoints. -/
def WellFormed (intervals : List Interval) : Prop :=
  ∀ i ∈ intervals, i.lo ≤ i.hi

/-- Source order and non-overlap, sufficient for predecessor membership. -/
def Separated (intervals : List Interval) : Prop :=
  intervals.Pairwise (fun i j => i.hi < j.lo)

/-- The stronger nonadjacency invariant of normalized interval vectors. -/
def Normalized (intervals : List Interval) : Prop :=
  WellFormed intervals ∧ intervals.Pairwise (fun i j => i.hi + 1 < j.lo)

theorem Normalized.wellFormed {intervals : List Interval} (h : Normalized intervals) :
    WellFormed intervals := h.1

theorem Normalized.separated {intervals : List Interval} (h : Normalized intervals) :
    Separated intervals :=
  h.2.imp (fun h => by omega)

def startPrefix (intervals : List Interval) (value : Nat) : List Interval :=
  intervals.takeWhile (fun i => decide (i.lo ≤ value))

/-- Number of intervals before the `start > value` partition. -/
def partitionPoint (intervals : List Interval) (value : Nat) : Nat :=
  (startPrefix intervals value).length

/-- The last interval whose start precedes the value. -/
def predecessor (intervals : List Interval) (value : Nat) : Option Interval :=
  (startPrefix intervals value).getLast?

def containsRaw (intervals : List Interval) (value : Nat) : Bool :=
  match predecessor intervals value with
  | none => false
  | some i => decide (value ≤ i.hi)

/-- Scalar membership, without an alphabet-policy parameter. -/
def test (intervals : List Interval) (c : Scalar) : Bool :=
  containsRaw intervals c.val

theorem predecessor_mem {intervals : List Interval} {value : Nat} {i : Interval}
    (h : predecessor intervals value = some i) : i ∈ intervals ∧ i.lo ≤ value := by
  have hm : i ∈ startPrefix intervals value := List.mem_of_getLast? h
  refine ⟨List.takeWhile_subset _ hm, ?_⟩
  exact of_decide_eq_true ((List.all_eq_true.mp (List.all_takeWhile)) i hm)

theorem predecessor_cons (i : Interval) (intervals : List Interval) (value : Nat)
    (h : i.lo ≤ value) :
    predecessor (i :: intervals) value =
      some ((predecessor intervals value).getD i) := by
  simp [predecessor, startPrefix, h, List.getLast?_cons]

theorem predecessor_cons_above (i : Interval) (intervals : List Interval) (value : Nat)
    (h : value < i.lo) : predecessor (i :: intervals) value = none := by
  simp [predecessor, startPrefix, Nat.not_le_of_gt h]

theorem containsRaw_sound (intervals : List Interval) (value : Nat)
    (h : containsRaw intervals value = true) :
    ∃ i ∈ intervals, i.lo ≤ value ∧ value ≤ i.hi := by
  unfold containsRaw at h
  cases hp : predecessor intervals value with
  | none => simp [hp] at h
  | some i =>
      have hi := predecessor_mem hp
      exact ⟨i, hi.1, hi.2, of_decide_eq_true (by simpa [hp] using h)⟩

/-- If no predecessor exists, no interval in an ordered vector starts before
the query. The endpoint invariant ensures that separation also orders starts. -/
theorem predecessor_none (intervals : List Interval) (value : Nat)
    (hw : WellFormed intervals) (hs : Separated intervals)
    (h : predecessor intervals value = none) :
    ∀ i ∈ intervals, value < i.lo := by
  cases intervals with
  | nil => simp
  | cons first rest =>
      have hf : value < first.lo := by
        by_contra hnot
        have hlo : first.lo ≤ value := by omega
        rw [predecessor_cons first rest value hlo] at h
        cases h
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hf
      · have hfwell := hw first (by simp)
        have hsep := (List.pairwise_cons.mp hs).1 i hi
        omega

/-- The predecessor test is complete exactly under the stated vector
invariant; it does not presume any alphabet clipping. -/
theorem containsRaw_complete (intervals : List Interval) (value : Nat)
    (hw : WellFormed intervals) (hs : Separated intervals)
    (h : ∃ i ∈ intervals, i.lo ≤ value ∧ value ≤ i.hi) :
    containsRaw intervals value = true := by
  induction intervals with
  | nil => simp at h
  | cons first rest ih =>
      have hwrest : WellFormed rest := fun i hi => hw i (by simp [hi])
      have hsrest : Separated rest := (List.pairwise_cons.mp hs).2
      have hlo : first.lo ≤ value := by
        rcases h with ⟨i, hi, hil, _⟩
        rcases List.mem_cons.mp hi with rfl | hi
        · exact hil
        · have hfwell := hw first (by simp)
          have hsep := (List.pairwise_cons.mp hs).1 i hi
          omega
      unfold containsRaw
      rw [predecessor_cons first rest value hlo]
      cases hp : predecessor rest value with
      | none =>
          simp only [Option.getD_none, decide_eq_true_eq]
          rcases h with ⟨i, hi, hil, hih⟩
          rcases List.mem_cons.mp hi with rfl | hi
          · exact hih
          · have := predecessor_none rest value hwrest hsrest hp i hi
            omega
      | some last =>
          simp only [Option.getD_some, decide_eq_true_eq]
          have hlast := predecessor_mem hp
          have htail : ∃ i ∈ rest, i.lo ≤ value ∧ value ≤ i.hi := by
            rcases h with ⟨i, hi, hil, hih⟩
            rcases List.mem_cons.mp hi with rfl | hi
            · have hsep := (List.pairwise_cons.mp hs).1 last hlast.1
              omega
            · exact ⟨i, hi, hil, hih⟩
          have hresult := ih hwrest hsrest htail
          simpa [containsRaw, hp] using hresult

theorem containsRaw_iff (intervals : List Interval) (value : Nat)
    (hw : WellFormed intervals) (hs : Separated intervals) :
    containsRaw intervals value = true ↔
      ∃ i ∈ intervals, i.lo ≤ value ∧ value ≤ i.hi :=
  ⟨containsRaw_sound intervals value, containsRaw_complete intervals value hw hs⟩

theorem test_iff (intervals : List Interval) (c : Scalar)
    (hw : WellFormed intervals) (hs : Separated intervals) :
    test intervals c = true ↔ ∃ i ∈ intervals, i.contains c = true := by
  simpa only [test, Interval.contains_iff] using containsRaw_iff intervals c.val hw hs

theorem test_normalized_iff (intervals : List Interval) (c : Scalar)
    (h : Normalized intervals) :
    test intervals c = true ↔ ∃ i ∈ intervals, i.contains c = true :=
  test_iff intervals c h.wellFormed h.separated

@[simp] theorem test_empty (c : Scalar) : test [] c = false := rfl

@[simp] theorem test_singleton (i : Interval) (c : Scalar) :
    test [i] c = i.contains c := by
  by_cases h : i.lo ≤ c.val
  · simp [test, containsRaw, predecessor, startPrefix, h,
      Interval.contains]
  · simp [test, containsRaw, predecessor, startPrefix, h,
      Interval.contains]

/-! ## The exact predecessor-index expression -/

theorem partitionPoint_le (intervals : List Interval) (value : Nat) :
    partitionPoint intervals value ≤ intervals.length :=
  (List.takeWhile_prefix _).length_le

theorem predecessor_eq_getElem (intervals : List Interval) (value : Nat)
    (h : 0 < partitionPoint intervals value) :
    predecessor intervals value = intervals[partitionPoint intervals value - 1]? := by
  have hindex : partitionPoint intervals value - 1 < (startPrefix intervals value).length := by
    change partitionPoint intervals value - 1 < partitionPoint intervals value
    omega
  have hprefix : startPrefix intervals value <+: intervals := List.takeWhile_prefix _
  rw [predecessor, List.getLast?_eq_getElem?]
  change (startPrefix intervals value)[partitionPoint intervals value - 1]? =
    intervals[partitionPoint intervals value - 1]?
  rw [List.getElem?_eq_getElem hindex,
    List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hindex hprefix.length_le)]
  exact congrArg some (hprefix.getElem hindex)

/-- Total reference for the source's guarded predecessor array access.
The partition-point theorem supplies the in-bounds condition. -/
def containsByIndex (intervals : List Interval) (value insertion : Nat) : Bool :=
  if insertion = 0 then false
  else match intervals[insertion - 1]? with
    | none => false
    | some i => decide (value ≤ i.hi)

theorem containsByIndex_eq (intervals : List Interval) (value : Nat) :
    containsByIndex intervals value (partitionPoint intervals value) =
      containsRaw intervals value := by
  by_cases h : partitionPoint intervals value = 0
  · have hp : startPrefix intervals value = [] := List.length_eq_zero_iff.mp h
    simp [containsByIndex, h, containsRaw, predecessor, hp]
  · simp only [containsByIndex, h, ↓reduceIte, containsRaw,
      predecessor_eq_getElem intervals value (by omega)]

/-- Any partition implementation satisfying this cut contract returns the
same insertion index. This is the source-library boundary, independent of the
linear reference traversal's runtime. -/
theorem partitionPoint_of_split (before after : List Interval) (value : Nat)
    (hbefore : ∀ i ∈ before, i.lo ≤ value)
    (hafter : ∀ i ∈ after, value < i.lo) :
    partitionPoint (before ++ after) value = before.length := by
  have hb : ∀ i ∈ before, decide (i.lo ≤ value) = true := by
    intro i hi
    exact decide_eq_true (hbefore i hi)
  have ha : after.takeWhile (fun i => decide (i.lo ≤ value)) = [] := by
    cases after with
    | nil => rfl
    | cons i rest =>
        simp [Nat.not_le_of_gt (hafter i (by simp))]
  simp [partitionPoint, startPrefix, List.takeWhile_append_of_pos hb, ha]

/-! ## Scalar-safe interval boundaries (Rust Fix04)

The source adds both Unicode gap boundaries before sorting and deduplicating
the interval starts and one-past-ends. The finite set below abstracts precisely
that boundary content. Selecting its greatest element at most a matched scalar
gives a scalar representative with the same membership in every input class.
This theorem is independent of the ordering/normalization of interval vectors;
`representative_preserves_test` then connects it to predecessor membership.
-/

def rawBoundaries (sets : List (List Interval)) : List Nat :=
  0xD800 :: 0xE000 :: sets.flatten.flatMap (fun i => [i.lo, i.hi + 1])

def boundaries (sets : List (List Interval)) : Finset Nat :=
  (rawBoundaries sets).toFinset

theorem surrogate_start_mem (sets : List (List Interval)) :
    0xD800 ∈ boundaries sets := by simp [boundaries, rawBoundaries]

theorem surrogate_end_mem (sets : List (List Interval)) :
    0xE000 ∈ boundaries sets := by simp [boundaries, rawBoundaries]

theorem interval_start_mem {sets : List (List Interval)} {is : List Interval} {i : Interval}
    (his : is ∈ sets) (hi : i ∈ is) : i.lo ∈ boundaries sets := by
  simp only [boundaries, List.mem_toFinset, rawBoundaries, List.mem_cons]
  right; right
  exact List.mem_flatMap.mpr ⟨i, List.mem_flatten.mpr ⟨is, his, hi⟩, by simp⟩

theorem interval_end_succ_mem {sets : List (List Interval)} {is : List Interval} {i : Interval}
    (his : is ∈ sets) (hi : i ∈ is) : i.hi + 1 ∈ boundaries sets := by
  simp only [boundaries, List.mem_toFinset, rawBoundaries, List.mem_cons]
  right; right
  exact List.mem_flatMap.mpr ⟨i, List.mem_flatten.mpr ⟨is, his, hi⟩, by simp⟩

def eligible (sets : List (List Interval)) (value : Nat) : Finset Nat :=
  (boundaries sets).filter (fun n => n ≤ value)

def representativeRaw (sets : List (List Interval)) (value : Nat) : Option Nat :=
  if h : (eligible sets value).Nonempty then some ((eligible sets value).max' h) else none

/-- The boundary content retained by `representative_chars`: valid scalars
accepted by at least one input set. Source sorting determines iteration order. -/
def representatives (sets : List (List Interval)) : Finset Nat :=
  (boundaries sets).filter (fun n =>
    IsScalar n ∧ sets.any (fun is => containsRaw is n) = true)

theorem representativeRaw_spec {sets : List (List Interval)} {value r : Nat}
    (h : representativeRaw sets value = some r) :
    r ∈ boundaries sets ∧ r ≤ value ∧
      ∀ b ∈ boundaries sets, b ≤ value → b ≤ r := by
  unfold representativeRaw at h
  split at h
  next hn =>
    have hr := Option.some.inj h
    have hm := Finset.mem_filter.mp (Finset.max'_mem (eligible sets value) hn)
    refine ⟨hr ▸ hm.1, hr ▸ hm.2, ?_⟩
    intro b hb hle
    rw [← hr]
    exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hb, hle⟩)
  next => cases h

/-- A valid queried scalar cannot be assigned a surrogate representative,
because the first post-gap scalar is itself an available boundary. -/
theorem representativeRaw_isScalar {sets : List (List Interval)} {value r : Nat}
    (hv : IsScalar value) (h : representativeRaw sets value = some r) : IsScalar r := by
  obtain ⟨_, hrle, hgreatest⟩ := representativeRaw_spec h
  rcases hv with ⟨hbound, hbelow | habove⟩
  · exact ⟨by omega, Or.inl (by omega)⟩
  · have := hgreatest 0xE000 (surrogate_end_mem sets) (by omega)
    exact ⟨by omega, Or.inr (by omega)⟩

theorem representativeRaw_exists {sets : List (List Interval)} {is : List Interval}
    {i : Interval} {value : Nat} (his : is ∈ sets) (hi : i ∈ is)
    (hlo : i.lo ≤ value) : ∃ r, representativeRaw sets value = some r := by
  have hn : (eligible sets value).Nonempty :=
    ⟨i.lo, Finset.mem_filter.mpr ⟨interval_start_mem his hi, hlo⟩⟩
  simp [representativeRaw, hn]

/-- Starts and one-past-ends determine interval membership throughout a cell. -/
theorem representative_preserves_interval {sets : List (List Interval)} {is : List Interval}
    {i : Interval} {value r : Nat} (his : is ∈ sets) (hi : i ∈ is)
    (h : representativeRaw sets value = some r) :
    (i.lo ≤ r ∧ r ≤ i.hi) ↔ (i.lo ≤ value ∧ value ≤ i.hi) := by
  obtain ⟨_, hrle, hgreatest⟩ := representativeRaw_spec h
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨by omega, ?_⟩
    by_contra hout
    have := hgreatest (i.hi + 1) (interval_end_succ_mem his hi) (by omega)
    omega
  · rintro ⟨hlo, hhi⟩
    have := hgreatest i.lo (interval_start_mem his hi) hlo
    omega

theorem representative_preserves_test {sets : List (List Interval)} {is : List Interval}
    {value r : Scalar} (his : is ∈ sets) (hw : WellFormed is) (hs : Separated is)
    (h : representativeRaw sets value.val = some r.val) : test is r = test is value := by
  apply Bool.eq_iff_iff.mpr
  rw [test_iff is r hw hs, test_iff is value hw hs]
  constructor <;> rintro ⟨i, hi, hm⟩
  · exact ⟨i, hi, (Interval.contains_iff i value).mpr
      ((representative_preserves_interval his hi h).mp ((Interval.contains_iff i r).mp hm))⟩
  · exact ⟨i, hi, (Interval.contains_iff i r).mpr
      ((representative_preserves_interval his hi h).mpr ((Interval.contains_iff i value).mp hm))⟩

/-- Every admitted scalar has a valid, no-larger boundary representative with
the same entire input-class signature. This closes the gap exposed by a class
crossing the surrogate range, or one whose raw start is a surrogate. -/
theorem matched_scalar_has_representative (sets : List (List Interval)) (value : Scalar)
    (hw : ∀ is ∈ sets, WellFormed is) (hs : ∀ is ∈ sets, Separated is)
    (hmatch : ∃ is ∈ sets, test is value = true) :
    ∃ r : Scalar, representativeRaw sets value.val = some r.val ∧
      r.val ≤ value.val ∧ ∀ is ∈ sets, test is r = test is value := by
  obtain ⟨is, his, htest⟩ := hmatch
  obtain ⟨i, hi, himem⟩ := (test_iff is value (hw is his) (hs is his)).mp htest
  obtain ⟨r, hr⟩ := representativeRaw_exists his hi ((Interval.contains_iff i value).mp himem).1
  let scalar : Scalar := ⟨r, representativeRaw_isScalar value.property hr⟩
  refine ⟨scalar, hr, (representativeRaw_spec hr).2.1, ?_⟩
  intro js hjs
  exact representative_preserves_test hjs (hw js hjs) (hs js hjs) hr

theorem representatives_complete (sets : List (List Interval)) (value : Scalar)
    (hw : ∀ is ∈ sets, WellFormed is) (hs : ∀ is ∈ sets, Separated is)
    (hmatch : ∃ is ∈ sets, test is value = true) :
    ∃ r : Scalar, r.val ∈ representatives sets ∧ r.val ≤ value.val ∧
      ∀ is ∈ sets, test is r = test is value := by
  obtain ⟨r, hr, hle, hsignature⟩ := matched_scalar_has_representative sets value hw hs hmatch
  refine ⟨r, ?_, hle, hsignature⟩
  apply Finset.mem_filter.mpr
  refine ⟨(representativeRaw_spec hr).1, r.property, ?_⟩
  obtain ⟨is, his, hm⟩ := hmatch
  apply List.any_eq_true.mpr
  exact ⟨is, his, (hsignature is his).trans hm⟩

/-- The one-past-end boundary supplies a following cell boundary even when the
matched interval reaches the last Unicode scalar. Arithmetic here is `Nat`;
source safety additionally uses its `u32` endpoint bound. -/
theorem matched_value_has_later_boundary (sets : List (List Interval)) (value : Nat)
    (hmatch : ∃ is ∈ sets, ∃ i ∈ is, i.lo ≤ value ∧ value ≤ i.hi) :
    ∃ b ∈ boundaries sets, value < b := by
  obtain ⟨is, his, i, hi, _, hhi⟩ := hmatch
  exact ⟨i.hi + 1, interval_end_succ_mem his hi, by omega⟩

/-! ## The least scalar of an interval vector

This is the lower-endpoint repair used by the abstraction minimum and, after
Fix04, portfolio shortest-path transitions. An interval beginning inside the
surrogate gap first tries U+E000. A surrogate-only interval supplies no symbol,
so `findSome?` continues to later intervals rather than dropping the edge.
-/

def scalarLower (start : Nat) : Nat :=
  if 0xD800 ≤ start ∧ start ≤ 0xDFFF then 0xE000 else start

theorem scalarLower_ge (start : Nat) : start ≤ scalarLower start := by
  unfold scalarLower
  split <;> omega

theorem scalarLower_le (start value : Nat) (hvalue : IsScalar value)
    (hstart : start ≤ value) : scalarLower start ≤ value := by
  rcases hvalue with ⟨_, hbefore | hafter⟩ <;> unfold scalarLower <;> split <;> omega

theorem scalarLower_isScalar (start : Nat) (h : start ≤ 0x10FFFF) :
    IsScalar (scalarLower start) := by
  unfold scalarLower IsScalar
  split <;> omega

def intervalMinimum (i : Interval) : Option Nat :=
  let lower := scalarLower i.lo
  if IsScalar lower ∧ lower ≤ i.hi then some lower else none

theorem intervalMinimum_some {i : Interval} {n : Nat}
    (h : intervalMinimum i = some n) :
    IsScalar n ∧ i.lo ≤ n ∧ n ≤ i.hi ∧
      ∀ c : Scalar, i.lo ≤ c.val → n ≤ c.val := by
  unfold intervalMinimum at h
  dsimp only at h
  split at h
  next hvalid =>
    have heq := Option.some.inj h
    subst n
    exact ⟨hvalid.1, scalarLower_ge i.lo, hvalid.2,
      fun c hc => scalarLower_le i.lo c.val c.property hc⟩
  next => cases h

theorem intervalMinimum_exists (i : Interval) (c : Scalar)
    (h : i.contains c = true) : ∃ n, intervalMinimum i = some n := by
  have hm := (Interval.contains_iff i c).mp h
  have hlo : IsScalar (scalarLower i.lo) :=
    scalarLower_isScalar i.lo (Nat.le_trans hm.1 c.property.1)
  have hcap : scalarLower i.lo ≤ i.hi :=
    Nat.le_trans (scalarLower_le i.lo c.val c.property hm.1) hm.2
  exact ⟨scalarLower i.lo, by simp [intervalMinimum, hlo, hcap]⟩

theorem intervalMinimum_none_iff (i : Interval) :
    intervalMinimum i = none ↔ ∀ c : Scalar, i.contains c = false := by
  constructor
  · intro h c
    cases hm : i.contains c with
    | false => rfl
    | true =>
        obtain ⟨n, hn⟩ := intervalMinimum_exists i c hm
        rw [h] at hn
        cases hn
  · intro h
    cases hm : intervalMinimum i with
    | none => rfl
    | some n =>
        obtain ⟨hn, hlo, hhi, _⟩ := intervalMinimum_some hm
        have hadmits : i.contains ⟨n, hn⟩ = true :=
          (Interval.contains_iff i ⟨n, hn⟩).mpr ⟨hlo, hhi⟩
        rw [h] at hadmits
        contradiction

def minimumRaw (intervals : List Interval) : Option Nat :=
  intervals.findSome? intervalMinimum

theorem minimumRaw_sound {intervals : List Interval} {n : Nat}
    (h : minimumRaw intervals = some n) :
    IsScalar n ∧ ∃ i ∈ intervals, i.lo ≤ n ∧ n ≤ i.hi := by
  obtain ⟨i, hi, hm⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨hn, hlo, hhi, _⟩ := intervalMinimum_some hm
  exact ⟨hn, i, hi, hlo, hhi⟩

theorem minimumRaw_none_iff (intervals : List Interval)
    (hw : WellFormed intervals) (hs : Separated intervals) :
    minimumRaw intervals = none ↔ ∀ c : Scalar, test intervals c = false := by
  rw [minimumRaw, List.findSome?_eq_none_iff]
  constructor
  · intro h c
    cases ht : test intervals c with
    | false => rfl
    | true =>
        obtain ⟨i, hi, hm⟩ := (test_iff intervals c hw hs).mp ht
        have := (intervalMinimum_none_iff i).mp (h i hi) c
        rw [this] at hm
        contradiction
  · intro h i hi
    apply (intervalMinimum_none_iff i).mpr
    intro c
    cases hm : i.contains c with
    | false => rfl
    | true =>
        have ht := (test_iff intervals c hw hs).mpr ⟨i, hi, hm⟩
        rw [h] at ht
        contradiction

theorem minimumRaw_le (intervals : List Interval) (hs : Separated intervals)
    {n : Nat} (h : minimumRaw intervals = some n) (c : Scalar)
    (hc : ∃ i ∈ intervals, i.contains c = true) : n ≤ c.val := by
  induction intervals with
  | nil => simp [minimumRaw] at h
  | cons first rest ih =>
      cases hm : intervalMinimum first with
      | none =>
          have hrest : minimumRaw rest = some n := by
            simpa [minimumRaw, List.findSome?_cons, hm] using h
          have hcmem : ∃ i ∈ rest, i.contains c = true := by
            obtain ⟨i, hi, hitest⟩ := hc
            rcases List.mem_cons.mp hi with heq | hi
            · subst i
              rw [(intervalMinimum_none_iff first).mp hm c] at hitest
              contradiction
            · exact ⟨i, hi, hitest⟩
          exact ih (List.pairwise_cons.mp hs).2 hrest hcmem
      | some m =>
          have hmn : m = n := by simpa [minimumRaw, List.findSome?_cons, hm] using h
          subst n
          obtain ⟨_, _, hmhi, hmin⟩ := intervalMinimum_some hm
          obtain ⟨i, hi, hitest⟩ := hc
          rcases List.mem_cons.mp hi with heq | hi
          · subst i
            exact hmin c ((Interval.contains_iff first c).mp hitest).1
          · have hsep := (List.pairwise_cons.mp hs).1 i hi
            have hleft := ((Interval.contains_iff i c).mp hitest).1
            omega

/-- The actual first-successful-interval scan returns a member no larger than
every scalar member of the class. The character order is scalar-value order. -/
theorem minimumRaw_correct (intervals : List Interval)
    (hw : WellFormed intervals) (hs : Separated intervals)
    {n : Nat} (h : minimumRaw intervals = some n) :
    ∃ c : Scalar, c.val = n ∧ test intervals c = true ∧
      ∀ d : Scalar, test intervals d = true → c.val ≤ d.val := by
  obtain ⟨hn, i, hi, hlo, hhi⟩ := minimumRaw_sound h
  let c : Scalar := ⟨n, hn⟩
  refine ⟨c, rfl, ?_, ?_⟩
  · exact (test_iff intervals c hw hs).mpr
      ⟨i, hi, (Interval.contains_iff i c).mpr ⟨hlo, hhi⟩⟩
  · intro d hd
    exact minimumRaw_le intervals hs h d ((test_iff intervals d hw hs).mp hd)

end RegexRel.RustIntervals
