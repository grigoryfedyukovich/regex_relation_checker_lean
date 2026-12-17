module

public import RegexRel.RustIntervals
public import RegexRel.RustAstAdapter

@[expose] public section

namespace RegexRel.RustCharsetNormalize

def NumericMember (ranges : List Interval) (value : Nat) : Prop :=
  ∃ interval ∈ ranges, interval.lo ≤ value ∧ value ≤ interval.hi

def Bounded (maximum : Nat) (ranges : List Interval) : Prop :=
  ∀ interval ∈ ranges, interval.lo ≤ interval.hi ∧ interval.hi ≤ maximum

def lexOrder (a b : Interval) : Bool :=
  decide (a.lo < b.lo ∨ a.lo = b.lo ∧ a.hi ≤ b.hi)

def sortIntervals (ranges : List Interval) : List Interval := ranges.mergeSort lexOrder

theorem sort_permutation (ranges : List Interval) : (sortIntervals ranges).Perm ranges :=
  List.mergeSort_perm ranges lexOrder

theorem sort_start_order (ranges : List Interval) :
    (sortIntervals ranges).Pairwise (fun a b => a.lo ≤ b.lo) := by
  have ordered : (sortIntervals ranges).Pairwise (fun a b => lexOrder a b = true) := by
    apply List.pairwise_mergeSort
    · intro a b c first second
      simp only [lexOrder, decide_eq_true_eq] at first second ⊢
      omega
    · intro a b
      simp only [lexOrder, Bool.or_eq_true, decide_eq_true_eq]
      omega
  apply ordered.imp
  intro a b relative
  simp only [lexOrder, decide_eq_true_eq] at relative
  omega

def saturatingSuccessor (maximum value : Nat) : Nat := min maximum (value + 1)

theorem adjacent_iff (maximum ending next : Nat) (bounded : next ≤ maximum) :
    next ≤ saturatingSuccessor maximum ending ↔ next ≤ ending + 1 := by
  simp [saturatingSuccessor, bounded]

/-- A reversed accumulator puts the Rust vector's last live interval at
the head. Each append or replacement is the source `push_merged` step. -/
def pushMerged (maximum : Nat) (accumulated : List Interval) (incoming : Interval) : List Interval :=
  match accumulated with
  | [] => [incoming]
  | last :: earlier =>
    if incoming.lo ≤ saturatingSuccessor maximum last.hi then
      ⟨last.lo, max last.hi incoming.hi⟩ :: earlier
    else incoming :: last :: earlier

def Backward (ranges : List Interval) : Prop :=
  ranges.Pairwise (fun later earlier => earlier.hi + 1 < later.lo)

theorem push_start_origin (maximum : Nat) (prior : List Interval) (incoming : Interval) :
    ∀ i ∈ pushMerged maximum prior incoming,
      i.lo = incoming.lo ∨ ∃ old ∈ prior, i.lo = old.lo := by
  intro interval membership
  cases prior with
  | nil =>
    have same : interval = incoming := by simpa [pushMerged] using membership
    exact .inl (congrArg Interval.lo same)
  | cons last earlier =>
    by_cases touch : incoming.lo ≤ saturatingSuccessor maximum last.hi
    · simp only [pushMerged, ite_eq_left touch] at membership
      rcases List.mem_cons.mp membership with rfl | member
      · exact .inr ⟨last, by simp, rfl⟩
      · exact .inr ⟨interval, List.mem_cons_of_mem _ member, rfl⟩
    · simp only [pushMerged, ite_eq_right touch] at membership
      rcases List.mem_cons.mp membership with rfl | member
      · exact .inl rfl
      · exact .inr ⟨interval, member, rfl⟩

private theorem numeric_cons (head : Interval) (tail : List Interval) (value : Nat) :
    NumericMember (head :: tail) value ↔
      (head.lo ≤ value ∧ value ≤ head.hi) ∨ NumericMember tail value := by
  constructor
  · rintro ⟨i, member, lower, upper⟩
    rcases List.mem_cons.mp member with rfl | inside
    · exact .inl ⟨lower, upper⟩
    · exact .inr ⟨i, inside, lower, upper⟩
  · rintro (⟨lower, upper⟩ | ⟨i, member, lower, upper⟩)
    · exact ⟨head, by simp, lower, upper⟩
    · exact ⟨i, List.mem_cons_of_mem _ member, lower, upper⟩

theorem push_merged_contract (maximum : Nat) (prior : List Interval) (incoming : Interval)
    (bounded : Bounded maximum prior) (separate : Backward prior)
    (ordered : incoming.lo ≤ incoming.hi) (fits : incoming.hi ≤ maximum)
    (starts : ∀ i ∈ prior, i.lo ≤ incoming.lo) :
    let after := pushMerged maximum prior incoming
    Bounded maximum after ∧ Backward after ∧
    ∀ value, NumericMember after value ↔
      NumericMember prior value ∨ (incoming.lo ≤ value ∧ value ≤ incoming.hi) := by
  cases prior with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · intro i member
      have same : i = incoming := List.mem_singleton.mp member
      exact same ▸ And.intro ordered fits
    · simp [pushMerged, Backward]
    · intro val
      simp [pushMerged, NumericMember]
  | cons last earlier =>
    dsimp only [pushMerged]
    have lastOrdered := bounded last (by simp)
    have startOrder := starts last (by simp)
    have threshold := adjacent_iff maximum last.hi incoming.lo (ordered.trans fits)
    obtain ⟨gaps, tailGaps⟩ := List.pairwise_cons.mp separate
    split
    next overlaps =>
      have touch := threshold.mp overlaps
      refine ⟨?_, List.pairwise_cons.mpr ⟨gaps, tailGaps⟩, ?_⟩
      · intro i member
        rcases List.mem_cons.mp member with rfl | old
        · exact ⟨by dsimp; omega, max_le lastOrdered.2 fits⟩
        · exact bounded i (List.mem_cons_of_mem _ old)
      · intro value
        simp only [numeric_cons]
        constructor
        · rintro (⟨lower, upper⟩ | old)
          · by_cases oldEnd : value ≤ last.hi
            · exact .inl (.inl ⟨lower, oldEnd⟩)
            · exact .inr ⟨by omega, by omega⟩
          · exact .inl (.inr old)
        · rintro ((⟨lower, upper⟩ | old) | ⟨lower, upper⟩)
          · exact .inl ⟨lower, upper.trans (Nat.le_max_left _ _)⟩
          · exact .inr old
          · exact .inl ⟨startOrder.trans lower, upper.trans (Nat.le_max_right _ _)⟩
    next apart =>
      have touch : last.hi + 1 < incoming.lo := Nat.lt_of_not_ge fun h => apart (threshold.mpr h)
      refine ⟨?_, List.pairwise_cons.mpr ⟨?_, separate⟩, ?_⟩
      · intro i member
        rcases List.mem_cons.mp member with rfl | old
        · exact ⟨ordered, fits⟩
        · exact bounded i old
      · intro older member
        rcases List.mem_cons.mp member with rfl | old
        · exact touch
        · exact (gaps older old).trans (lastOrdered.1.trans_lt (Nat.lt_of_succ_lt touch))
      · intro value
        rw [numeric_cons, or_comm]

private theorem merge_sorted (maximum : Nat) (todo prior : List Interval)
    (bounds : Bounded maximum todo) (sorted : todo.Pairwise (fun a b => a.lo ≤ b.lo))
    (bounded : Bounded maximum prior) (separate : Backward prior)
    (front : ∀ i ∈ prior, ∀ j ∈ todo, i.lo ≤ j.lo) :
    let after := todo.foldl (pushMerged maximum) prior
    Bounded maximum after ∧ Backward after ∧
      ∀ value, NumericMember after value ↔ NumericMember prior value ∨ NumericMember todo value := by
  induction todo generalizing prior with
  | nil => exact ⟨bounded, separate, by simp [NumericMember]⟩
  | cons first rest ih =>
    obtain ⟨ordered, fits⟩ := bounds first (by simp)
    obtain ⟨heads, sortedRest⟩ := List.pairwise_cons.mp sorted
    obtain ⟨valid, gaps, meaning⟩ := push_merged_contract maximum prior first bounded separate ordered fits
      (fun i member => front i member first (by simp))
    have onward : ∀ i ∈ pushMerged maximum prior first, ∀ j ∈ rest, i.lo ≤ j.lo := by
      intro i member j later
      rcases push_start_origin maximum prior first i member with head | ⟨old, seen, same⟩
      · exact head.symm ▸ heads j later
      · exact same.symm ▸ front old seen j (List.mem_cons_of_mem _ later)
    obtain ⟨allBounded, allGaps, allMeaning⟩ :=
      ih (pushMerged maximum prior first) (fun j member => bounds j (List.mem_cons_of_mem _ member))
        sortedRest valid gaps onward
    refine ⟨allBounded, allGaps, ?_⟩
    intro value
    change NumericMember (List.foldl (pushMerged maximum) (pushMerged maximum prior first) rest) value ↔ _
    rw [allMeaning, meaning, numeric_cons, or_assoc]

def normalizeIntervals (maximum : Nat) (ranges : List Interval) : List Interval :=
  ((sortIntervals ranges).foldl (pushMerged maximum) []).reverse

theorem normalize_intervals_contract (maximum : Nat) (ranges : List Interval)
    (inputs : Bounded maximum ranges) :
    Bounded maximum (normalizeIntervals maximum ranges) ∧
    RustIntervals.Normalized (normalizeIntervals maximum ranges) ∧
    ∀ value, NumericMember (normalizeIntervals maximum ranges) value ↔ NumericMember ranges value := by
  let sorted := sortIntervals ranges
  have permutation := sort_permutation ranges
  have ordered := sort_start_order ranges
  have valid : Bounded maximum sorted := fun i member => inputs i (permutation.mem_iff.mp member)
  obtain ⟨bounds, reversed, membership⟩ := merge_sorted maximum sorted [] valid ordered
    (by simp [Bounded]) (by simp [Backward]) (by simp)
  have allBounds : Bounded maximum (normalizeIntervals maximum ranges) := by
    intro i member
    exact bounds i (List.mem_reverse.mp member)
  refine ⟨allBounds, ⟨fun i member => (allBounds i member).1, ?_⟩, ?_⟩
  · rw [normalizeIntervals, List.pairwise_reverse]
    exact reversed
  · intro val
    unfold normalizeIntervals
    simp only [NumericMember, List.mem_reverse]
    change NumericMember (List.foldl (pushMerged maximum) [] sorted) val ↔ _
    rw [membership]
    simp only [NumericMember, List.not_mem_nil, false_and, exists_false, false_or, sorted, permutation.mem_iff]

def checked (maximum : Nat) (ranges : List Interval) (inputs : Bounded maximum ranges) :
    RustAstAdapter.CheckedSet :=
  ⟨normalizeIntervals maximum ranges, (normalize_intervals_contract maximum ranges inputs).2.1.wellFormed,
    (normalize_intervals_contract maximum ranges inputs).2.1.separated⟩

theorem checked_scalar_membership (maximum : Nat) (ranges : List Interval)
    (inputs : Bounded maximum ranges) (letter : Scalar) :
    RustIntervals.test (checked maximum ranges inputs).val letter = true ↔ NumericMember ranges letter.val := by
  have normal := (normalize_intervals_contract maximum ranges inputs).2.1
  exact (RustIntervals.containsRaw_iff _ _ normal.wellFormed normal.separated).trans
    ((normalize_intervals_contract maximum ranges inputs).2.2 letter.val)

namespace Controls

def mixed : List Interval := [⟨1, 4⟩, ⟨1, 4⟩, ⟨2, 3⟩, ⟨4, 8⟩, ⟨9, 9⟩, ⟨10, 11⟩, ⟨20, 21⟩]

theorem duplicates_containment_overlap_and_adjacency :
    normalizeIntervals 100 mixed =
      [⟨1, 11⟩, ⟨20, 21⟩] := by
  have ordered : mixed.Pairwise (fun a b => lexOrder a b = true) := by decide +kernel
  rw [normalizeIntervals, sortIntervals, List.mergeSort_of_pairwise ordered]
  decide +kernel

theorem preserves_surrogate_integer_storage :
    normalizeIntervals 0x10FFFF [⟨0xD7FF, 0xE000⟩] = [⟨0xD7FF, 0xE000⟩] ∧
    normalizeIntervals 0x10FFFF [⟨0xD800, 0xDFFF⟩] = [⟨0xD800, 0xDFFF⟩] := by
  simp [normalizeIntervals, sortIntervals, pushMerged]

end Controls

end RegexRel.RustCharsetNormalize
