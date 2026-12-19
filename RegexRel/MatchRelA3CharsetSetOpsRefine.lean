module

public import RegexRel.MatchRelA3CharsetSetOpsImage

@[expose] public section

namespace RegexRel.MatchRelA3Charset

open RustCharsetPrimitives (u32Max)
open RustCharsetNormalize (Bounded NumericMember)
open RustIntervals (Normalized)

theorem pinned_intersection_emit (a b : Interval) (later : List Interval) :
    pinnedIntersect.emit a b later = RustCharsetIntersection.emit a b later := by
  simp [IntersectProgram.emit, IntersectProgram.span, pinnedIntersect, BoundField.read,
    RustCharsetIntersection.emit, RustCharsetIntersection.common]

theorem pinned_intersection_walk (left right : List Interval) :
    pinnedIntersect.walk left right = RustCharsetIntersection.intersect left right := by
  cases left with
  | nil => simp only [IntersectProgram.walk, RustCharsetIntersection.intersect]
  | cons a as =>
    cases right with
    | nil => simp only [IntersectProgram.walk, RustCharsetIntersection.intersect]
    | cons b bs =>
      have branch : pinnedIntersect.advanceLeft a b = decide (a.hi < b.hi) := rfl
      simp only [IntersectProgram.walk, RustCharsetIntersection.intersect, branch, decide_eq_true_eq,
        pinned_intersection_emit]
      split
      · rw [pinned_intersection_walk as (b :: bs)]
      · rw [pinned_intersection_walk (a :: as) bs]
termination_by left.length + right.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

theorem pinned_intersect_exact (left right : List Interval)
    (leftFits : left.length < 2^64) (rightFits : right.length < 2^64) :
    pinnedIntersect.execute left right = .ok (RustCharsetIntersection.intersect left right) := by
  rw [IntersectProgram.execute, ite_eq_left ⟨leftFits, rightFits⟩, pinned_intersection_walk]

/-- The captured guard proves that the u32 predecessor cannot underflow,
and that Interval::new receives an ordered prefix. -/
theorem subtract_cut_safe (cursor low : Nat) (take : cursor < low) :
    1 ≤ low ∧ cursor ≤ low - 1 := by omega

theorem pinned_cut_exact (cursor low : Nat) :
    pinnedSubtract.cut cursor low = .ok (if cursor < low then [⟨cursor, low - 1⟩] else []) := by
  by_cases take : cursor < low
  · obtain ⟨positive, ordered⟩ := subtract_cut_safe cursor low take
    simp [SubtractProgram.cut, pinnedSubtract, take, positive, ordered]
  · simp [SubtractProgram.cut, take]

theorem pinned_subtract_scan (ceiling ending cursor : Nat) (removed : List Interval) :
    pinnedSubtract.scan ceiling ending cursor removed =
      .ok (RustCharsetSubtract.scan ceiling ending cursor removed) := by
  induction removed generalizing cursor with
  | nil => rfl
  | cons rem tail ih =>
    simp only [SubtractProgram.scan, RustCharsetSubtract.scan, BoundField.read,
      show pinnedSubtract.removedLower = .lower by rfl, show pinnedSubtract.removedUpper = .upper by rfl,
      show pinnedSubtract.saturatingAddend = 1 by rfl, pinned_cut_exact,
      RustCharsetNormalize.saturatingSuccessor]
    by_cases missed : rem.hi < cursor ∨ ending < rem.lo
    · simpa only [ite_eq_left missed] using ih cursor
    · rw [ite_eq_right missed, ite_eq_right missed]
      let next := max cursor (min ceiling (rem.hi + 1))
      by_cases crossing : ending < next
      · have stopped : SubtractProgram.tail next ending = [] := by
          simp [SubtractProgram.tail, Nat.not_le_of_gt crossing]
        have past : ending < max cursor (min ceiling (rem.hi + 1)) := crossing
        have finalEmpty : SubtractProgram.tail (max cursor (min ceiling (rem.hi + 1))) ending = [] := stopped
        by_cases take : cursor < rem.lo <;>
          simp [past, finalEmpty, take, Bind.bind, Except.bind, Pure.pure, Except.pure]
      · have live : ¬ ending < max cursor (min ceiling (rem.hi + 1)) := crossing
        by_cases take : cursor < rem.lo <;>
          simp [live, take, ih, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem pinned_subtract_exact (source remove : List Interval) :
    pinnedSubtract.execute source remove = .ok (RustCharsetSubtract.subtract u32Max source remove) := by
  have packed : (source.mapM (fun i => pinnedSubtract.scan u32Max i.hi i.lo remove)) =
      .ok (source.map (fun i => RustCharsetSubtract.scan u32Max i.hi i.lo remove)) := by
    induction source with
    | nil => rfl
    | cons first rest ih =>
      rw [List.mapM_cons, ih, pinned_subtract_scan]
      rfl
  simp only [SubtractProgram.execute, show pinnedSubtract.initial = .lower by rfl,
    show pinnedSubtract.sourceEnd = .upper by rfl, BoundField.read, packed, Bind.bind, Except.bind,
    Pure.pure, Except.pure, RustCharsetSubtract.subtract, List.flatMap]

theorem captured_clip_exact (mode : Alphabet) (ranges : List Interval)
    (fits : ranges.length < 2^64) :
    clippedCaptured pinnedIntersect mode ranges = .ok (RustCharsetAlphabet.clipped mode ranges) := by
  rw [clippedCaptured, pinned_domain_exact, RustCharsetAlphabet.clipped]
  apply pinned_intersect_exact _ _ fits
  cases mode <;> decide

theorem captured_complement_exact (mode : Alphabet) (ranges : List Interval) :
    complementCaptured pinnedSubtract mode ranges = .ok (RustCharsetAlphabet.complement mode ranges) := by
  rw [complementCaptured, pinned_domain_exact, RustCharsetAlphabet.complement, pinned_subtract_exact]

theorem alphabet_excludes_gap (mode : Alphabet) (value : Nat)
    (gap : 0xD800 ≤ value ∧ value ≤ 0xDFFF) :
    ¬ NumericMember (RustCharsetPrimitives.alphabetIntervals mode) value := by
  cases mode <;> simp [RustCharsetPrimitives.alphabetIntervals, NumericMember]
  all_goals omega

theorem captured_clip_membership (mode : Alphabet) (ranges : List Interval)
    (fits : ranges.length < 2^64) (bounded : Bounded u32Max ranges) (ordered : Normalized ranges) :
    ∃ out, clippedCaptured pinnedIntersect mode ranges = .ok out ∧ Bounded u32Max out ∧ Normalized out ∧
      (∀ letter, RustIntervals.test out letter =
        (mode.admits letter && RustIntervals.test ranges letter)) ∧
      ∀ value, 0xD800 ≤ value → value ≤ 0xDFFF → ¬ NumericMember out value := by
  obtain ⟨bounds, normal, test⟩ := RustCharsetAlphabet.clipped_contract mode ranges bounded ordered
  obtain ⟨_, _, _, _, _, members⟩ := RustCharsetIntersection.intersection_result u32Max
    ranges (RustCharsetPrimitives.alphabetIntervals mode) bounded (RustCharsetAlphabet.alphabet_bounded mode)
    ordered (RustCharsetPrimitives.universe_exact mode).1
  refine ⟨_, captured_clip_exact mode ranges fits, bounds, normal, test, ?_⟩
  intro value lower upper present
  exact alphabet_excludes_gap mode value ⟨lower, upper⟩ ((members value).mp present).2

theorem captured_complement_membership (mode : Alphabet) (ranges : List Interval)
    (bounded : Bounded u32Max ranges) (ordered : Normalized ranges) :
    ∃ out, complementCaptured pinnedSubtract mode ranges = .ok out ∧ Bounded u32Max out ∧ Normalized out ∧
      (∀ letter, RustIntervals.test out letter =
        (mode.admits letter && !RustIntervals.test ranges letter)) ∧
      ∀ value, 0xD800 ≤ value → value ≤ 0xDFFF → ¬ NumericMember out value := by
  obtain ⟨bounds, normal, test⟩ := RustCharsetAlphabet.complement_contract mode ranges bounded ordered
  obtain ⟨_, _, _, members⟩ := RustCharsetSubtract.subtract_numeric u32Max
    (RustCharsetPrimitives.alphabetIntervals mode) ranges (RustCharsetAlphabet.alphabet_headroom mode)
    bounded (RustCharsetPrimitives.universe_exact mode).1 ordered
  refine ⟨_, captured_complement_exact mode ranges, bounds, normal, test, ?_⟩
  intro value lower upper present
  exact alphabet_excludes_gap mode value ⟨lower, upper⟩ ((members value).mp present).1

/-- Each normalized row uses a distinct bounded low endpoint. This
discharges the machine-width premise for clipping and adjacent class unions. -/
theorem normalized_interval_count (ranges : List Interval)
    (bounds : Bounded u32Max ranges) (normal : Normalized ranges) :
    ranges.length ≤ 2^32 := by
  let keys := ranges.map Interval.lo
  have ordered : keys.Pairwise (· < ·) := by
    apply List.pairwise_map.mpr
    apply normal.2.imp_of_mem
    intro a b ha _ gap
    exact ((bounds a ha).1).trans_lt (by omega)
  have unique : keys.Nodup := ordered.imp Nat.ne_of_lt
  have contained : keys.toFinset ⊆ Finset.range (2^32) := by
    intro value present
    obtain ⟨i, member, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp present)
    rw [Finset.mem_range]
    have fit := (bounds i member).2
    unfold u32Max at fit
    exact ((bounds i member).1.trans fit).trans_lt (by decide)
  have count := Finset.card_le_card contained
  rw [List.toFinset_card_of_nodup unique, Finset.card_range] at count
  simpa [keys] using count

theorem bounded_class_accumulate (items : List (List Interval)) (initial : List Interval)
    (ready : Bounded u32Max initial ∧ Normalized initial)
    (admitted : ∀ item ∈ items, Bounded u32Max item ∧ Normalized item) :
    let result := items.foldl (RustCharsetUnion.union u32Max) initial
    ClassProgram.accumulate pinnedUnion initial items = .ok result ∧
      Bounded u32Max result ∧ Normalized result := by
  induction items generalizing initial with
  | nil => exact ⟨rfl, ready⟩
  | cons first rest ih =>
    obtain ⟨bounded, normal⟩ := admitted first List.mem_cons_self
    have before := normalized_interval_count initial ready.1 ready.2
    have present := normalized_interval_count first bounded normal
    have fits : initial.length + first.length < 2^64 :=
      (Nat.add_le_add before present).trans_lt (by decide)
    obtain ⟨nextBounds, nextNormal, _, _, _, _⟩ := RustCharsetUnion.union_contract u32Max
      initial first ready.1 bounded ready.2 normal
    obtain ⟨finished, resultBounded, resultNormal⟩ := ih _ ⟨nextBounds, nextNormal⟩
      (fun item member => admitted item (List.mem_cons_of_mem _ member))
    simp only [ClassProgram.accumulate, List.foldl_cons, pinned_union_exact initial first fits,
      Bind.bind, Except.bind]
    exact ⟨finished, resultBounded, resultNormal⟩

theorem captured_class_exact (policy : RegexSourceLanguage.Policy) (negated : Bool)
    (entries : List (RegexSourceLanguage.ClassItem × CharClass))
    (valid : ∀ entry ∈ entries, RustCharsetAlphabet.Encodable entry.2) :
    prepareCapturedClass pinnedUnion pinnedSubtract pinnedIntersect policy.alphabet negated
      (entries.map (fun item => RustCharsetAlphabet.encodeClass policy.alphabet item.2)) =
        .ok (RustParserClass.finish policy negated entries) := by
  let items := entries.map (fun item => RustCharsetAlphabet.encodeClass policy.alphabet item.2)
  have ready : Bounded u32Max [] ∧ Normalized [] := by
    simp [Bounded, Normalized, RustIntervals.WellFormed]
  have admitted : ∀ item ∈ items, Bounded u32Max item ∧ Normalized item := by
    intro item present
    obtain ⟨entry, found, rfl⟩ := List.mem_map.mp present
    obtain ⟨bounds, shape, _⟩ := RustCharsetAlphabet.encode_class_correct policy.alphabet entry.2 (valid entry found)
    exact ⟨bounds, shape⟩
  obtain ⟨accumulated, bounds, shape⟩ := bounded_class_accumulate items [] ready admitted
  have accumulatedFits : (items.foldl (RustCharsetUnion.union u32Max) []).length < 2^64 :=
    (normalized_interval_count _ bounds shape).trans_lt (by decide)
  change prepareCapturedClass pinnedUnion pinnedSubtract pinnedIntersect policy.alphabet negated items = _
  rw [prepareCapturedClass, accumulated]
  cases negated
  · simp only [pinnedClass, Bool.false_eq_true, ite_false, Bind.bind, Except.bind, Except.mapError,
      captured_clip_exact _ _ accumulatedFits]
    simp [items, List.foldl_map, RustParserClass.finish, RustParserClass.numericUnion]
  · simp only [pinnedClass, ite_true, Bind.bind, Except.bind, Except.mapError, captured_complement_exact]
    simp [items, List.foldl_map, RustParserClass.finish, RustParserClass.numericUnion]

theorem captured_class_membership (policy : RegexSourceLanguage.Policy) (negated : Bool)
    (entries : List (RegexSourceLanguage.ClassItem × CharClass))
    (valid : ∀ entry ∈ entries, RustCharsetAlphabet.Encodable entry.2) :
    ∃ out, prepareCapturedClass pinnedUnion pinnedSubtract pinnedIntersect policy.alphabet negated
      (entries.map (fun item => RustCharsetAlphabet.encodeClass policy.alphabet item.2)) = .ok out ∧
        Normalized out ∧
        ∀ letter, RustIntervals.test out letter =
          (if negated then (RustParserClass.spelledSet entries).complement
            else RustParserClass.spelledSet entries).test policy.alphabet letter := by
  exact ⟨_, captured_class_exact policy negated entries valid,
    RustParserClass.finish_contract policy negated entries valid⟩


end RegexRel.MatchRelA3Charset
