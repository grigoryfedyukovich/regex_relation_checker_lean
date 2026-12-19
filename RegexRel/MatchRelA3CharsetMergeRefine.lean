module

public import RegexRel.MatchRelA3CharsetMergeImage

@[expose] public section

namespace RegexRel.MatchRelA3Charset

open RustCharsetPrimitives (u32Max)
open RustCharsetNormalize (Bounded NumericMember lexOrder)

private theorem pinned_push_exact :
    pinnedNormalize.merge.push u32Max = RustCharsetNormalize.pushMerged u32Max := by
  funext accumulated next
  cases accumulated <;> simp [pinnedNormalize, PushProgram.push, BoundField.read,
    RustCharsetNormalize.pushMerged, RustCharsetNormalize.saturatingSuccessor]

theorem pinned_normalize_exact (items : List Interval) :
    pinnedNormalize.run items = RustCharsetNormalize.normalizeIntervals u32Max items := by
  rw [NormalizeProgram.run, RustCharsetNormalize.normalizeIntervals, pinned_push_exact]
  rfl

theorem pinned_normalizer_represents (items : List Interval) (bounded : Bounded u32Max items) :
    Bounded u32Max (pinnedNormalize.run items) ∧ RustIntervals.Normalized (pinnedNormalize.run items) ∧
    ∀ value, NumericMember (pinnedNormalize.run items) value ↔ NumericMember items value := by
  rw [pinned_normalize_exact]
  exact RustCharsetNormalize.normalize_intervals_contract _ _ bounded

theorem exact_sorted_vector (input returned : List Interval)
    (permutes : returned.Perm input)
    (ordered : returned.Pairwise (fun a b => lexOrder a b = true)) :
    returned = RustCharsetNormalize.sortIntervals input := by
  have modelOrdered : (RustCharsetNormalize.sortIntervals input).Pairwise
      (fun a b => lexOrder a b = true) := by
    apply List.pairwise_mergeSort
    · intro a b c ab bc
      simp only [lexOrder, decide_eq_true_eq] at ab bc ⊢
      omega
    · intro a b
      simp only [lexOrder, Bool.or_eq_true, decide_eq_true_eq]
      omega
  refine List.Perm.eq_of_pairwise ?_ ordered modelOrdered
    (permutes.trans (RustCharsetNormalize.sort_permutation input).symm)
  intro a b _ _ ab ba
  simp only [lexOrder, decide_eq_true_eq] at ab ba
  cases a
  cases b
  simp only at ab ba
  congr 1 <;> omega

theorem pinned_select_exact (left right : List Interval) :
    pinnedUnion.select left right = RustCharsetUnion.selected left right := by
  cases left with
  | nil => simp only [UnionProgram.select, RustCharsetUnion.selected]
  | cons a as =>
    cases right with
    | nil => simp only [UnionProgram.select, RustCharsetUnion.selected]
    | cons b bs =>
      have order : pinnedUnion.takeLeft a b = lexOrder a b := rfl
      simp only [UnionProgram.select, RustCharsetUnion.selected, order]
      split
      · rw [pinned_select_exact as (b :: bs)]
      · rw [pinned_select_exact (a :: as) bs]
termination_by left.length + right.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

theorem pinned_union_exact (left right : List Interval)
    (fits : left.length + right.length < 2^64) :
    pinnedUnion.run left right = .ok (RustCharsetUnion.union u32Max left right) := by
  have push : pinnedUnion.merge.push u32Max = pinnedNormalize.merge.push u32Max := rfl
  rw [UnionProgram.run, ite_eq_left fits, pinned_select_exact, push, pinned_push_exact]
  rfl

theorem pinned_union_branch (left right : List Interval)
    (fits : left.length + right.length < 2^64)
    (boundedL : Bounded u32Max left) (boundedR : Bounded u32Max right)
    (normalizedL : RustIntervals.Normalized left) (normalizedR : RustIntervals.Normalized right) :
    ∃ out, pinnedUnion.run left right = .ok out ∧
      Bounded u32Max out ∧ RustIntervals.Normalized out ∧
      ∀ letter, RustIntervals.test out letter = true ↔
        RustIntervals.test left letter = true ∨ RustIntervals.test right letter = true := by
  obtain ⟨bounded, normalized, truth, _, _, _⟩ := RustCharsetUnion.union_contract u32Max left right
    boundedL boundedR normalizedL normalizedR
  exact ⟨_, pinned_union_exact left right fits, bounded, normalized, truth⟩

theorem pinned_domain_exact (mode : Alphabet) :
    pinnedNormalize.run (pinnedAlphabet.intervals mode) = RustCharsetPrimitives.alphabetIntervals mode := by
  cases mode <;>
    simp [NormalizeProgram.run, pinnedNormalize, pinnedAlphabet, KeyProgram.compare, PushProgram.push,
      AlphabetProgram.intervals, RustCharsetPrimitives.alphabetIntervals, BoundField.read, u32Max]

theorem normalized_range_call (low high : Scalar) (address : UInt64)
    (aligned : address &&& (intervalBox.alignment - 1) = 0) (live : address ≠ 0)
    (ordered : low.val ≤ high.val) :
    pinnedRange.run pinnedInterval intervalBox pinnedNormalize.run (some address) low high =
      .ok (RustCharsetPrimitives.range low high) := by
  rw [pinned_range_exact low high address aligned live pinnedNormalize.run ordered, pinned_normalize_exact]
  rfl

theorem captured_dot_exact (mode : Alphabet) (newline : Bool) (address : UInt64)
    (aligned : address &&& (intervalBox.alignment - 1) = 0) (live : address ≠ 0) :
    pinnedDot.run pinnedAlphabet pinnedNormalize (RustCharsetSubtract.subtract u32Max)
      (fun c => (pinnedSingleton.run pinnedInterval intervalBox id (some address) c c).toOption.getD [])
      mode newline = RustCharsetAlphabet.dotIntervals mode newline := by
  have singletonCall : (fun c => (pinnedSingleton.run pinnedInterval intervalBox id (some address) c c).toOption.getD []) =
      RustCharsetPrimitives.singleton := by
    funext c
    rw [pinned_singleton_exact c address aligned live id]
    rfl
  rw [singletonCall]
  cases newline <;> simp [DotProgram.run, pinnedDot, pinned_domain_exact, RustCharsetAlphabet.dotIntervals,
    RustCharsetAlphabet.complement, RustCharsetAlphabet.newline]

def classSlots (items : List (List Interval)) : Nat := (items.map List.length).sum

theorem pinned_class_accumulate (items : List (List Interval)) (initial : List Interval)
    (ready : Bounded u32Max initial ∧ RustIntervals.Normalized initial)
    (admitted : ∀ item ∈ items, Bounded u32Max item ∧ RustIntervals.Normalized item)
    (fits : initial.length + classSlots items < 2^64) :
    ClassProgram.accumulate pinnedUnion initial items =
      .ok (items.foldl (RustCharsetUnion.union u32Max) initial) := by
  induction items generalizing initial with
  | nil => rfl
  | cons first rest ih =>
    have firstFit : initial.length + first.length < 2^64 := by
      simp only [classSlots, List.map_cons, List.sum_cons] at fits
      omega
    obtain ⟨firstBounds, firstNormal⟩ := admitted first List.mem_cons_self
    obtain ⟨nextBounds, nextNormal, _, _, _, count⟩ := RustCharsetUnion.union_contract u32Max initial first
      ready.1 firstBounds ready.2 firstNormal
    have nextFits : (RustCharsetUnion.union u32Max initial first).length + classSlots rest < 2^64 := by
      simp only [classSlots, List.map_cons, List.sum_cons] at fits ⊢
      omega
    rw [ClassProgram.accumulate, pinned_union_exact initial first firstFit]
    exact ih _ ⟨nextBounds, nextNormal⟩ (fun item inside => admitted item (List.mem_cons_of_mem _ inside)) nextFits

/-- The parser's charset boundary starts with its empty set, unions each
encoded class item and calls the selected final clip/complement operation. -/
theorem pinned_class_calls_exact (policy : RegexSourceLanguage.Policy) (negated : Bool)
    (entries : List (RegexSourceLanguage.ClassItem × CharClass))
    (valid : ∀ entry ∈ entries, RustCharsetAlphabet.Encodable entry.2)
    (fits : classSlots (entries.map (fun item => RustCharsetAlphabet.encodeClass policy.alphabet item.2)) < 2^64) :
    pinnedClass.run pinnedAlphabet pinnedUnion pinnedNormalize (RustCharsetSubtract.subtract u32Max)
      RustCharsetIntersection.intersect policy.alphabet negated
      (entries.map (fun item => RustCharsetAlphabet.encodeClass policy.alphabet item.2)) =
        .ok (RustParserClass.finish policy negated entries) := by
  have ready : Bounded u32Max [] ∧ RustIntervals.Normalized [] := by
    simp [Bounded, RustIntervals.Normalized, RustIntervals.WellFormed]
  have admitted : ∀ item ∈ (entries.map (fun item => RustCharsetAlphabet.encodeClass policy.alphabet item.2)),
      Bounded u32Max item ∧ RustIntervals.Normalized item := by
    intro item present
    obtain ⟨entry, found, rfl⟩ := List.mem_map.mp present
    obtain ⟨bounded, normal, _⟩ := RustCharsetAlphabet.encode_class_correct policy.alphabet entry.2 (valid entry found)
    exact ⟨bounded, normal⟩
  have accumulated := pinned_class_accumulate _ [] ready admitted (by simpa using fits)
  rw [ClassProgram.run, accumulated, List.foldl_map]
  cases negated <;> simp [pinnedClass, pinned_domain_exact, ClassAction.publish, RustParserClass.finish,
    RustParserClass.numericUnion, RustCharsetAlphabet.complement, RustCharsetAlphabet.clipped,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem raw_normalization_control :
    let reversed := [⟨11, 12⟩, ⟨7, 10⟩]
    pinnedNormalize.run reversed = [⟨7, 12⟩] ∧
    strictNormalize.run reversed = [⟨7, 10⟩, ⟨11, 12⟩] := by
  dsimp only
  refine ⟨?_, ?_⟩ <;>
    simp [NormalizeProgram.run, pinnedNormalize, strictNormalize, KeyProgram.compare, PushProgram.push,
      BoundField.read, u32Max]

private theorem class_merge_first (p : UnionProgram) (row : Interval) : p.run [] [row] = .ok [row] := by
  rw [UnionProgram.run, ite_eq_left (show ([] : List Interval).length + [row].length < 2^64 by change 1 < 2^64; decide)]
  simp only [UnionProgram.select]
  rfl

private theorem class_merge_pair (p : UnionProgram) (left right : Interval)
    (pick : p.takeLeft left right = true) :
    p.run [left] [right] = .ok ((([left, right] : List Interval).foldl (p.merge.push u32Max) []).reverse) := by
  rw [UnionProgram.run, ite_eq_left (show [left].length + [right].length < 2^64 by change 2 < 2^64; decide)]
  simp only [UnionProgram.select, pick, ite_true]

theorem class_merge_control :
    let separate := [[⟨97, 98⟩], [⟨99, 100⟩]]
    let compile := fun union normalize =>
      (pinnedClass.run pinnedAlphabet union normalize
        (RustCharsetSubtract.subtract u32Max) RustCharsetIntersection.intersect .ascii false separate).toOption
    compile pinnedUnion pinnedNormalize = some [⟨97, 100⟩] ∧
    compile strictUnion strictNormalize = some [⟨97, 98⟩, ⟨99, 100⟩] := by
  dsimp only
  have asciiStrict : strictNormalize.run (pinnedAlphabet.intervals .ascii) = [⟨0, 127⟩] := by
    simp [NormalizeProgram.run, strictNormalize, pinnedAlphabet, PushProgram.push, AlphabetProgram.intervals]
  have asciiPinned : pinnedNormalize.run (pinnedAlphabet.intervals .ascii) = [⟨0, 127⟩] :=
    pinned_domain_exact .ascii
  have picked : pinnedUnion.takeLeft ⟨97, 98⟩ ⟨99, 100⟩ = true := rfl
  have strictPicked : strictUnion.takeLeft ⟨97, 98⟩ ⟨99, 100⟩ = true := rfl
  have both : pinnedUnion.run [⟨97, 98⟩] [⟨99, 100⟩] = .ok [⟨97, 100⟩] := by
    rw [class_merge_pair _ _ _ picked]
    rfl
  have bothStrict : strictUnion.run [⟨97, 98⟩] [⟨99, 100⟩] = .ok [⟨97, 98⟩, ⟨99, 100⟩] := by
    rw [class_merge_pair _ _ _ strictPicked]
    rfl
  refine ⟨?_, ?_⟩
  · simp only [ClassProgram.run, ClassProgram.accumulate, class_merge_first, Bind.bind, Except.bind,
      both, Pure.pure, Except.pure, asciiPinned]
    decide +kernel
  · simp only [ClassProgram.run, ClassProgram.accumulate, class_merge_first, Bind.bind, Except.bind,
      bothStrict, Pure.pure, Except.pure, asciiStrict]
    decide +kernel


end RegexRel.MatchRelA3Charset
