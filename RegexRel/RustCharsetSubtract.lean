module

public import RegexRel.RustCharsetNormalize

@[expose] public section

namespace RegexRel.RustCharsetSubtract

open RustCharsetNormalize (Bounded NumericMember saturatingSuccessor)

def remainder (cursor ending : Nat) : List Interval :=
  if cursor ≤ ending then [⟨cursor, ending⟩] else []

/-- Every source interval restarts the removal scan. A removal outside the
remaining source is skipped, and cursor crossing stops that inner scan. -/
def scan (maximum ending : Nat) (cursor : Nat) : List Interval → List Interval
  | [] => remainder cursor ending
  | removed :: rest =>
    if removed.hi < cursor ∨ ending < removed.lo then scan maximum ending cursor rest
    else
      let next := max cursor (saturatingSuccessor maximum removed.hi)
      let later := if ending < next then [] else scan maximum ending next rest
      if cursor < removed.lo then ⟨cursor, removed.lo - 1⟩ :: later else later

def subtract (maximum : Nat) (source remove : List Interval) : List Interval :=
  source.flatMap (fun i => scan maximum i.hi i.lo remove)

private theorem member_cons (i : Interval) (rest : List Interval) (value : Nat) :
    NumericMember (i :: rest) value ↔
      (i.lo ≤ value ∧ value ≤ i.hi) ∨ NumericMember rest value := by
  simp [NumericMember, List.mem_cons, or_and_right, exists_or]

private theorem remainder_member (cursor ending value : Nat) :
    NumericMember (remainder cursor ending) value ↔ cursor ≤ value ∧ value ≤ ending := by
  unfold remainder
  split
  · simp [NumericMember]
  · have absent : ¬ (cursor ≤ value ∧ value ≤ ending) := by omega
    simp [NumericMember, absent]

structure ScanResult (cursor ending : Nat) (remove output : List Interval) : Prop where
  contained : ∀ i ∈ output, cursor ≤ i.lo ∧ i.hi ≤ ending
  normalized : RustIntervals.Normalized output
  length : output.length ≤ remove.length + 1
  members : ∀ value, NumericMember output value ↔
    cursor ≤ value ∧ value ≤ ending ∧ ¬ NumericMember remove value

theorem scan_result (maximum ending cursor : Nat) (remove : List Interval)
    (headroom : ending < maximum) (bounds : Bounded maximum remove)
    (ordered : RustIntervals.Normalized remove) :
    ScanResult cursor ending remove (scan maximum ending cursor remove) := by
  induction remove generalizing cursor with
  | nil =>
    rw [scan]
    refine ⟨?_, ?_, ?_, fun value => ?_⟩
    · intro i member
      unfold remainder at member
      split at member
      · obtain rfl := List.mem_singleton.mp member
        exact ⟨le_rfl, le_rfl⟩
      · simp at member
    · unfold remainder
      split <;> simp_all [RustIntervals.Normalized, RustIntervals.WellFormed]
    · unfold remainder
      split <;> simp
    · rw [remainder_member]
      simp [NumericMember]
  | cons removed rest ih =>
    have tailBounds : Bounded maximum rest := fun i member => bounds i (List.mem_cons_of_mem _ member)
    have tailOrder : RustIntervals.Normalized rest := ⟨fun i member => (tailBounds i member).1, ordered.2.tail⟩
    have good := bounds removed (by simp)
    rw [scan]
    by_cases missed : removed.hi < cursor ∨ ending < removed.lo
    · rw [ite_eq_left missed]
      obtain ⟨inside, stillOrdered, size, membership⟩ := ih cursor tailBounds tailOrder
      refine ⟨inside, stillOrdered, size.trans (by simp), fun value => ?_⟩
      rw [membership, member_cons]
      have apart : cursor ≤ value → value ≤ ending → ¬ (removed.lo ≤ value ∧ value ≤ removed.hi) := by
        omega
      tauto
    · rw [ite_eq_right missed]
      let next := max cursor (saturatingSuccessor maximum removed.hi)
      let later := if ending < next then [] else scan maximum ending next rest
      have cursorNext : cursor ≤ next := Nat.le_max_left _ _
      have nextMeaning (value : Nat) (beforeEnd : value ≤ ending) : next ≤ value ↔ removed.hi < value := by
        change max cursor (min maximum (removed.hi + 1)) ≤ value ↔ removed.hi < value
        omega
      have laterResult : ScanResult next ending rest later := by
        by_cases crossed : ending < next
        · have absent (value : Nat) : ¬ (next ≤ value ∧ value ≤ ending) := by omega
          refine ⟨?_, ?_, ?_, fun value => ?_⟩
          · simp [later, crossed]
          · simp [later, crossed, RustIntervals.Normalized, RustIntervals.WellFormed]
          · simp [later, crossed]
          · rw [show later = [] by simp [later, crossed]]
            constructor
            · simp [NumericMember]
            · rintro ⟨lower, upper, _⟩
              exact (absent value ⟨lower, upper⟩).elim
        · simpa [later, crossed] using ih next tailBounds tailOrder
      have keep (value : Nat) (beforeEnd : value ≤ ending) (past : value < removed.lo) :
          ¬ NumericMember rest value := by
        rintro ⟨i, member, lower, _⟩
        have gap := (List.pairwise_cons.mp ordered.2).1 i member
        omega
      have continued (value : Nat) : NumericMember later value ↔
          removed.hi < value ∧ value ≤ ending ∧ ¬ NumericMember rest value := by
        rw [laterResult.members]
        constructor
        · rintro ⟨lo, hi, apart⟩
          exact ⟨(nextMeaning value hi).mp lo, hi, apart⟩
        · rintro ⟨lo, hi, apart⟩
          exact ⟨(nextMeaning value hi).mpr lo, hi, apart⟩
      by_cases before : cursor < removed.lo
      · rw [ite_eq_left before]
        let piece : Interval := ⟨cursor, removed.lo - 1⟩
        have pieceOrdered : piece.lo ≤ piece.hi := by dsimp [piece]; omega
        have pieceEnds : piece.hi ≤ ending := by dsimp [piece]; omega
        have gap (i : Interval) (member : i ∈ later) : piece.hi + 1 < i.lo := by
          obtain ⟨start, finish⟩ := laterResult.contained i member
          have room : i.lo ≤ ending := (laterResult.normalized.1 i member).trans finish
          have afterRemoved := (nextMeaning i.lo room).mp start
          dsimp [piece]
          omega
        refine ⟨?_, ⟨?_, List.pairwise_cons.mpr ⟨gap, laterResult.normalized.2⟩⟩, ?_, ?_⟩
        · intro i member
          rcases List.mem_cons.mp member with rfl | old
          · exact ⟨le_rfl, pieceEnds⟩
          · obtain ⟨lo, hi⟩ := laterResult.contained i old
            exact ⟨cursorNext.trans lo, hi⟩
        · intro i member
          rcases List.mem_cons.mp member with rfl | old
          · exact pieceOrdered
          · exact laterResult.normalized.1 i old
        · simpa only [List.length_cons] using Nat.add_le_add_right laterResult.length 1
        · intro value
          rw [member_cons, continued, member_cons, not_or]
          constructor
          · rintro (⟨lo, hi⟩ | ⟨past, hi, absent⟩)
            · have early : value < removed.lo := by dsimp [piece] at hi; omega
              exact ⟨lo, hi.trans pieceEnds, by omega, keep value (hi.trans pieceEnds) early⟩
            · exact ⟨by omega, hi, by omega, absent⟩
          · rintro ⟨lo, hi, absent, tail⟩
            by_cases early : value < removed.lo
            · exact .inl ⟨lo, by dsimp [piece]; omega⟩
            · exact .inr ⟨by omega, hi, tail⟩
      · rw [ite_eq_right before]
        refine ⟨?_, laterResult.normalized, laterResult.length.trans (by simp), fun value => ?_⟩
        · intro i member
          obtain ⟨lo, hi⟩ := laterResult.contained i member
          exact ⟨cursorNext.trans lo, hi⟩
        · rw [continued, member_cons, not_or]
          constructor
          · rintro ⟨past, hi, absent⟩
            exact ⟨by omega, hi, by omega, absent⟩
          · rintro ⟨lo, hi, absent, tail⟩
            exact ⟨by omega, hi, tail⟩

theorem subtract_numeric (maximum : Nat) (source remove : List Interval)
    (sourceFits : ∀ i ∈ source, i.hi < maximum)
    (removeFits : Bounded maximum remove) (sourceOrder : RustIntervals.Normalized source)
    (removeOrder : RustIntervals.Normalized remove) :
    Bounded maximum (subtract maximum source remove) ∧ RustIntervals.Normalized (subtract maximum source remove) ∧
    (subtract maximum source remove).length ≤ source.length * (remove.length + 1) ∧
    ∀ value, NumericMember (subtract maximum source remove) value ↔
      NumericMember source value ∧ ¬ NumericMember remove value := by
  let result := fun i : Interval => scan maximum i.hi i.lo remove
  have properties (i : Interval) (member : i ∈ source) : ScanResult i.lo i.hi remove (result i) :=
    scan_result maximum i.hi i.lo remove (sourceFits i member) removeFits removeOrder
  have bounded : Bounded maximum (subtract maximum source remove) := by
    intro i member
    obtain ⟨part, origin, inside⟩ := List.mem_flatMap.mp member
    have sure := properties part origin
    exact ⟨sure.normalized.1 i inside, (sure.contained i inside).2.trans (sourceFits part origin).le⟩
  refine ⟨bounded, ⟨fun i member => (bounded i member).1, ?_⟩, ?_, ?_⟩
  · change (source.flatMap result).Pairwise _
    apply List.pairwise_flatMap.mpr
    refine ⟨fun i member => (properties i member).normalized.2, ?_⟩
    have aware := List.pairwise_iff_getElem.mp sourceOrder.2
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj before outA memberA outB memberB
    have gap := aware i j hi hj before
    have last := ((properties source[i] (List.getElem_mem hi)).contained outA memberA).2
    have first := ((properties source[j] (List.getElem_mem hj)).contained outB memberB).1
    omega
  · change (source.flatMap result).length ≤ source.length * (remove.length + 1)
    have count (parts : List Interval)
        (each : ∀ i ∈ parts, (result i).length ≤ remove.length + 1) :
        (parts.flatMap result).length ≤ parts.length * (remove.length + 1) := by
      induction parts with
      | nil => simp
      | cons i rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
        exact (Nat.add_le_add (each i (by simp)) (ih (fun j member => each j (List.mem_cons_of_mem _ member)))).trans_eq
          (Nat.add_comm _ _)
    exact count source (fun i member => (properties i member).length)
  · intro value
    constructor
    · rintro ⟨i, member, low, high⟩
      obtain ⟨part, origin, inside⟩ := List.mem_flatMap.mp member
      have remains := ((properties part origin).members value).mp ⟨i, inside, low, high⟩
      exact ⟨⟨part, origin, remains.1, remains.2.1⟩, remains.2.2⟩
    · rintro ⟨⟨part, origin, low, high⟩, absent⟩
      obtain ⟨i, inside, lower, upper⟩ := ((properties part origin).members value).mpr ⟨low, high, absent⟩
      exact ⟨i, List.mem_flatMap.mpr ⟨part, origin, inside⟩, lower, upper⟩

theorem subtract_contract (maximum : Nat) (source remove : List Interval)
    (sourceFits : ∀ i ∈ source, i.hi < maximum)
    (removeFits : Bounded maximum remove) (sourceOrder : RustIntervals.Normalized source)
    (removeOrder : RustIntervals.Normalized remove) :
    RustIntervals.Normalized (subtract maximum source remove) ∧
    (subtract maximum source remove).length ≤ source.length * (remove.length + 1) ∧
    ∀ letter, RustIntervals.test (subtract maximum source remove) letter = true ↔
      RustIntervals.test source letter = true ∧ RustIntervals.test remove letter = false := by
  obtain ⟨_, normal, size, meaning⟩ := subtract_numeric maximum source remove sourceFits removeFits sourceOrder removeOrder
  refine ⟨normal, size, fun letter => ?_⟩
  rw [Bool.eq_false_iff]
  exact (RustIntervals.containsRaw_iff _ _ normal.wellFormed normal.separated).trans
    ((meaning letter.val).trans (and_congr
      (RustIntervals.containsRaw_iff _ _ sourceOrder.wellFormed sourceOrder.separated).symm
      (not_congr (RustIntervals.containsRaw_iff _ _ removeOrder.wellFormed removeOrder.separated).symm)))

namespace Controls

theorem interior_and_complete_deletion :
    subtract 100 [⟨0, 2⟩, ⟨4, 20⟩] [⟨0, 2⟩, ⟨7, 8⟩, ⟨11, 19⟩, ⟨22, 23⟩] =
      [⟨4, 6⟩, ⟨9, 10⟩, ⟨20, 20⟩] := by decide +kernel

theorem produces_surrogate_only_interval :
    subtract (2 ^ 32 - 1) [⟨0xD7FF, 0xE000⟩] [⟨0xD7FF, 0xD7FF⟩, ⟨0xE000, 0xE000⟩] =
      [⟨0xD800, 0xDFFF⟩] := by decide +kernel

/-- The pinned saturated cursor cannot cross an ending at the machine
maximum. This explains the strict endpoint premise for source intervals. -/
theorem saturation_at_maximum :
    subtract 255 [⟨255, 255⟩] [⟨255, 255⟩] = [⟨255, 255⟩] := by decide +kernel

end Controls

end RegexRel.RustCharsetSubtract
