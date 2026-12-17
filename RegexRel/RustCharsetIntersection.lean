module

public import RegexRel.RustCharsetNormalize

@[expose] public section

namespace RegexRel.RustCharsetIntersection

open RustCharsetNormalize (Bounded NumericMember)

def common (a b : Interval) : Interval := ⟨max a.lo b.lo, min a.hi b.hi⟩

/-- Emit the common interval when it has an ordered pair of endpoints.
The caller supplies the current pair and the result of the next iteration. -/
def emit (a b : Interval) (later : List Interval) : List Interval :=
  if (common a b).lo ≤ (common a b).hi then common a b :: later else later

/-- The right cursor advances when ends are equal, as in the pinned loop. -/
def intersect (left right : List Interval) : List Interval :=
  match left, right with
  | [], _ | _, [] => []
  | a :: as, b :: bs =>
    if a.hi < b.hi then emit a b (intersect as (b :: bs))
    else emit a b (intersect (a :: as) bs)
termination_by left.length + right.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

theorem equal_end_advances_right (a b : Interval) (as bs : List Interval) (equal : a.hi = b.hi) :
    intersect (a :: as) (b :: bs) = emit a b (intersect (a :: as) bs) := by
  simp [intersect, equal]

private theorem member_cons (i : Interval) (rest : List Interval) (value : Nat) :
    NumericMember (i :: rest) value ↔
      (i.lo ≤ value ∧ value ≤ i.hi) ∨ NumericMember rest value := by
  simp [NumericMember, List.mem_cons, or_and_right, exists_or]

private theorem member_emit (a b : Interval) (later : List Interval) (value : Nat) :
    NumericMember (emit a b later) value ↔
      ((a.lo ≤ value ∧ value ≤ a.hi) ∧ (b.lo ≤ value ∧ value ≤ b.hi)) ∨ NumericMember later value := by
  unfold emit
  split
  next ordered =>
    rw [member_cons]
    simp [common, and_assoc, and_left_comm]
  next absent =>
    have impossible : ¬ ((a.lo ≤ value ∧ value ≤ a.hi) ∧ (b.lo ≤ value ∧ value ≤ b.hi)) := by
      simp only [common] at absent
      omega
    simp [impossible]

def Contained (origin output : List Interval) : Prop :=
  ∀ i ∈ output, ∃ src ∈ origin, src.lo ≤ i.lo ∧ i.hi ≤ src.hi

private theorem emit_invariants (maximum : Nat) (a b : Interval) (as bs later : List Interval)
    (firstFit : a.hi ≤ maximum) (fit : Bounded maximum later) (normal : RustIntervals.Normalized later)
    (sourceL : Contained (a :: as) later) (sourceR : Contained (b :: bs) later)
    (gap : ∀ i ∈ later, (common a b).hi + 1 < i.lo) :
    Bounded maximum (emit a b later) ∧ RustIntervals.Normalized (emit a b later) ∧
    Contained (a :: as) (emit a b later) ∧ Contained (b :: bs) (emit a b later) ∧
    (emit a b later).length ≤ later.length + 1 := by
  unfold emit
  split
  next ordered =>
    refine ⟨?_, ⟨fun i member => (by
      rcases List.mem_cons.mp member with rfl | tail
      · exact ordered
      · exact normal.1 i tail), List.pairwise_cons.mpr ⟨gap, normal.2⟩⟩, ?_, ?_, by simp⟩
    · intro i member
      rcases List.mem_cons.mp member with rfl | tail
      · exact ⟨ordered, (Nat.min_le_left _ _).trans firstFit⟩
      · exact fit i tail
    · intro i member
      rcases List.mem_cons.mp member with rfl | tail
      · exact ⟨a, by simp, Nat.le_max_left _ _, Nat.min_le_left _ _⟩
      · exact sourceL i tail
    · intro i member
      rcases List.mem_cons.mp member with rfl | tail
      · exact ⟨b, by simp, Nat.le_max_right _ _, Nat.min_le_right _ _⟩
      · exact sourceR i tail
  next _ => exact ⟨fit, normal, sourceL, sourceR, Nat.le_succ _⟩

theorem intersection_result (maximum : Nat) (left right : List Interval)
    (leftFit : Bounded maximum left) (rightFit : Bounded maximum right)
    (normalL : RustIntervals.Normalized left) (normalR : RustIntervals.Normalized right) :
    let output := intersect left right
    Bounded maximum output ∧ RustIntervals.Normalized output ∧
      Contained left output ∧ Contained right output ∧ output.length ≤ left.length + right.length ∧
      ∀ value, NumericMember output value ↔ NumericMember left value ∧ NumericMember right value :=
  match left, right with
  | [], _ => by simp [intersect, Bounded, Contained, NumericMember, RustIntervals.Normalized, RustIntervals.WellFormed]
  | _ :: _, [] => by simp [intersect, Bounded, Contained, NumericMember, RustIntervals.Normalized, RustIntervals.WellFormed]
  | a :: as, b :: bs => by
    have one := leftFit a (by simp)
    have normalTail (first : Interval) (rest : List Interval)
        (known : RustIntervals.Normalized (first :: rest)) : RustIntervals.Normalized rest :=
      ⟨fun i member => known.1 i (List.mem_cons_of_mem _ member), known.2.tail⟩
    rw [intersect]
    by_cases leftSmaller : a.hi < b.hi
    · rw [ite_eq_left leftSmaller]
      let later := intersect as (b :: bs)
      obtain ⟨bounded, normal, containedL, containedR, size, meaning⟩ :=
        intersection_result maximum as (b :: bs) (fun i member => leftFit i (List.mem_cons_of_mem _ member))
          rightFit (normalTail a as normalL) normalR
      have tailBound : ∀ i ∈ later, (common a b).hi + 1 < i.lo := by
        intro i member
        obtain ⟨src, origin, start, _⟩ := containedL i member
        exact (Nat.add_le_add_right (Nat.min_le_left a.hi b.hi) 1).trans_lt
          ((List.pairwise_cons.mp normalL.2).1 src origin |>.trans_le start)
      have sourceL : Contained (a :: as) later := by
        intro i member
        obtain ⟨src, origin, low, high⟩ := containedL i member
        exact ⟨src, List.mem_cons_of_mem _ origin, low, high⟩
      have meaningAll : ∀ value, NumericMember (emit a b later) value ↔
          NumericMember (a :: as) value ∧ NumericMember (b :: bs) value := by
        intro value
        rw [member_emit, meaning, member_cons a, member_cons b]
        have tailNo : (a.lo ≤ value ∧ value ≤ a.hi) → ¬ NumericMember bs value := by
          rintro hit ⟨i, member, lower, _⟩
          have gap := (List.pairwise_cons.mp normalR.2).1 i member
          omega
        tauto
      obtain ⟨fit, wellFormed, leftSubset, rightSubset, length⟩ :=
        emit_invariants maximum a b as bs later one.2 bounded normal sourceL containedR tailBound
      refine ⟨fit, wellFormed, leftSubset, rightSubset, length.trans ?_, meaningAll⟩
      have lengthLater : later.length ≤ as.length + (b :: bs).length := size
      simp only [List.length_cons] at lengthLater ⊢
      omega
    · rw [ite_eq_right leftSmaller]
      let later := intersect (a :: as) bs
      obtain ⟨bounded, normal, containedL, containedR, size, meaning⟩ :=
        intersection_result maximum (a :: as) bs leftFit
          (fun i member => rightFit i (List.mem_cons_of_mem _ member)) normalL (normalTail b bs normalR)
      have tailBound : ∀ i ∈ later, (common a b).hi + 1 < i.lo := by
        intro i member
        obtain ⟨src, origin, start, _⟩ := containedR i member
        exact (Nat.add_le_add_right (Nat.min_le_right a.hi b.hi) 1).trans_lt
          ((List.pairwise_cons.mp normalR.2).1 src origin |>.trans_le start)
      have sourceR : Contained (b :: bs) later := by
        intro i member
        obtain ⟨src, origin, low, high⟩ := containedR i member
        exact ⟨src, List.mem_cons_of_mem _ origin, low, high⟩
      have meaningAll : ∀ value, NumericMember (emit a b later) value ↔
          NumericMember (a :: as) value ∧ NumericMember (b :: bs) value := by
        intro value
        rw [member_emit, meaning, member_cons a, member_cons b]
        have tailNo : (b.lo ≤ value ∧ value ≤ b.hi) → ¬ NumericMember as value := by
          rintro hit ⟨i, member, lower, _⟩
          have gap := (List.pairwise_cons.mp normalL.2).1 i member
          omega
        tauto
      obtain ⟨fit, wellFormed, leftSubset, rightSubset, length⟩ :=
        emit_invariants maximum a b as bs later one.2 bounded normal containedL sourceR tailBound
      refine ⟨fit, wellFormed, leftSubset, rightSubset, length.trans ?_, meaningAll⟩
      have lengthLater : later.length ≤ (a :: as).length + bs.length := size
      simp only [List.length_cons] at lengthLater ⊢
      omega
termination_by left.length + right.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

theorem intersect_contract (maximum : Nat) (left right : List Interval)
    (leftFit : Bounded maximum left) (rightFit : Bounded maximum right)
    (normalL : RustIntervals.Normalized left) (normalR : RustIntervals.Normalized right) :
    Bounded maximum (intersect left right) ∧ RustIntervals.Normalized (intersect left right) ∧
    (intersect left right).length ≤ left.length + right.length ∧
    ∀ letter, RustIntervals.test (intersect left right) letter = true ↔
      RustIntervals.test left letter = true ∧ RustIntervals.test right letter = true := by
  obtain ⟨fit, normal, _, _, length, meaning⟩ := intersection_result maximum left right leftFit rightFit normalL normalR
  refine ⟨fit, normal, length, fun letter => ?_⟩
  exact (RustIntervals.containsRaw_iff _ _ normal.wellFormed normal.separated).trans
    ((meaning letter.val).trans (and_congr
      (RustIntervals.containsRaw_iff _ _ normalL.wellFormed normalL.separated).symm
      (RustIntervals.containsRaw_iff _ _ normalR.wellFormed normalR.separated).symm))

theorem intersect_controls :
    intersect [⟨1, 4⟩, ⟨7, 9⟩] [⟨2, 4⟩, ⟨6, 12⟩] = [⟨2, 4⟩, ⟨7, 9⟩] ∧
    intersect [⟨1, 2⟩] [⟨3, 4⟩] = [] := by decide +kernel

end RegexRel.RustCharsetIntersection
