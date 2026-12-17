module

public import RegexRel.RustCharsetNormalize

@[expose] public section

namespace RegexRel.RustCharsetUnion

open RustCharsetNormalize

/-- The list merge removes a single head from the selected input at a step,
preferring the left input on a tie. Folding the reversed output accumulator
is the Rust loop's merge-and-push operation with the same sequence of heads. -/
def selected (left right : List Interval) : List Interval :=
  match left, right with
  | [], _ => right
  | _, [] => left
  | a :: as, b :: bs =>
    if lexOrder a b then a :: selected as (b :: bs) else b :: selected (a :: as) bs
termination_by left.length + right.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

def union (maximum : Nat) (left right : List Interval) : List Interval :=
  ((selected left right).foldl (pushMerged maximum) []).reverse

private theorem lex_trans (a b c : Interval) (ab : lexOrder a b = true) (bc : lexOrder b c = true) :
    lexOrder a c = true := by
  simp only [lexOrder, decide_eq_true_eq] at ab bc ⊢
  omega

private theorem lex_total (a b : Interval) : (lexOrder a b || lexOrder b a) = true := by
  simp only [lexOrder, Bool.or_eq_true, decide_eq_true_eq]
  omega

private theorem lex_antisymm (a b : Interval) (ab : lexOrder a b = true) (ba : lexOrder b a = true) : a = b := by
  simp only [lexOrder, decide_eq_true_eq] at ab ba
  obtain ⟨al, ah⟩ := a
  obtain ⟨bl, bh⟩ := b
  dsimp at ab ba
  have low : al = bl := by omega
  have high : ah = bh := by omega
  simp [low, high]

private theorem normalized_order (ranges : List Interval) (normal : RustIntervals.Normalized ranges) :
    ranges.Pairwise (fun a b => lexOrder a b = true) := by
  have ordered := List.pairwise_iff_getElem.mp normal.2
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj earlier
  have gap := ordered i j hi hj earlier
  have lo := normal.1 ranges[i] (List.getElem_mem hi)
  simp [lexOrder]
  omega

theorem selected_perm (left right : List Interval) : (selected left right).Perm (left ++ right) := by
  cases left with
  | nil => simp [selected]
  | cons a as =>
    cases right with
    | nil => simp [selected]
    | cons b bs =>
      rw [selected]
      split
      · exact (selected_perm as (b :: bs)).cons a
      · exact ((selected_perm (a :: as) bs).cons b).trans List.perm_middle.symm
termination_by left.length + right.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

private theorem selected_order (left right : List Interval)
    (orderedL : left.Pairwise (fun a b => lexOrder a b = true))
    (orderedR : right.Pairwise (fun a b => lexOrder a b = true)) :
    (selected left right).Pairwise (fun a b => lexOrder a b = true) := by
  induction left generalizing right with
  | nil => simpa [selected] using orderedR
  | cons a as ihL =>
    induction right with
    | nil => simpa [selected] using orderedL
    | cons b bs ihR =>
      obtain ⟨headsL, tailsL⟩ := List.pairwise_cons.mp orderedL
      obtain ⟨headsR, tailsR⟩ := List.pairwise_cons.mp orderedR
      rw [selected]
      split
      next takeLeft =>
        refine List.pairwise_cons.mpr ⟨?_, ihL (b :: bs) tailsL orderedR⟩
        intro i found
        rcases List.mem_append.mp ((selected_perm as (b :: bs)).mem_iff.mp found) with l | r
        · exact headsL i l
        · rcases List.mem_cons.mp r with rfl | later
          · exact takeLeft
          · exact lex_trans _ _ _ takeLeft (headsR i later)
      next takeRight =>
        have nextLeft : lexOrder b a = true := by
          have total := lex_total a b
          simp only [Bool.or_eq_true] at total
          exact total.resolve_left takeRight
        refine List.pairwise_cons.mpr ⟨?_, ihR tailsR⟩
        intro i found
        rcases List.mem_append.mp ((selected_perm (a :: as) bs).mem_iff.mp found) with l | r
        · rcases List.mem_cons.mp l with rfl | later
          · exact nextLeft
          · exact lex_trans _ _ _ nextLeft (headsL i later)
        · exact headsR i r

theorem selected_is_sorted_append (left right : List Interval)
    (normalL : RustIntervals.Normalized left) (normalR : RustIntervals.Normalized right) :
    selected left right = sortIntervals (left ++ right) := by
  refine List.Perm.eq_of_pairwise (fun x y _ _ ab ba => lex_antisymm x y ab ba) ?_ ?_ ?_
  · exact selected_order left right
      (normalized_order left normalL) (normalized_order right normalR)
  · exact List.pairwise_mergeSort lex_trans lex_total (left ++ right)
  · exact (selected_perm left right).trans (sort_permutation (left ++ right)).symm

inductive Pick : List Interval → List Interval → Interval → List Interval → List Interval → Prop where
  | leftEnd (first : Interval) (rest : List Interval) : Pick (first :: rest) [] first rest []
  | rightEnd (first : Interval) (rest : List Interval) : Pick [] (first :: rest) first [] rest
  | left (a b : Interval) (as bs : List Interval) (preferred : lexOrder a b = true) :
    Pick (a :: as) (b :: bs) a as (b :: bs)
  | right (a b : Interval) (as bs : List Interval) (preferred : lexOrder a b = false) :
    Pick (a :: as) (b :: bs) b (a :: as) bs

theorem pick_decreases {left right nextLeft nextRight : List Interval} {entry : Interval}
    (step : Pick left right entry nextLeft nextRight) :
    (nextLeft.length + 1 = left.length ∧ nextRight = right ∨
      nextLeft = left ∧ nextRight.length + 1 = right.length) ∧
    nextLeft.length + nextRight.length + 1 = left.length + right.length := by
  cases step with
  | leftEnd | left => exact ⟨.inl ⟨rfl, rfl⟩, by simp <;> omega⟩
  | rightEnd | right => exact ⟨.inr ⟨rfl, rfl⟩, by simp <;> omega⟩

inductive Trace : List Interval → List Interval → List Interval → Prop where
  | done : Trace [] [] []
  | next {left right selectedLeft selectedRight : List Interval} {entry : Interval} {tail : List Interval}
      (pick : Pick left right entry selectedLeft selectedRight)
      (continued : Trace selectedLeft selectedRight tail) : Trace left right (entry :: tail)

private theorem selected_empty_right (left : List Interval) : selected left [] = left := by
  cases left <;> simp [selected]

theorem trace_selected (left right : List Interval) : Trace left right (selected left right) := by
  cases left with
  | nil =>
    cases right with
    | nil => simpa only [selected] using Trace.done
    | cons b bs =>
      simpa [selected] using Trace.next (Pick.rightEnd b bs) (trace_selected [] bs)
  | cons a as =>
    cases right with
    | nil => simpa [selected_empty_right] using Trace.next (Pick.leftEnd a as) (trace_selected as [])
    | cons b bs =>
      by_cases leftFirst : lexOrder a b = true
      · simpa [selected, leftFirst] using
          Trace.next (Pick.left a b as bs leftFirst) (trace_selected as (b :: bs))
      · have rightFirst := Bool.eq_false_iff.mpr leftFirst
        simpa [selected, rightFirst] using
          Trace.next (Pick.right a b as bs rightFirst) (trace_selected (a :: as) bs)
termination_by left.length + right.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

private theorem push_size (maximum : Nat) (acc : List Interval) (incoming : Interval) :
    (pushMerged maximum acc incoming).length ≤ acc.length + 1 := by
  cases acc with
  | nil => rfl
  | cons current rest =>
    simp only [pushMerged]
    split <;> simp

private theorem fold_size (maximum : Nat) (items acc : List Interval) :
    (items.foldl (pushMerged maximum) acc).length ≤ acc.length + items.length := by
  induction items generalizing acc with
  | nil => simp
  | cons first rest ih =>
    have prior := push_size maximum acc first
    have later := ih (pushMerged maximum acc first)
    simp only [List.foldl_cons, List.length_cons]
    omega

theorem union_contract (maximum : Nat) (left right : List Interval)
    (boundedL : Bounded maximum left) (boundedR : Bounded maximum right)
    (normalL : RustIntervals.Normalized left) (normalR : RustIntervals.Normalized right) :
    Bounded maximum (union maximum left right) ∧ RustIntervals.Normalized (union maximum left right) ∧
    (∀ letter, RustIntervals.test (union maximum left right) letter = true ↔
      RustIntervals.test left letter = true ∨ RustIntervals.test right letter = true) ∧
    Trace left right (selected left right) ∧
    (selected left right).length = left.length + right.length ∧
    (union maximum left right).length ≤ left.length + right.length := by
  have identifies : union maximum left right = normalizeIntervals maximum (left ++ right) := by
    simp only [union, normalizeIntervals, selected_is_sorted_append left right normalL normalR]
  have bounds : Bounded maximum (left ++ right) := by
    intro interval member
    exact (List.mem_append.mp member).elim (boundedL interval) (boundedR interval)
  obtain ⟨bounded, normal, members⟩ := normalize_intervals_contract maximum (left ++ right) bounds
  have chosen : (selected left right).length = left.length + right.length :=
    (selected_perm left right).length_eq.trans List.length_append
  refine ⟨identifies.symm ▸ bounded, identifies.symm ▸ normal, ?_, trace_selected left right, chosen, ?_⟩
  · intro letter
    rw [identifies, RustIntervals.test, RustIntervals.containsRaw_iff _ _ normal.wellFormed normal.separated]
    change NumericMember (normalizeIntervals maximum (left ++ right)) letter.val ↔ _
    rw [members]
    rw [RustIntervals.test, RustIntervals.test, RustIntervals.containsRaw_iff _ _ normalL.wellFormed normalL.separated,
      RustIntervals.containsRaw_iff _ _ normalR.wellFormed normalR.separated]
    simp [NumericMember, List.mem_append, or_and_right, exists_or]
  · simpa [union, chosen] using fold_size maximum (selected left right) []

namespace Controls

theorem empty_side (maximum : Nat) : union maximum [] [] = [] := by simp [union, selected]

theorem selected_prefers_left_on_ties (a : Interval) (left right : List Interval) :
    Pick (a :: left) (a :: right) a left (a :: right) := by
  exact .left _ _ _ _ (by simp [lexOrder])

end Controls

end RegexRel.RustCharsetUnion
