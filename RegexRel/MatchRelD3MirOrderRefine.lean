module

public import RegexRel.MatchRelD3MirOrderCaptured

@[expose] public section
namespace RegexRel.MatchRelD3MirOrder

open RustResidualAlgebra (Reg)
open RustResidualCache (less rangeLess)

def CompareSpec (order : Ordering) (strict equal : Prop) : Prop :=
  (order = .lt ↔ strict) ∧ (order = .eq ↔ equal)

theorem onEqual_compares {first after : Ordering} {firstLess firstEqual afterLess afterEqual : Prop}
    (firstSpec : CompareSpec first firstLess firstEqual)
    (afterSpec : CompareSpec after afterLess afterEqual) :
    CompareSpec (onEqual first (fun _ => after))
      (firstLess ∨ firstEqual ∧ afterLess) (firstEqual ∧ afterEqual) := by
  rcases firstSpec with ⟨lessFirst,equalFirst⟩
  rcases afterSpec with ⟨lessAfter,equalAfter⟩
  cases first <;> simp_all [onEqual,CompareSpec]

theorem endpoint_exact (a b : Interval) :
    CompareSpec (endpointCompare a b) (rangeLess a b) (a = b) := by
  have same : a.lo = b.lo ∧ a.hi = b.hi ↔ a = b := by cases a; cases b; simp
  unfold endpointCompare rangeLess
  exact ⟨(onEqual_compares ⟨Nat.compare_eq_lt,Nat.compare_eq_eq⟩
    ⟨Nat.compare_eq_lt,Nat.compare_eq_eq⟩).1,
    (onEqual_compares ⟨Nat.compare_eq_lt,Nat.compare_eq_eq⟩
      ⟨Nat.compare_eq_lt,Nat.compare_eq_eq⟩).2.trans same⟩

theorem zippedIntervals_exact (as bs : List Interval) (length : as.length = bs.length) :
    CompareSpec (zippedIntervals as bs) (List.Lex rangeLess as bs) (as = bs) := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [zippedIntervals,CompareSpec]
  | cons a as ih =>
    cases bs with
    | nil => simp at length
    | cons b bs =>
      have lengthTail : as.length = bs.length := by simpa using length
      simpa only [zippedIntervals,List.cons_lex_cons_iff,List.cons.injEq] using
        onEqual_compares (endpoint_exact a b) (ih bs lengthTail)

theorem length_compares {A : Type} (as bs : List A) (after : Ordering) (strict : Prop)
    (inner : as.length = bs.length → CompareSpec after strict (as = bs)) :
    CompareSpec (onEqual (compare as.length bs.length) fun _ => after)
      (as.length < bs.length ∨ as.length = bs.length ∧ strict) (as = bs) := by
  by_cases same : as.length = bs.length
  · have no : ¬as.length < bs.length := Nat.not_lt_of_ge (le_of_eq same.symm)
    rw [Nat.compare_eq_eq.mpr same]
    simpa only [onEqual,no,same,Nat.lt_irrefl,false_or,true_and] using inner same
  · have diff : as ≠ bs := fun e => same (congrArg List.length e)
    rcases Nat.lt_or_gt_of_ne same with smaller | larger
    · simp [CompareSpec, onEqual, Nat.compare_eq_lt.mpr smaller, smaller, diff]
    · simp [CompareSpec, onEqual, Nat.compare_eq_gt.mpr larger, Nat.not_lt_of_ge larger.le, same, diff]

theorem structural_tag (r : Reg) :
    r.orderKey = capturedOrder.rank r :: r.orderKey.drop 1 := by
  cases r <;> simp [Reg.orderKey,Image.rank,capturedOrder]

theorem captured_distinct_ranks (a b : Reg) (different : capturedOrder.rank a ≠ capturedOrder.rank b) :
    CompareSpec (execute capturedOrder a b) (less a b) (a = b) := by
  rw [different_ranks capturedOrder a b different]
  refine ⟨Nat.compare_eq_lt.trans ?_,Nat.compare_eq_eq.trans ?_⟩
  · unfold less
    conv_rhs =>
      rw [structural_tag a, structural_tag b]
      simp only [List.cons_lex_cons_iff,different,false_and,or_false]
  · exact ⟨fun same => False.elim (different same),congrArg capturedOrder.rank⟩

set_option maxHeartbeats 400000 in
/-- The decoded comparison follows structural key order, including length
before children and lexicographic interval endpoints. -/
theorem captured_order_exact (a : Reg) :
    ∀ b, CompareSpec (execute capturedOrder a b) (less a b) (a = b) := by
  refine Reg.rec
    (motive_1 := fun a => ∀ b, CompareSpec (execute capturedOrder a b) (less a b) (a = b))
    (motive_2 := fun as => ∀ bs, as.length = bs.length →
      CompareSpec (zippedKeys capturedOrder as bs) (List.Lex less as bs) (as = bs))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a
  · intro b
    cases b <;> try (solve | apply captured_distinct_ranks; simp [capturedOrder,Image.rank])
    simp [execute.eq_def,Image.rank,capturedOrder,onEqual,CompareSpec,
      less,Reg.orderKey,List.cons_lex_cons_iff]
  · intro b
    cases b <;> try (solve | apply captured_distinct_ranks; simp [capturedOrder,Image.rank])
    simp [execute.eq_def,Image.rank,capturedOrder,onEqual,CompareSpec,
      less,Reg.orderKey,List.cons_lex_cons_iff]
  · intro as b
    cases b <;> try (solve | apply captured_distinct_ranks; simp [capturedOrder,Image.rank])
    case atom bs =>
      have frame :
          execute capturedOrder (.atom as) (.atom bs) =
            onEqual (compare as.length bs.length) (fun _ => zippedIntervals as bs) := by
        rw [execute.eq_def]; rfl
      simpa only [frame,RustResidualCache.atom_order,Reg.atom.injEq] using
        length_compares as bs (zippedIntervals as bs) _ (zippedIntervals_exact as bs)
  · intro as ih b
    cases b <;> try (solve | apply captured_distinct_ranks; simp [capturedOrder,Image.rank])
    case concat bs =>
      have frame :
          execute capturedOrder (.concat as) (.concat bs) =
            onEqual (compare as.length bs.length) (fun _ => zippedKeys capturedOrder as bs) := by
        rw [execute.eq_def]; rfl
      simpa only [frame,RustResidualCache.concat_order,Reg.concat.injEq] using
        length_compares as bs (zippedKeys capturedOrder as bs) _ (ih bs)
  · intro as ih b
    cases b <;> try (solve | apply captured_distinct_ranks; simp [capturedOrder,Image.rank])
    case alt bs =>
      have frame :
          execute capturedOrder (.alt as) (.alt bs) =
            onEqual (compare as.length bs.length) (fun _ => zippedKeys capturedOrder as bs) := by
        rw [execute.eq_def]; rfl
      simpa only [frame,RustResidualCache.alt_order,Reg.alt.injEq] using
        length_compares as bs (zippedKeys capturedOrder as bs) _ (ih bs)
  · intro a ih b
    cases b <;> try (solve | apply captured_distinct_ranks; simp [capturedOrder,Image.rank])
    case star b =>
      have frame : execute capturedOrder (.star a) (.star b) = execute capturedOrder a b := by
        rw [execute.eq_def]; rfl
      simpa only [frame,RustResidualCache.star_order,Reg.star.injEq] using ih b
  · intro bs length
    cases bs <;> simp_all [zippedKeys,CompareSpec]
  · intro a as head tail bs length
    cases bs with
    | nil => simp at length
    | cons b bs =>
      have lengthTail : as.length = bs.length := by simpa using length
      simpa only [zippedKeys,List.cons_lex_cons_iff,List.cons.injEq] using
        onEqual_compares (head b) (tail bs lengthTail)

theorem captured_order_gt (a b : Reg) :
    execute capturedOrder a b = .gt ↔ less b a := by
  have facts := captured_order_exact a b
  constructor
  · intro greater
    rcases lt_trichotomy a.orderKey b.orderKey with earlier | same | later
    · have strict : execute capturedOrder a b = .lt := facts.1.mpr earlier
      rw [greater] at strict
      cases strict
    · have equal : execute capturedOrder a b = .eq := facts.2.mpr (RustResidualCache.key_injective same)
      rw [greater] at equal
      cases equal
    · exact later
  · intro backwards
    cases result : execute capturedOrder a b with
    | lt => exact False.elim (List.lt_asymm (facts.1.mp result) backwards)
    | eq =>
      have same := facts.2.mp result
      subst b
      exact False.elim ((List.lt_irrefl _) backwards)
    | gt => rfl

theorem captured_comparator_ordered (a b : Reg) :
    (execute capturedOrder a b != .gt) = a.ordered b := by
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne,Reg.ordered,decide_eq_true_eq]
  exact not_congr (captured_order_gt a b)

theorem captured_sort_canonical (seen : List Reg)
    (unique : seen.Nodup) (nonNull : .null ∉ seen) :
    RustLinearForm.Canonical (sortSurvivors capturedOrder seen) := by
  have cmp : (fun a b => execute capturedOrder a b != .gt) = Reg.ordered :=
    funext fun a => funext fun b => captured_comparator_ordered a b
  have sorted : sortSurvivors capturedOrder seen = seen.mergeSort Reg.ordered := by
    unfold sortSurvivors
    rw [cmp]
  rw [sorted]
  exact ⟨(List.mergeSort_perm _ _).nodup_iff.mpr unique,
    List.pairwise_mergeSort Reg.ordered_trans Reg.ordered_total _,
    fun h => nonNull ((List.mergeSort_perm _ _).mem_iff.mp h)⟩

/-- HashSet iteration order cannot change the installed canonical key.
The contracts express the survivor membership and structural uniqueness. -/
theorem captured_sort_refines (parts seen : List Reg) (unique : seen.Nodup)
    (members : ∀ key, key ∈ seen ↔ key ∈ parts ∧ key ≠ .null) :
    sortSurvivors capturedOrder seen = RustLinearForm.canonical parts := by
  have nonNull : .null ∉ seen := fun h => ((members .null).mp h).2 rfl
  apply RustLinearForm.form_unique _ _ (captured_sort_canonical seen unique nonNull)
    (RustLinearForm.canonical_form parts)
  ext key
  rw [List.mem_toFinset,List.mem_toFinset,sort_membership,members,RustLinearForm.mem_canonical]

end RegexRel.MatchRelD3MirOrder
