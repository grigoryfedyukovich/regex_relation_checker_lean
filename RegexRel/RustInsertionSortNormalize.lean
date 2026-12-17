module

public import RegexRel.RustInsertionSort
public import RegexRel.RustVecDedupNormalize

@[expose] public section

/-!
# The small-input Rust sorting path in the source normalizer

The ordinary non-ZST, non-16-bit, non-optimize-for-size source entry uses
insertion sort up to length twenty. A supplied function represents only the
larger-input path. The insertion algorithm itself satisfies the sorting
contract at every finite length; this does not identify Rust's larger-input
execution with insertion sort. Recursive small-alternative inputs need no
assumption on the supplied larger-input function.
-/

namespace RegexRel.RustInsertionSortNormalize

open RustAstAdapter (Expr Span)
open RustDebugFullNormalize (Ordered)

/-- Exactly the source adapter `compare(a,b) == Less`. -/
def less (a b : Expr) : Bool := (RustDebugFullOrder.compareExpr a b).isLT

theorem less_eq_keyLess : less = RustInsertionSort.keyLess RustDebugFullOrder.exprString := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  simp only [less, RustDebugFullOrder.compareExpr_eq_text, Ordering.isLT_iff_eq_lt,
    RustInsertionSort.keyLess, decide_eq_true_eq]
  exact compare_lt_iff_lt

/-- The proved insertion helper, mathematically defined for every list length. -/
def sort (entries : List Expr) : List Expr := RustInsertionSort.run less entries

theorem sort_perm (entries : List Expr) : (sort entries).Perm entries :=
  RustInsertionSort.run_perm less entries

@[simp] theorem sort_length (entries : List Expr) : (sort entries).length = entries.length :=
  (sort_perm entries).length_eq

theorem sort_sorted (entries : List Expr) : (sort entries).Pairwise Ordered := by
  rw [sort, less_eq_keyLess]
  apply (RustInsertionSort.run_sorted RustDebugFullOrder.exprString entries).imp
  intro a b hab
  exact (RustDebugFullOrder.le_iff a b).mpr hab

theorem sort_eq (entries : List Expr) : sort entries = RustDebugFullNormalize.sort entries :=
  (RustDebugFullNormalize.sort_eq_of_sorted_perm entries (sort entries)
    (sort_perm entries) (sort_sorted entries)).symm

theorem sort_short (entries : List Expr) (h : entries.length < 2) : sort entries = entries := by
  cases entries with
  | nil => simp [sort, RustInsertionSort.run, RustInsertionSort.execute]
  | cons head tail =>
      cases tail with
      | nil => simp [sort, RustInsertionSort.run, RustInsertionSort.execute, RustInsertionSort.loop]
      | cons next rest => simp only [List.length_cons] at h; omega

/-- Source non-ZST ordinary entry: tiny return, insertion branch, large branch. -/
def sortFront (large : List Expr → List Expr) (entries : List Expr) : List Expr :=
  if entries.length < 2 then entries
  else if entries.length ≤ 20 then sort entries
  else large entries

theorem sortFront_small (large : List Expr → List Expr) (entries : List Expr)
    (h : entries.length ≤ 20) : sortFront large entries = sort entries := by
  by_cases ht : entries.length < 2
  · simp only [sortFront, ht, ite_true]
    exact (sort_short entries ht).symm
  · simp [sortFront, ht, h]

theorem sortFront_large (large : List Expr → List Expr) (entries : List Expr)
    (h : 20 < entries.length) : sortFront large entries = large entries := by
  have ht : ¬entries.length < 2 := by omega
  have hs : ¬entries.length ≤ 20 := by omega
  simp [sortFront, ht, hs]

/-- Only lists longer than twenty require the residual foreign-sort contract. -/
theorem sortFront_eq (large : List Expr → List Expr)
    (hp : ∀ entries, 20 < entries.length → (large entries).Perm entries)
    (hs : ∀ entries, 20 < entries.length → (large entries).Pairwise Ordered)
    (entries : List Expr) : sortFront large entries = RustDebugFullNormalize.sort entries := by
  by_cases h : entries.length ≤ 20
  · rw [sortFront_small large entries h, sort_eq]
  · have hl : 20 < entries.length := by omega
    rw [sortFront_large large entries hl]
    exact (RustDebugFullNormalize.sort_eq_of_sorted_perm entries (large entries)
      (hp entries hl) (hs entries hl)).symm

def alternatives (large : List Expr → List Expr) (entries : List Expr) : List Expr :=
  RustVecDedup.run Expr.sameKind (sortFront large entries)

theorem alternatives_small_eq (large : List Expr → List Expr) (entries : List Expr)
    (h : entries.length ≤ 20) :
    alternatives large entries = RustDebugFullNormalize.alternatives entries := by
  rw [alternatives, sortFront_small large entries h, sort_eq,
    RustVecDedup.run_eq_dedupAdjacent]
  rfl

theorem alternatives_small_existsUnique (large : List Expr → List Expr) (entries : List Expr)
    (h : entries.length ≤ 20) {x : Expr} (hx : x ∈ entries) :
    ∃! r, r ∈ alternatives large entries ∧ r.sameKind x = true := by
  rw [alternatives_small_eq large entries h]
  exact RustDebugKindRepresentatives.alternatives_existsUnique entries hx

theorem alternatives_small_least_debug (large : List Expr → List Expr) (entries : List Expr)
    (h : entries.length ≤ 20) {r x : Expr} (hr : r ∈ alternatives large entries)
    (hx : x ∈ entries) (hk : r.sameKind x = true) :
    RustDebugFullOrder.exprString r ≤ RustDebugFullOrder.exprString x := by
  rw [alternatives_small_eq large entries h] at hr
  exact RustDebugKindRepresentatives.alternatives_least_debug entries hr hx hk

def normalizeInsertion (r : Expr) : Expr := RustVecDedupNormalize.normalizeWithSort sort r

theorem normalizeInsertion_eq (r : Expr) :
    normalizeInsertion r = RustDebugFullNormalize.normalize r :=
  RustVecDedupNormalize.normalizeWithSort_eq_normalize sort sort_perm sort_sorted r

def normalizeWithLarge (large : List Expr → List Expr) (r : Expr) : Expr :=
  RustVecDedupNormalize.normalizeWithSort (sortFront large) r

theorem normalizeWithLarge_eq (large : List Expr → List Expr)
    (hp : ∀ entries, 20 < entries.length → (large entries).Perm entries)
    (hs : ∀ entries, 20 < entries.length → (large entries).Pairwise Ordered)
    (r : Expr) : normalizeWithLarge large r = RustDebugFullNormalize.normalize r := by
  have he : sortFront large = RustDebugFullNormalize.sort := funext (sortFront_eq large hp hs)
  simp only [normalizeWithLarge, he]
  exact RustVecDedupNormalize.normalize_eq r

mutual
  /-- Every alternative in the original tree has at most twenty branches. -/
  def SmallAlternatives : Expr → Prop
    | .concat parts _ => SmallLists parts
    | .alt branches _ => branches.length ≤ 20 ∧ SmallLists branches
    | .repeat body _ _ _ => SmallAlternatives body
    | _ => True
  termination_by r => sizeOf r
  decreasing_by
    all_goals simp_wf
    all_goals omega

  def SmallLists : List Expr → Prop
    | [] => True
    | r :: rs => SmallAlternatives r ∧ SmallLists rs
  termination_by rs => sizeOf rs
  decreasing_by
    all_goals simp_wf
    all_goals omega
end

theorem smallLists_iff (entries : List Expr) :
    SmallLists entries ↔ ∀ r ∈ entries, SmallAlternatives r := by
  induction entries with
  | nil => simp [SmallLists]
  | cons head tail ih => simp [SmallLists, ih]

theorem normalizeWithSort_small_agrees (large : List Expr → List Expr) (r : Expr) :
    SmallAlternatives r →
      RustVecDedupNormalize.normalizeWithSort (sortFront large) r =
        RustVecDedupNormalize.normalizeWithSort sort r := by
  induction r using Expr.rec
      (motive_2 := fun rs => SmallLists rs →
        rs.map (RustVecDedupNormalize.normalizeWithSort (sortFront large)) =
          rs.map (RustVecDedupNormalize.normalizeWithSort sort)) with
  | empty span | literal value span | charSet value span | anchorStart span | anchorEnd span =>
      intro _; simp only [RustVecDedupNormalize.normalizeWithSort]
  | concat parts span ih =>
      intro h
      simp only [SmallAlternatives] at h
      simp only [RustVecDedupNormalize.normalizeWithSort, ih h]
  | alt branches span ih =>
      intro h
      simp only [SmallAlternatives] at h
      simp only [RustVecDedupNormalize.normalizeWithSort, ih h.2]
      rw [sortFront_small large _ (by simpa only [List.length_map] using h.1)]
  | «repeat» body lo hi span ih =>
      intro h
      simp only [SmallAlternatives] at h
      simp only [RustVecDedupNormalize.normalizeWithSort, ih h]
  | nil _ => rfl
  | cons head tail ihHead ihTail h =>
      simp only [SmallLists] at h
      simp only [List.map_cons, ihHead h.1, ihTail h.2]

theorem normalizeWithLarge_small_eq (large : List Expr → List Expr) (r : Expr)
    (h : SmallAlternatives r) :
    normalizeWithLarge large r = RustDebugFullNormalize.normalize r := by
  rw [normalizeWithLarge, normalizeWithSort_small_agrees large r h]
  exact normalizeInsertion_eq r

theorem smallLists_subset {xs ys : List Expr} (h : SmallLists xs) (hs : ys ⊆ xs) :
    SmallLists ys := (smallLists_iff ys).mpr (fun r hr => (smallLists_iff xs).mp h r (hs hr))

theorem concatChildren_small {r : Expr} (h : SmallAlternatives r) :
    SmallLists (Expr.concatChildren r) := by
  cases r <;> simp_all [Expr.concatChildren, SmallAlternatives, SmallLists]

theorem flatten_small {entries : List Expr} (h : SmallLists entries) :
    SmallLists (entries.flatMap Expr.concatChildren) := by
  apply (smallLists_iff _).mpr
  intro child hc
  obtain ⟨r, hr, hc⟩ := List.mem_flatMap.mp hc
  exact (smallLists_iff _).mp (concatChildren_small ((smallLists_iff _).mp h r hr)) child hc

theorem collapseConcat_small (span : Span) (entries : List Expr) (h : SmallLists entries) :
    SmallAlternatives (Expr.collapseConcat span entries) := by
  cases entries with
  | nil => simp [Expr.collapseConcat, SmallAlternatives]
  | cons head tail =>
      cases tail with
      | nil => simpa only [SmallLists, and_true, Expr.collapseConcat] using h
      | cons next rest => simpa only [Expr.collapseConcat, SmallAlternatives] using h

theorem collapseAlt_small (span : Span) (entries : List Expr) (h : SmallLists entries)
    (hl : entries.length ≤ 20) : SmallAlternatives (Expr.collapseAlt span entries) := by
  cases entries with
  | nil => simp [Expr.collapseAlt, SmallAlternatives]
  | cons head tail =>
      cases tail with
      | nil => simpa only [SmallLists, and_true, Expr.collapseAlt] using h
      | cons next rest =>
          simp only [Expr.collapseAlt, SmallAlternatives]
          exact ⟨hl, h⟩

theorem normalize_small (r : Expr) :
    SmallAlternatives r → SmallAlternatives (RustDebugFullNormalize.normalize r) := by
  induction r using Expr.rec
      (motive_2 := fun rs => SmallLists rs → SmallLists (rs.map RustDebugFullNormalize.normalize)) with
  | empty span | literal value span | charSet value span | anchorStart span | anchorEnd span =>
      intro _; simp only [RustDebugFullNormalize.normalize, Expr.normalize, SmallAlternatives]
  | concat parts span ih =>
      intro h
      simp only [SmallAlternatives] at h
      simp only [RustDebugFullNormalize.normalize, Expr.normalize]
      change SmallAlternatives (Expr.collapseConcat span
        ((parts.map RustDebugFullNormalize.normalize).flatMap Expr.concatChildren))
      exact collapseConcat_small span _ (flatten_small (ih h))
  | alt branches span ih =>
      intro h
      simp only [SmallAlternatives] at h
      rw [RustDebugFullNormalize.normalize_alt]
      apply collapseAlt_small span _
      · exact smallLists_subset (ih h.2) (RustDebugFullNormalize.alternatives_subset _)
      · exact (RustDebugFullNormalize.alternatives_length_le _).trans
          (by simpa only [List.length_map] using h.1)
  | «repeat» body lo hi span ih =>
      intro h
      simp only [SmallAlternatives] at h
      simpa only [RustDebugFullNormalize.normalize, Expr.normalize, SmallAlternatives] using ih h
  | nil _ => simp only [List.map_nil, SmallLists]
  | cons head tail ihHead ihTail h =>
      simp only [SmallLists] at h
      simp only [List.map_cons, SmallLists]
      exact ⟨ihHead h.1, ihTail h.2⟩

theorem normalizeWithLarge_small_correct (large : List Expr → List Expr) (r : Expr)
    (h : SmallAlternatives r) : (normalizeWithLarge large r).denote = r.denote := by
  rw [normalizeWithLarge_small_eq large r h]
  exact RustDebugFullNormalize.normalize_correct r

theorem normalizeWithLarge_small_normalForm (large : List Expr → List Expr) (r : Expr)
    (h : SmallAlternatives r) : RustDebugNormalForm.NormalForm (normalizeWithLarge large r) := by
  rw [normalizeWithLarge_small_eq large r h]
  exact RustDebugNormalForm.normalize_normalForm r

theorem normalizeWithLarge_small_fixed_iff (large : List Expr → List Expr) (r : Expr)
    (h : SmallAlternatives r) :
    RustDebugNormalForm.NormalForm r ↔ normalizeWithLarge large r = r := by
  rw [normalizeWithLarge_small_eq large r h]
  exact RustDebugNormalForm.normalForm_iff_normalize_eq_self r

theorem normalizeWithLarge_small_idempotent (large : List Expr → List Expr) (r : Expr)
    (h : SmallAlternatives r) :
    normalizeWithLarge large (normalizeWithLarge large r) = normalizeWithLarge large r := by
  have he := normalizeWithLarge_small_eq large r h
  calc
    normalizeWithLarge large (normalizeWithLarge large r) =
        normalizeWithLarge large (RustDebugFullNormalize.normalize r) := congrArg _ he
    _ = RustDebugFullNormalize.normalize (RustDebugFullNormalize.normalize r) :=
      normalizeWithLarge_small_eq large _ (normalize_small r h)
    _ = RustDebugFullNormalize.normalize r := RustDebugNormalForm.normalize_idempotent r
    _ = normalizeWithLarge large r := he.symm

end RegexRel.RustInsertionSortNormalize
