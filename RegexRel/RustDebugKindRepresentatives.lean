module

public import RegexRel.RustDebugFullNormalize
public import RegexRel.RustDebugKindContiguity

@[expose] public section

/-!
# Least full-Debug representatives of kind classes

The source keeps the first element of each adjacent equal-kind run after
sorting complete expressions. Generic list lemmas separate the two necessary
facts: sorted traversal retains a preceding representative for each input,
and convexity makes equal-key runs globally unique. Their concrete instance
uses the exact `Expr.sameKind` relation, preserving all descendant spans.
-/

namespace RegexRel.RustDebugKindRepresentatives

open RustAstAdapter (Expr)
open RustDebugFullOrder (kindString)
open RustDebugFullNormalize (sort alternatives Ordered)

section Generic

universe u v
variable {T : Type u} {K : Type v}

open RustNormalization (dedupTail dedupAdjacent dedupTail_subset)

/-- Each input has a retained representative that occurs no later in the order.
This statement needs no convexity assumption. -/
theorem dedupTail_ordered_representative
    (key : T → K) (same : T → T → Bool)
    (hsame : ∀ a b, same a b = true ↔ key a = key b)
    (R : T → T → Prop) (hrefl : ∀ a, R a a)
    (previous : T) (entries : List T) (hs : (previous :: entries).Pairwise R) :
    ∀ x ∈ previous :: entries,
      ∃ r ∈ previous :: dedupTail same previous entries, key r = key x ∧ R r x := by
  induction entries generalizing previous with
  | nil =>
      intro x hx
      have h : x = previous := by simpa only [List.mem_singleton] using hx
      subst x
      exact ⟨previous, by simp, rfl, hrefl previous⟩
  | cons head tail ih =>
      obtain ⟨hprev, htail⟩ := List.pairwise_cons.mp hs
      by_cases heq : same head previous = true
      · simp only [dedupTail, heq, ite_true]
        have hskip : (previous :: tail).Pairwise R := List.pairwise_cons.mpr
          ⟨fun y hy => hprev y (List.mem_cons_of_mem head hy), htail.tail⟩
        intro x hx
        rcases List.mem_cons.mp hx with hxp | hx
        · exact ih previous hskip x (List.mem_cons.mpr (Or.inl hxp))
        · rcases List.mem_cons.mp hx with hxh | hx
          · subst x
            exact ⟨previous, by simp, ((hsame head previous).mp heq).symm,
              hprev head (by simp)⟩
          · exact ih previous hskip x (List.mem_cons_of_mem previous hx)
      · simp only [dedupTail, heq, Bool.false_eq_true, ite_false]
        intro x hx
        rcases List.mem_cons.mp hx with hxp | hx
        · subst x
          exact ⟨previous, by simp, rfl, hrefl previous⟩
        · obtain ⟨r, hr, hk, hle⟩ := ih head htail x hx
          exact ⟨r, List.mem_cons_of_mem previous hr, hk, hle⟩

/-- Convex key classes turn adjacent deduplication into global key uniqueness. -/
theorem dedupTail_pairwise_distinct
    (key : T → K) (same : T → T → Bool)
    (hsame : ∀ a b, same a b = true ↔ key a = key b)
    (R : T → T → Prop)
    (hconvex : ∀ {x y z}, R x y → R y z → key x = key z → key x = key y)
    (previous : T) (entries : List T) (hs : (previous :: entries).Pairwise R) :
    (previous :: dedupTail same previous entries).Pairwise (fun a b => key a ≠ key b) := by
  induction entries generalizing previous with
  | nil => simp [dedupTail]
  | cons head tail ih =>
      obtain ⟨hprev, htail⟩ := List.pairwise_cons.mp hs
      by_cases heq : same head previous = true
      · simp only [dedupTail, heq, ite_true]
        exact ih previous (List.pairwise_cons.mpr
          ⟨fun y hy => hprev y (List.mem_cons_of_mem head hy), htail.tail⟩)
      · simp only [dedupTail, heq, Bool.false_eq_true, ite_false]
        apply List.pairwise_cons.mpr
        refine ⟨?_, ih head htail⟩
        intro z hz hkey
        rcases List.mem_cons.mp hz with hzh | hz
        · subst z
          exact heq ((hsame head previous).mpr hkey.symm)
        · have hz' := dedupTail_subset same head tail hz
          have hkey' := hconvex (hprev head (by simp))
            ((List.pairwise_cons.mp htail).1 z hz') hkey
          exact heq ((hsame head previous).mpr hkey'.symm)

theorem dedupAdjacent_ordered_representative
    (key : T → K) (same : T → T → Bool)
    (hsame : ∀ a b, same a b = true ↔ key a = key b)
    (R : T → T → Prop) (hrefl : ∀ a, R a a)
    (entries : List T) (hs : entries.Pairwise R) :
    ∀ x ∈ entries,
      ∃ r ∈ dedupAdjacent same entries, key r = key x ∧ R r x := by
  cases entries with
  | nil => simp
  | cons previous entries =>
      exact dedupTail_ordered_representative key same hsame R hrefl previous entries hs

theorem dedupAdjacent_pairwise_distinct
    (key : T → K) (same : T → T → Bool)
    (hsame : ∀ a b, same a b = true ↔ key a = key b)
    (R : T → T → Prop)
    (hconvex : ∀ {x y z}, R x y → R y z → key x = key z → key x = key y)
    (entries : List T) (hs : entries.Pairwise R) :
    (dedupAdjacent same entries).Pairwise (fun a b => key a ≠ key b) := by
  cases entries with
  | nil => simp [dedupAdjacent]
  | cons previous entries =>
      exact dedupTail_pairwise_distinct key same hsame R hconvex previous entries hs

theorem eq_of_mem_of_key_eq (key : T → K) {entries : List T}
    (h : entries.Pairwise (fun a b => key a ≠ key b))
    {a b : T} (ha : a ∈ entries) (hb : b ∈ entries) (hab : key a = key b) : a = b := by
  have hp : entries.Pairwise (fun a b => key a = key b → a = b) :=
    h.imp fun hne heq => False.elim (hne heq)
  have hq : entries.Pairwise (flip (fun a b => key a = key b → a = b)) :=
    h.imp fun hne heq => False.elim (hne heq.symm)
  exact List.Pairwise.forall_of_forall_of_flip (fun _ _ _ => rfl) hp hq ha hb hab

end Generic

theorem sameKind_iff_kindString (a b : Expr) :
    a.sameKind b = true ↔ kindString a = kindString b :=
  (RustDebugFullOrder.kindString_eq_iff_sameKind a b).symm

@[simp] theorem sameKind_refl (r : Expr) : r.sameKind r = true :=
  (sameKind_iff_kindString r r).mpr rfl

theorem sameKind_symm {a b : Expr} (h : a.sameKind b = true) :
    b.sameKind a = true :=
  (sameKind_iff_kindString b a).mpr ((sameKind_iff_kindString a b).mp h).symm

theorem sameKind_trans {a b c : Expr}
    (hab : a.sameKind b = true) (hbc : b.sameKind c = true) : a.sameKind c = true :=
  (sameKind_iff_kindString a c).mpr
    (((sameKind_iff_kindString a b).mp hab).trans ((sameKind_iff_kindString b c).mp hbc))

/-- Each original expression has a retained expression of the same kind whose
full Debug text is no greater. Equal full expressions may occur repeatedly in
the input. -/
theorem alternatives_ordered_representative (entries : List Expr)
    {x : Expr} (hx : x ∈ entries) :
    ∃ r ∈ alternatives entries, r.sameKind x = true ∧ RustDebugFullOrder.le r x = true := by
  obtain ⟨r, hr, hk, hle⟩ := dedupAdjacent_ordered_representative
    kindString Expr.sameKind sameKind_iff_kindString Ordered RustDebugFullOrder.le_refl
    (sort entries) (RustDebugFullNormalize.sort_sorted entries) x
    ((RustDebugFullNormalize.mem_sort entries x).mpr hx)
  exact ⟨r, hr, (sameKind_iff_kindString r x).mpr hk, hle⟩

/-- Kind coverage does not discard any original equivalence class. -/
theorem alternatives_covers (entries : List Expr) {x : Expr} (hx : x ∈ entries) :
    ∃ r ∈ alternatives entries, r.sameKind x = true := by
  obtain ⟨r, hr, hk, _⟩ := alternatives_ordered_representative entries hx
  exact ⟨r, hr, hk⟩

/-- The concrete prefix/lexer theorem discharges convexity, with no extra
premise about the formatter or source expressions. -/
theorem alternatives_pairwise_distinct_kindStrings (entries : List Expr) :
    (alternatives entries).Pairwise (fun a b => kindString a ≠ kindString b) := by
  apply dedupAdjacent_pairwise_distinct kindString Expr.sameKind
    sameKind_iff_kindString Ordered ?_ (sort entries)
    (RustDebugFullNormalize.sort_sorted entries)
  intro x y z hxy hyz hxz
  exact (sameKind_iff_kindString x y).mp
    (RustDebugKindContiguity.sameKind_of_between hxy hyz
      ((sameKind_iff_kindString x z).mpr hxz))

/-- Distinct occurrences anywhere in the output have different kinds. -/
theorem alternatives_pairwise_distinctKinds (entries : List Expr) :
    (alternatives entries).Pairwise (fun a b => a.sameKind b = false) := by
  apply (alternatives_pairwise_distinct_kindStrings entries).imp
  intro a b hne
  exact Bool.eq_false_iff.mpr (fun h => hne ((sameKind_iff_kindString a b).mp h))

theorem alternatives_kindStrings_nodup (entries : List Expr) :
    ((alternatives entries).map kindString).Nodup :=
  List.pairwise_map.mpr (alternatives_pairwise_distinct_kindStrings entries)

theorem alternatives_nodup (entries : List Expr) : (alternatives entries).Nodup :=
  (alternatives_pairwise_distinct_kindStrings entries).imp
    (fun hne heq => hne (congrArg kindString heq))

/-- Two retained members of one kind are the same full expression, including
the current span. The pairwise theorem also excludes repeated occurrences. -/
theorem alternatives_unique {entries : List Expr} {r s : Expr}
    (hr : r ∈ alternatives entries) (hs : s ∈ alternatives entries)
    (hkind : r.sameKind s = true) : r = s :=
  eq_of_mem_of_key_eq kindString (alternatives_pairwise_distinct_kindStrings entries)
    hr hs ((sameKind_iff_kindString r s).mp hkind)

/-- Every input kind has exactly one retained full expression. -/
theorem alternatives_existsUnique (entries : List Expr) {x : Expr} (hx : x ∈ entries) :
    ∃! r, r ∈ alternatives entries ∧ r.sameKind x = true := by
  obtain ⟨r, hr, hk⟩ := alternatives_covers entries hx
  refine ⟨r, ⟨hr, hk⟩, ?_⟩
  intro s hs
  exact alternatives_unique hs.1 hr (sameKind_trans hs.2 (sameKind_symm hk))

/-- The unique retained kind representative is no greater than every original
member of that kind under the complete, span-sensitive Debug comparison. -/
theorem alternatives_minimal (entries : List Expr) {r x : Expr}
    (hr : r ∈ alternatives entries) (hx : x ∈ entries)
    (hkind : r.sameKind x = true) : RustDebugFullOrder.le r x = true := by
  obtain ⟨s, hs, hk, hle⟩ := alternatives_ordered_representative entries hx
  have hrs : r = s := alternatives_unique hr hs (sameKind_trans hkind (sameKind_symm hk))
  simpa only [hrs] using hle

theorem alternatives_least_debug (entries : List Expr) {r x : Expr}
    (hr : r ∈ alternatives entries) (hx : x ∈ entries) (hkind : r.sameKind x = true) :
    RustDebugFullOrder.exprString r ≤ RustDebugFullOrder.exprString x :=
  (RustDebugFullOrder.le_iff r x).mp (alternatives_minimal entries hr hx hkind)

/-- This exact membership characterization determines the representatives from
the input values alone. Antisymmetry includes spans, so tied minimum full Debug
strings cannot denote different retained expressions. -/
theorem mem_alternatives_iff_minimal (entries : List Expr) (r : Expr) :
    r ∈ alternatives entries ↔
      r ∈ entries ∧ ∀ x ∈ entries, r.sameKind x = true → RustDebugFullOrder.le r x = true := by
  constructor
  · intro hr
    exact ⟨RustDebugFullNormalize.alternatives_subset entries hr,
      fun x hx hk => alternatives_minimal entries hr hx hk⟩
  · rintro ⟨hr, hmin⟩
    obtain ⟨s, hs, hk, hle⟩ := alternatives_ordered_representative entries hr
    have hrs : r = s := RustDebugFullOrder.le_antisymm
      (hmin s (RustDebugFullNormalize.alternatives_subset entries hs) (sameKind_symm hk)) hle
    rw [hrs]
    exact hs

/-- Filtering by one represented kind yields a singleton list, not merely a
unique value that could have occurred more than once. -/
theorem alternatives_filter_sameKind (entries : List Expr) {x r : Expr}
    (hr : r ∈ alternatives entries) (hkind : r.sameKind x = true) :
    (alternatives entries).filter (fun s => s.sameKind x) = [r] := by
  apply List.Perm.eq_singleton
  apply (List.perm_ext_iff_of_nodup
    ((alternatives_nodup entries).filter (fun s => s.sameKind x))
    (List.nodup_singleton r)).mpr
  intro s
  simp only [List.mem_filter, List.mem_singleton]
  constructor
  · rintro ⟨hs, hk⟩
    exact alternatives_unique hs hr (sameKind_trans hk (sameKind_symm hkind))
  · intro hs
    subst s
    exact ⟨hr, hkind⟩

/-- Exactly one occurrence survives for every kind present in the input. -/
theorem alternatives_class_count (entries : List Expr) {x : Expr} (hx : x ∈ entries) :
    ((alternatives entries).filter (fun r => r.sameKind x)).length = 1 := by
  obtain ⟨r, hr, hk⟩ := alternatives_covers entries hx
  rw [alternatives_filter_sameKind entries hr hk]
  rfl

/-- The retained kind classes are exactly the input kind classes. -/
theorem alternatives_classes_exact (entries : List Expr) (x : Expr) :
    (∃ r ∈ alternatives entries, r.sameKind x = true) ↔
      ∃ r ∈ entries, r.sameKind x = true := by
  constructor
  · rintro ⟨r, hr, hk⟩
    exact ⟨r, RustDebugFullNormalize.alternatives_subset entries hr, hk⟩
  · rintro ⟨r, hr, hk⟩
    obtain ⟨s, hs, hsr⟩ := alternatives_covers entries hr
    exact ⟨s, hs, sameKind_trans hsr hk⟩

end RegexRel.RustDebugKindRepresentatives
