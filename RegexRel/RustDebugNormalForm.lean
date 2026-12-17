module

public import RegexRel.RustDebugNormalFormLists

@[expose] public section

/-!
# Recursive normal forms and exact normalization idempotence

The invariant follows the source constructor cases. Concatenations have at
least two children, with no immediate Empty or Concat child. Alternatives
have at least two children, are ordered by complete Debug text, and contain
pairwise distinct exact kinds. Every retained child is recursively normal.
Nested alternatives are allowed because source normalization does not flatten
them. The resulting fixed-point theorem is equality of complete expressions,
including every retained span, not merely equality after erasure.
-/

namespace RegexRel.RustDebugNormalForm

open RustAstAdapter (Expr Span)
open RustDebugFullNormalize (normalize alternatives Ordered)

/-- Immediate concatenation children retain anchors but exclude the two
constructors consumed by `Expr.concatChildren`. -/
def ConcatAtom : Expr → Prop
  | .empty _ => False
  | .concat _ _ => False
  | _ => True

mutual
  /-- The recursive invariant for the exact source-shaped normalizer. -/
  def NormalForm : Expr → Prop
    | .concat parts _ =>
        2 ≤ parts.length ∧ NormalForms parts ∧ ∀ r ∈ parts, ConcatAtom r
    | .alt branches _ =>
        2 ≤ branches.length ∧ NormalForms branches ∧
          branches.Pairwise Ordered ∧
          branches.Pairwise (fun a b => a.sameKind b = false)
    | .repeat body _ _ _ => NormalForm body
    | _ => True
  termination_by r => sizeOf r
  decreasing_by
    all_goals simp_wf
    all_goals omega

  /-- All expressions in a child list satisfy the recursive invariant. -/
  def NormalForms : List Expr → Prop
    | [] => True
    | r :: rs => NormalForm r ∧ NormalForms rs
  termination_by rs => sizeOf rs
  decreasing_by
    all_goals simp_wf
    all_goals omega
end

theorem normalForms_iff (entries : List Expr) :
    NormalForms entries ↔ ∀ r ∈ entries, NormalForm r := by
  induction entries with
  | nil => simp [NormalForms]
  | cons head tail ih => simp [NormalForms, ih]

theorem normalForms_subset {xs ys : List Expr}
    (h : NormalForms xs) (hs : ys ⊆ xs) : NormalForms ys :=
  (normalForms_iff ys).mpr (fun r hr => (normalForms_iff xs).mp h r (hs hr))

theorem concatChildren_eq_singleton {r : Expr} (h : ConcatAtom r) :
    Expr.concatChildren r = [r] := by
  cases r <;> simp_all [ConcatAtom, Expr.concatChildren]

theorem concatChildren_normalForms {r : Expr} (h : NormalForm r) :
    NormalForms (Expr.concatChildren r) := by
  cases r with
  | empty span => simp [Expr.concatChildren, NormalForms]
  | concat parts span =>
      simp only [NormalForm] at h
      exact h.2.1
  | literal value span =>
      simpa only [Expr.concatChildren, NormalForms, and_true] using h
  | charSet value span =>
      simpa only [Expr.concatChildren, NormalForms, and_true] using h
  | alt value span =>
      simpa only [Expr.concatChildren, NormalForms, and_true] using h
  | «repeat» body lo hi span =>
      simpa only [Expr.concatChildren, NormalForms, and_true] using h
  | anchorStart span =>
      simpa only [Expr.concatChildren, NormalForms, and_true] using h
  | anchorEnd span =>
      simpa only [Expr.concatChildren, NormalForms, and_true] using h

theorem concatChildren_concatAtoms {r : Expr} (h : NormalForm r) :
    ∀ child ∈ Expr.concatChildren r, ConcatAtom child := by
  cases r with
  | concat parts span =>
      simp only [NormalForm] at h
      exact h.2.2
  | empty span => simp [Expr.concatChildren, ConcatAtom]
  | literal value span => simp [Expr.concatChildren, ConcatAtom]
  | charSet value span => simp [Expr.concatChildren, ConcatAtom]
  | alt value span => simp [Expr.concatChildren, ConcatAtom]
  | «repeat» body lo hi span => simp [Expr.concatChildren, ConcatAtom]
  | anchorStart span => simp [Expr.concatChildren, ConcatAtom]
  | anchorEnd span => simp [Expr.concatChildren, ConcatAtom]

theorem flatten_normalForms {entries : List Expr} (h : NormalForms entries) :
    NormalForms (entries.flatMap Expr.concatChildren) := by
  apply (normalForms_iff _).mpr
  intro child hc
  obtain ⟨r, hr, hc⟩ := List.mem_flatMap.mp hc
  exact (normalForms_iff _).mp
    (concatChildren_normalForms ((normalForms_iff _).mp h r hr)) child hc

theorem flatten_concatAtoms {entries : List Expr} (h : NormalForms entries) :
    ∀ child ∈ entries.flatMap Expr.concatChildren, ConcatAtom child := by
  intro child hc
  obtain ⟨r, hr, hc⟩ := List.mem_flatMap.mp hc
  exact concatChildren_concatAtoms ((normalForms_iff _).mp h r hr) child hc

theorem collapseConcat_normalForm (span : Span) (entries : List Expr)
    (hn : NormalForms entries) (ha : ∀ r ∈ entries, ConcatAtom r) :
    NormalForm (Expr.collapseConcat span entries) := by
  cases entries with
  | nil => simp [Expr.collapseConcat, NormalForm]
  | cons head tail =>
      cases tail with
      | nil => simpa only [NormalForms, and_true, Expr.collapseConcat] using hn
      | cons next rest =>
          simp only [Expr.collapseConcat, NormalForm]
          exact ⟨by simp, hn, ha⟩

theorem collapseAlt_normalForm (span : Span) (entries : List Expr)
    (hn : NormalForms entries) (hs : entries.Pairwise Ordered)
    (hd : entries.Pairwise (fun a b => a.sameKind b = false)) :
    NormalForm (Expr.collapseAlt span entries) := by
  cases entries with
  | nil => simp [Expr.collapseAlt, NormalForm]
  | cons head tail =>
      cases tail with
      | nil => simpa only [NormalForms, and_true, Expr.collapseAlt] using hn
      | cons next rest =>
          simp only [Expr.collapseAlt, NormalForm]
          exact ⟨by simp, hn, hs, hd⟩

theorem collapseConcat_eq_of_length (span : Span) (entries : List Expr)
    (h : 2 ≤ entries.length) : Expr.collapseConcat span entries = .concat entries span := by
  cases entries with
  | nil => simp at h
  | cons head tail => cases tail with
    | nil => simp at h
    | cons next rest => rfl

theorem collapseAlt_eq_of_length (span : Span) (entries : List Expr)
    (h : 2 ≤ entries.length) : Expr.collapseAlt span entries = .alt entries span := by
  cases entries with
  | nil => simp at h
  | cons head tail => cases tail with
    | nil => simp at h
    | cons next rest => rfl

/-- One recursive normalization pass produces the structural invariant. -/
theorem normalize_normalForm (r : Expr) : NormalForm (normalize r) := by
  induction r using Expr.rec
      (motive_2 := fun rs => NormalForms (rs.map normalize)) with
  | empty span | literal value span | charSet value span | anchorStart span | anchorEnd span =>
      simp only [normalize, Expr.normalize, NormalForm]
  | concat parts span ih =>
      simp only [normalize, Expr.normalize]
      change NormalForm
        (Expr.collapseConcat span ((parts.map normalize).flatMap Expr.concatChildren))
      exact collapseConcat_normalForm span _ (flatten_normalForms ih) (flatten_concatAtoms ih)
  | alt branches span ih =>
      rw [RustDebugFullNormalize.normalize_alt]
      exact collapseAlt_normalForm span _
        (normalForms_subset ih (RustDebugFullNormalize.alternatives_subset _))
        (RustDebugFullNormalize.alternatives_sorted _)
        (RustDebugKindRepresentatives.alternatives_pairwise_distinctKinds _)
  | «repeat» body lo hi span ih =>
      simpa only [normalize, Expr.normalize, NormalForm] using ih
  | nil => simp only [List.map_nil, NormalForms]
  | cons head tail ihHead ihTail =>
      simp only [List.map_cons, NormalForms]
      exact ⟨ihHead, ihTail⟩

/-- A structurally normal expression is fixed with all source metadata intact. -/
theorem normalize_eq_self_of_normalForm (r : Expr) (h : NormalForm r) :
    normalize r = r := by
  revert h
  induction r using Expr.rec
      (motive_2 := fun rs => NormalForms rs → rs.map normalize = rs) with
  | empty span | literal value span | charSet value span | anchorStart span | anchorEnd span =>
      intro _; simp only [normalize, Expr.normalize]
  | concat parts span ih =>
      intro h
      simp only [NormalForm] at h
      simp only [normalize, Expr.normalize]
      change Expr.collapseConcat span
        ((parts.map normalize).flatMap Expr.concatChildren) = .concat parts span
      rw [ih h.2.1, RustDebugNormalFormLists.flatMap_concatChildren_eq_self parts
        (fun r hr => concatChildren_eq_singleton (h.2.2 r hr))]
      exact collapseConcat_eq_of_length span parts h.1
  | alt branches span ih =>
      intro h
      simp only [NormalForm] at h
      rw [RustDebugFullNormalize.normalize_alt, ih h.2.1,
        RustDebugNormalFormLists.alternatives_eq_self_of_sorted_distinct branches h.2.2.1 h.2.2.2]
      exact collapseAlt_eq_of_length span branches h.1
  | «repeat» body lo hi span ih =>
      intro h
      simp only [NormalForm] at h
      simp only [normalize, Expr.normalize]
      change Expr.repeat (normalize body) lo hi span = Expr.repeat body lo hi span
      rw [ih h]
  | nil hn => rfl
  | cons head tail ihHead ihTail hn =>
      simp only [NormalForms] at hn
      simp only [List.map_cons, ihHead hn.1, ihTail hn.2]

/-- Exact AST idempotence includes the current and all descendant spans. -/
theorem normalize_idempotent (r : Expr) : normalize (normalize r) = normalize r :=
  normalize_eq_self_of_normalForm (normalize r) (normalize_normalForm r)

/-- Any sorting implementation satisfying the existing sorted-permutation
contract inherits exact idempotence of the complete recursive normalizer. -/
theorem normalizeWithSort_idempotent (algorithm : List Expr → List Expr)
    (hperm : ∀ entries, (algorithm entries).Perm entries)
    (hordered : ∀ entries, (algorithm entries).Pairwise Ordered) (r : Expr) :
    RustDebugFullNormalize.normalizeWithSort algorithm
      (RustDebugFullNormalize.normalizeWithSort algorithm r) =
        RustDebugFullNormalize.normalizeWithSort algorithm r := by
  simp only [RustDebugFullNormalize.normalizeWithSort_agrees algorithm hperm hordered,
    normalize_idempotent]

/-- The structural invariant characterizes exactly the fixed points. -/
theorem normalForm_iff_normalize_eq_self (r : Expr) :
    NormalForm r ↔ normalize r = r := by
  constructor
  · exact normalize_eq_self_of_normalForm r
  · intro h
    simpa only [h] using normalize_normalForm r

end RegexRel.RustDebugNormalForm
