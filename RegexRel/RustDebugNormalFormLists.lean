module

public import RegexRel.RustDebugKindRepresentatives

@[expose] public section

/-!
# Fixed lists in the full-Debug normalizer

An already sorted list of distinct source kinds is fixed by the exact
sort-then-adjacent-dedup operation. The generic deduplication lemmas retain
the source callback's later-element-first orientation.
-/

namespace RegexRel.RustDebugNormalFormLists

open RustAstAdapter (Expr)
open RustDebugFullNormalize (Ordered alternatives)
open RustNormalization (dedupTail dedupAdjacent)

section Generic

universe u
variable {T : Type u}

/-- A run tail with no successful comparison is unchanged. The pairwise
relation deliberately calls `same` with its later argument first. -/
theorem dedupTail_of_pairwise (same : T → T → Bool)
    (previous : T) (entries : List T)
    (h : (previous :: entries).Pairwise (fun a b => same b a = false)) :
    dedupTail same previous entries = entries := by
  induction entries generalizing previous with
  | nil => rfl
  | cons head tail ih =>
      obtain ⟨hprevious, htail⟩ := List.pairwise_cons.mp h
      have hhead : same head previous = false := hprevious head (by simp)
      simp only [dedupTail, hhead, Bool.false_eq_true, ite_false, ih head htail]

/-- Adjacent deduplication fixes any list whose earlier/later pairs fail
the callback in the orientation used by the source. -/
theorem dedupAdjacent_of_pairwise (same : T → T → Bool) (entries : List T)
    (h : entries.Pairwise (fun a b => same b a = false)) :
    dedupAdjacent same entries = entries := by
  cases entries with
  | nil => rfl
  | cons head tail =>
      simp only [dedupAdjacent, dedupTail_of_pairwise same head tail h]

end Generic

/-- Full Debug sorting and source-kind deduplication fix sorted,
pairwise-kind-distinct lists. Nested alternatives are allowed as entries. -/
theorem alternatives_eq_self_of_sorted_distinct (entries : List Expr)
    (hs : entries.Pairwise Ordered)
    (hd : entries.Pairwise (fun a b => a.sameKind b = false)) :
    alternatives entries = entries := by
  rw [alternatives, RustDebugFullNormalize.sort_of_sorted entries hs]
  apply dedupAdjacent_of_pairwise
  apply hd.imp
  intro a b hab
  apply Bool.eq_false_iff.mpr
  intro hba
  have hab' := RustDebugKindRepresentatives.sameKind_symm hba
  simp only [hab, Bool.false_eq_true] at hab'

/-- Flattening preserves a list whose children all expand to singletons. -/
theorem flatMap_concatChildren_eq_self (entries : List Expr)
    (h : ∀ r ∈ entries, Expr.concatChildren r = [r]) :
    entries.flatMap Expr.concatChildren = entries := by
  induction entries with
  | nil => rfl
  | cons head tail ih =>
      have hhead := h head (by simp)
      have htail : ∀ r ∈ tail, Expr.concatChildren r = [r] :=
        fun r hr => h r (List.mem_cons_of_mem head hr)
      simp only [List.flatMap_cons, hhead, ih htail, List.singleton_append]

end RegexRel.RustDebugNormalFormLists
