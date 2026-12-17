module

public import RegexRel.CegarFreshness
public import Mathlib.Data.List.Sort

@[expose] public section

/-!
# Rust-style n-ary normalization

The production CEGAR normalizer keeps an n-ary tree: it flattens immediate
concatenations, removes epsilon children, sorts alternatives, removes adjacent
duplicates, and represents an empty alternative by an empty class. These are
different operations from `PublicAst.normalize`, which lowers to a binary core.

The executable definitions below separate two representation contracts. `le`
is the source ordering (Rust uses full Debug text, including spans); `same`
is adjacent kind equality. Language preservation needs no ordering laws, only
that a successful equality test compares equal languages. Neither the specific
Debug formatter nor Rust's sort implementation is identified with merge sort.
The carrier-polymorphic lemmas can also be instantiated with a span-bearing AST.
-/

universe u v w

namespace RegexRel.RustNormalization

open PublicAst

variable {C : Type u} {α : Type v} {T : Type w}

theorem concatLanguages_append (xs ys : List (Language α)) :
    concatLanguages (xs ++ ys) = concatLanguages xs * concatLanguages ys := by
  induction xs with
  | nil => simp [concatLanguages]
  | cons x xs ih => simp [concatLanguages, ih, mul_assoc]

theorem concatLanguages_flatMap (meaning : T → Language α) (expand : T → List T)
    (hexpand : ∀ x, concatLanguages ((expand x).map meaning) = meaning x)
    (xs : List T) :
    concatLanguages ((xs.flatMap expand).map meaning) =
      concatLanguages (xs.map meaning) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.map_append, concatLanguages_append,
        hexpand, List.map_cons, concatLanguages, ih]

theorem mem_union_map (meaning : T → Language α) (xs : List T) (word : List α) :
    word ∈ unionLanguages (xs.map meaning) ↔ ∃ x ∈ xs, word ∈ meaning x := by
  induction xs with
  | nil => simp [unionLanguages]
  | cons x xs ih =>
      simp only [List.map_cons, unionLanguages, Language.mem_add, ih,
        List.mem_cons, exists_eq_or_imp]

theorem union_map_perm (meaning : T → Language α) {xs ys : List T}
    (h : xs.Perm ys) :
    unionLanguages (xs.map meaning) = unionLanguages (ys.map meaning) := by
  ext word
  simp only [mem_union_map, h.mem_iff]

/-- Retain the first element of each adjacent run, as `Vec::dedup_by` does.
The comparison is called with the later element first. -/
def dedupTail (same : T → T → Bool) (previous : T) : List T → List T
  | [] => []
  | x :: xs =>
      if same x previous then dedupTail same previous xs
      else x :: dedupTail same x xs

def dedupAdjacent (same : T → T → Bool) : List T → List T
  | [] => []
  | x :: xs => x :: dedupTail same x xs

theorem dedupTail_subset (same : T → T → Bool) (previous : T) (xs : List T) :
    dedupTail same previous xs ⊆ xs := by
  induction xs generalizing previous with
  | nil => simp [dedupTail]
  | cons x xs ih =>
      intro y hy
      simp only [dedupTail] at hy
      split at hy
      · exact List.mem_cons_of_mem x (ih previous hy)
      · rcases List.mem_cons.mp hy with h | h
        · exact List.mem_cons.mpr (Or.inl h)
        · exact List.mem_cons_of_mem x (ih x h)

theorem dedupAdjacent_subset (same : T → T → Bool) (xs : List T) :
    dedupAdjacent same xs ⊆ xs := by
  cases xs with
  | nil => simp [dedupAdjacent]
  | cons x xs =>
      intro y hy
      rcases List.mem_cons.mp hy with h | h
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons_of_mem x (dedupTail_subset same x xs h)

theorem dedupTail_correct (meaning : T → Language α) (same : T → T → Bool)
    (hsame : ∀ x y, same x y = true → meaning x = meaning y)
    (previous : T) (xs : List T) :
    meaning previous + unionLanguages ((dedupTail same previous xs).map meaning) =
      meaning previous + unionLanguages (xs.map meaning) := by
  induction xs generalizing previous with
  | nil => rfl
  | cons x xs ih =>
      by_cases h : same x previous = true
      · simp only [dedupTail, h, if_true, List.map_cons, unionLanguages]
        rw [ih previous, hsame x previous h]
        rw [← add_assoc, Language.add_self]
      · simp only [dedupTail, h, Bool.false_eq_true, if_false, List.map_cons,
          unionLanguages]
        rw [ih x]

theorem dedupAdjacent_correct (meaning : T → Language α) (same : T → T → Bool)
    (hsame : ∀ x y, same x y = true → meaning x = meaning y) (xs : List T) :
    unionLanguages ((dedupAdjacent same xs).map meaning) =
      unionLanguages (xs.map meaning) := by
  cases xs with
  | nil => rfl
  | cons x xs => exact dedupTail_correct meaning same hsame x xs

/-- Any comparator is safe for union semantics: sorting only permutes. -/
def sortDedup (le same : T → T → Bool) (xs : List T) : List T :=
  dedupAdjacent same (xs.mergeSort le)

theorem sortDedup_correct (meaning : T → Language α) (le same : T → T → Bool)
    (hsame : ∀ x y, same x y = true → meaning x = meaning y) (xs : List T) :
    unionLanguages ((sortDedup le same xs).map meaning) =
      unionLanguages (xs.map meaning) := by
  rw [sortDedup, dedupAdjacent_correct meaning same hsame]
  exact union_map_perm meaning (List.mergeSort_perm xs le)

theorem sortDedup_subset (le same : T → T → Bool) (xs : List T) :
    sortDedup le same xs ⊆ xs := by
  intro x hx
  exact (List.mergeSort_perm xs le).mem_iff.mp (dedupAdjacent_subset same _ hx)

/-- Only immediate concatenations are expanded; epsilon is the only dropped
constructor. In particular, an atom denoting the empty language is retained. -/
def concatChildren : PublicAst C → List (PublicAst C)
  | .empty => []
  | .concat parts => parts
  | r => [r]

def collapseConcat : List (PublicAst C) → PublicAst C
  | [] => .empty
  | [r] => r
  | rs => .concat rs

def collapseAlt (emptyClass : C) : List (PublicAst C) → PublicAst C
  | [] => .atom emptyClass
  | [r] => r
  | rs => .alt rs

theorem concatChildren_correct (test : C → α → Bool) (r : PublicAst C) :
    concatLanguages ((concatChildren r).map (denote test)) = denote test r := by
  cases r <;>
    simp only [concatChildren, List.map_nil, List.map_cons, concatLanguages, mul_one] <;>
    simp only [denote, concatLanguages]

theorem collapseConcat_correct (test : C → α → Bool) (rs : List (PublicAst C)) :
    denote test (collapseConcat rs) = concatLanguages (rs.map (denote test)) := by
  cases rs with
  | nil => simp only [collapseConcat, denote, List.map_nil, concatLanguages]
  | cons r rs =>
      cases rs with
      | nil => simp [collapseConcat, concatLanguages]
      | cons s rs => simp only [collapseConcat, denote]

theorem collapseAlt_correct (test : C → α → Bool) (emptyClass : C)
    (hempty : ∀ a, test emptyClass a = false) (rs : List (PublicAst C)) :
    denote test (collapseAlt emptyClass rs) = unionLanguages (rs.map (denote test)) := by
  cases rs with
  | nil =>
      simpa only [collapseAlt, List.map_nil, unionLanguages, denote_empty_alt] using
        empty_class_eq_empty_alt test emptyClass hempty
  | cons r rs =>
      cases rs with
      | nil => simp [collapseAlt, unionLanguages]
      | cons s rs => simp only [collapseAlt, denote]

/-- The production n-ary rewrite pattern on span-erased public syntax.
`PublicAst.normalize` can subsequently lower its result to the verified core. -/
def normalize (emptyClass : C) (le same : PublicAst C → PublicAst C → Bool) :
    PublicAst C → PublicAst C
  | .empty => .empty
  | .atom c => .atom c
  | .concat parts =>
      collapseConcat ((parts.map (normalize emptyClass le same)).flatMap concatChildren)
  | .alt branches =>
      collapseAlt emptyClass (sortDedup le same (branches.map (normalize emptyClass le same)))
  | .repeat body lo hi => .repeat (normalize emptyClass le same body) lo hi

theorem normalize_correct (test : C → α → Bool) (emptyClass : C)
    (le same : PublicAst C → PublicAst C → Bool)
    (hempty : ∀ a, test emptyClass a = false)
    (hsame : ∀ r s, same r s = true → denote test r = denote test s)
    (r : PublicAst C) :
    denote test (normalize emptyClass le same r) = denote test r := by
  induction r using PublicAst.rec
      (motive_2 := fun rs =>
        rs.map (fun r => denote test (normalize emptyClass le same r)) =
          rs.map (denote test)) with
  | empty => simp only [normalize]
  | atom c => simp only [normalize]
  | alt rs ih =>
      simp only [normalize, collapseAlt_correct test emptyClass hempty,
        sortDedup_correct (denote test) le same hsame, List.map_map, Function.comp_def,
        ih, denote]
  | concat rs ih =>
      simp only [normalize, collapseConcat_correct,
        concatLanguages_flatMap (denote test) concatChildren (concatChildren_correct test),
        List.map_map, Function.comp_def, ih, denote]
  | «repeat» body lo hi ih =>
      cases hi <;> simp only [normalize, denote, ih]
  | nil => rfl
  | cons r rs ihr ihs => simp only [List.map_cons, ihr, ihs]

theorem normalize_then_lower_correct [DecidableEq C] (test : C → α → Bool)
    (emptyClass : C) (le same : PublicAst C → PublicAst C → Bool)
    (hempty : ∀ a, test emptyClass a = false)
    (hsame : ∀ r s, same r s = true → denote test r = denote test s)
    (r : PublicAst C) :
    Regex.denote test (PublicAst.normalize (normalize emptyClass le same r)) =
      denote test r := by
  rw [PublicAst.normalize_correct, normalize_correct test emptyClass le same hempty hsame]

open CegarFreshness CegarAbstraction

theorem concatChildren_atoms (r : PublicAst C) :
    (concatChildren r).flatMap publicAtoms = publicAtoms r := by
  cases r <;> simp [concatChildren, publicAtoms]

theorem flattenConcat_atoms (rs : List (PublicAst C)) :
    (rs.flatMap concatChildren).flatMap publicAtoms = rs.flatMap publicAtoms := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      simp only [List.flatMap_cons, List.flatMap_append, concatChildren_atoms, ih]

theorem collapseConcat_atoms (rs : List (PublicAst C)) :
    publicAtoms (collapseConcat rs) = rs.flatMap publicAtoms := by
  cases rs with
  | nil => simp only [collapseConcat, publicAtoms, List.flatMap_nil]
  | cons r rs =>
      cases rs with
      | nil => simp [collapseConcat]
      | cons s rs => simp only [collapseConcat, publicAtoms]

theorem collapseAlt_atoms (emptyClass : C) (rs : List (PublicAst C)) (c : C)
    (h : c ∈ publicAtoms (collapseAlt emptyClass rs)) :
    c = emptyClass ∨ c ∈ rs.flatMap publicAtoms := by
  cases rs with
  | nil => simpa [collapseAlt, publicAtoms] using h
  | cons r rs =>
      right
      cases rs with
      | nil => simpa [collapseAlt] using h
      | cons s rs => simpa only [collapseAlt, publicAtoms] using h

/-- The only newly introduced class is the chosen empty class. This support
result needs neither a meaningful sort order nor a sound equality predicate:
sorting and duplicate removal cannot invent a literal or a class. -/
theorem normalize_atoms_subset (emptyClass : C)
    (le same : PublicAst C → PublicAst C → Bool) (r : PublicAst C) :
    ∀ c ∈ publicAtoms (normalize emptyClass le same r),
      c = emptyClass ∨ c ∈ publicAtoms r := by
  refine PublicAst.rec
    (motive_1 := fun r => ∀ c ∈ publicAtoms (normalize emptyClass le same r),
      c = emptyClass ∨ c ∈ publicAtoms r)
    (motive_2 := fun rs =>
      ∀ c ∈ (rs.map (normalize emptyClass le same)).flatMap publicAtoms,
        c = emptyClass ∨ c ∈ rs.flatMap publicAtoms)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ r
  · simp [normalize, publicAtoms]
  · intro d
    simp [normalize, publicAtoms]
  · intro rs ih c hc
    simp only [normalize] at hc
    rcases collapseAlt_atoms emptyClass _ c hc with he | hc
    · exact Or.inl he
    · obtain ⟨s, hs, hc⟩ := List.mem_flatMap.mp hc
      simpa only [publicAtoms] using
        ih c (List.mem_flatMap.mpr ⟨s, sortDedup_subset le same _ hs, hc⟩)
  · intro rs ih c hc
    simp only [normalize, collapseConcat_atoms, flattenConcat_atoms] at hc
    simpa only [publicAtoms] using ih c hc
  · intro body lo hi ih
    simpa only [normalize, publicAtoms] using ih
  · simp only [List.map_nil, List.flatMap_nil, List.not_mem_nil, false_implies,
      implies_true]
  · intro s rs ihs ihr c hc
    simp only [List.map_cons, List.flatMap_cons] at hc ⊢
    rcases List.mem_append.mp hc with hc | hc
    · rcases ihs c hc with he | hc
      · exact Or.inl he
      · exact Or.inr (List.mem_append_left _ hc)
    · rcases ihr c hc with he | hc
      · exact Or.inl he
      · exact Or.inr (List.mem_append_right _ hc)

theorem normalize_freshGuard (pool : List (Regex C)) (test : C → α → Bool)
    (encode : Marker pool → α) (emptyClass : C)
    (le same : PublicAst C → PublicAst C → Bool)
    (hempty : ∀ marker, test emptyClass (encode marker) = false)
    (r : PublicAst C) (h : publicFreshGuard pool test encode r = true) :
    publicFreshGuard pool test encode (normalize emptyClass le same r) = true := by
  apply (publicFreshGuard_iff pool test encode _).mpr
  intro c hc marker
  rcases normalize_atoms_subset emptyClass le same r c hc with he | hc
  · simpa [he] using hempty marker
  · exact (publicFreshGuard_iff pool test encode r).mp h c hc marker

/-- Lowering the production-shaped normalized tree therefore remains safe
for every later refinement subset, under the same original-tree guard. -/
theorem normalize_abstract_fresh [DecidableEq C]
    (pool : List (Regex C)) (test : C → α → Bool) (encode : Marker pool → α)
    (emptyClass : C) (le same : PublicAst C → PublicAst C → Bool)
    (hempty : ∀ marker, test emptyClass (encode marker) = false)
    (r : PublicAst C) (h : publicFreshGuard pool test encode r = true)
    (active : Finset (Marker pool)) :
    ∀ c ∈ literalAtoms
      (abstract pool active (PublicAst.normalize (normalize emptyClass le same r))),
      ∀ marker, test c (encode marker) = false := by
  exact publicFreshGuard_abstract_literals pool test encode _
    (normalize_freshGuard pool test encode emptyClass le same hempty r h) active

end RegexRel.RustNormalization
