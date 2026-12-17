module

public import RegexRel.RustDebugFullOrder

@[expose] public section

/-!
# Full-expression ordering in the source normalizer

The comparator is the independently defined ordinary Debug formatter with
every original span. Sorting is unique among sorted permutations, including
lists with repeated expressions. Adjacent kind deduplication retains the
first representative in each run and is idempotent. The resulting concrete
comparator instantiates the source-shaped normalizer and its language and
freshness theorems.

The sorted-permutation contract is an explicit boundary for a foreign sorting
implementation. This module does not assert that the Rust library executes
Lean's merge-sort trace or that different kinds can never interleave.
-/

namespace RegexRel.RustDebugFullNormalize

open RustAstAdapter (Expr Atom)
open PublicAst CegarFreshness CegarAbstraction

abbrev Ordered (a b : Expr) : Prop := RustDebugFullOrder.le a b = true

def sort (entries : List Expr) : List Expr :=
  entries.mergeSort RustDebugFullOrder.le

theorem sort_perm (entries : List Expr) : (sort entries).Perm entries :=
  List.mergeSort_perm entries RustDebugFullOrder.le

@[simp] theorem mem_sort (entries : List Expr) (r : Expr) :
    r ∈ sort entries ↔ r ∈ entries := (sort_perm entries).mem_iff

@[simp] theorem sort_length (entries : List Expr) :
    (sort entries).length = entries.length := (sort_perm entries).length_eq

theorem sort_sorted (entries : List Expr) : (sort entries).Pairwise Ordered := by
  exact List.pairwise_mergeSort (le := RustDebugFullOrder.le)
    (fun _ _ _ hab hbc => RustDebugFullOrder.le_trans hab hbc)
    (fun a b => by
      simpa only [Bool.or_eq_true] using RustDebugFullOrder.le_total a b)
    entries

/-- No no-duplicates assumption is needed: equal full text means equal Expr. -/
theorem sorted_perm_unique {xs ys : List Expr}
    (hxs : xs.Pairwise Ordered) (hys : ys.Pairwise Ordered) (hp : xs.Perm ys) :
    xs = ys := by
  apply List.Perm.eq_of_pairwise ?_ hxs hys hp
  intro a b _ _ hab hba
  exact RustDebugFullOrder.le_antisymm hab hba

theorem sort_eq_of_sorted_perm (entries output : List Expr)
    (hp : output.Perm entries) (hs : output.Pairwise Ordered) : sort entries = output :=
  sorted_perm_unique (sort_sorted entries) hs ((sort_perm entries).trans hp.symm)

theorem sort_of_sorted (entries : List Expr) (h : entries.Pairwise Ordered) :
    sort entries = entries := sort_eq_of_sorted_perm entries entries (List.Perm.refl _) h

@[simp] theorem sort_idempotent (entries : List Expr) : sort (sort entries) = sort entries :=
  sort_of_sorted _ (sort_sorted entries)

theorem sort_permutation (xs ys : List Expr) (hp : xs.Perm ys) : sort xs = sort ys :=
  sorted_perm_unique (sort_sorted xs) (sort_sorted ys)
    ((sort_perm xs).trans (hp.trans (sort_perm ys).symm))

theorem sort_filter (entries : List Expr) (keep : Expr → Bool) :
    sort (entries.filter keep) = (sort entries).filter keep := by
  apply sort_eq_of_sorted_perm
  · exact List.Perm.filter keep (sort_perm entries)
  · exact (sort_sorted entries).filter keep

/-- Every implementation satisfying this elementary sorting contract agrees. -/
theorem sorting_algorithm_eq (algorithm : List Expr → List Expr)
    (hperm : ∀ entries, (algorithm entries).Perm entries)
    (hordered : ∀ entries, (algorithm entries).Pairwise Ordered) : algorithm = sort := by
  funext entries
  exact (sort_eq_of_sorted_perm entries (algorithm entries)
    (hperm entries) (hordered entries)).symm

section Adjacent

variable {T : Type}

/-- An adjacent run keeps its first element, even when a later value has a
different span that the kind comparison ignores. -/
theorem dedupTail_sublist (same : T → T → Bool) (previous : T) (entries : List T) :
    (RustNormalization.dedupTail same previous entries).Sublist entries := by
  induction entries generalizing previous with
  | nil => exact List.Sublist.refl _
  | cons head tail ih =>
      simp only [RustNormalization.dedupTail]
      split
      · exact (ih previous).cons head
      · exact (ih head).cons_cons head

theorem dedupAdjacent_sublist (same : T → T → Bool) (entries : List T) :
    (RustNormalization.dedupAdjacent same entries).Sublist entries := by
  cases entries with
  | nil => exact List.Sublist.refl _
  | cons head tail => exact (dedupTail_sublist same head tail).cons_cons head

theorem dedupTail_idempotent (same : T → T → Bool) (previous : T) (entries : List T) :
    RustNormalization.dedupTail same previous
      (RustNormalization.dedupTail same previous entries) =
        RustNormalization.dedupTail same previous entries := by
  induction entries generalizing previous with
  | nil => rfl
  | cons head tail ih =>
      by_cases h : same head previous = true
      · simpa only [RustNormalization.dedupTail, h, ite_true] using ih previous
      · simp only [RustNormalization.dedupTail, h, Bool.false_eq_true, ite_false, ih head]

theorem dedupAdjacent_idempotent (same : T → T → Bool) (entries : List T) :
    RustNormalization.dedupAdjacent same (RustNormalization.dedupAdjacent same entries) =
      RustNormalization.dedupAdjacent same entries := by
  cases entries with
  | nil => rfl
  | cons head tail =>
      simp only [RustNormalization.dedupAdjacent, dedupTail_idempotent]

end Adjacent

/-- Exact source operation order: full Expr Debug sort, then adjacent kind equality. -/
def alternatives (entries : List Expr) : List Expr :=
  RustNormalization.dedupAdjacent Expr.sameKind (sort entries)

theorem alternatives_eq_sortDedup (entries : List Expr) :
    alternatives entries =
      RustNormalization.sortDedup RustDebugFullOrder.le Expr.sameKind entries := rfl

theorem alternatives_subset (entries : List Expr) : alternatives entries ⊆ entries :=
  RustNormalization.sortDedup_subset RustDebugFullOrder.le Expr.sameKind entries

theorem alternatives_length_le (entries : List Expr) :
    (alternatives entries).length ≤ entries.length := by
  have h := (dedupAdjacent_sublist Expr.sameKind (sort entries)).length_le
  simpa only [alternatives, sort_length] using h

theorem alternatives_sorted (entries : List Expr) :
    (alternatives entries).Pairwise Ordered :=
  (sort_sorted entries).sublist (dedupAdjacent_sublist Expr.sameKind (sort entries))

theorem alternatives_permutation (xs ys : List Expr) (hp : xs.Perm ys) :
    alternatives xs = alternatives ys := by
  simp only [alternatives, sort_permutation xs ys hp]

theorem alternatives_idempotent (entries : List Expr) :
    alternatives (alternatives entries) = alternatives entries := by
  change RustNormalization.dedupAdjacent Expr.sameKind (sort (alternatives entries)) =
    alternatives entries
  rw [sort_of_sorted _ (alternatives_sorted entries)]
  exact dedupAdjacent_idempotent Expr.sameKind (sort entries)

theorem alternatives_correct (entries : List Expr) :
    unionLanguages ((alternatives entries).map Expr.denote) =
      unionLanguages (entries.map Expr.denote) :=
  RustNormalization.sortDedup_correct Expr.denote RustDebugFullOrder.le
    Expr.sameKind Expr.sameKind_denote entries

/-- Closing the formatter comparator parameter in the source-shaped adapter. -/
def normalize (r : Expr) : Expr := Expr.normalize RustDebugFullOrder.le r

theorem normalize_alt (branches : List Expr) (span : RustAstAdapter.Span) :
    normalize (.alt branches span) =
      Expr.collapseAlt span (alternatives (branches.map normalize)) := by
  change Expr.normalize RustDebugFullOrder.le (.alt branches span) =
    Expr.collapseAlt span
      (alternatives (branches.map (Expr.normalize RustDebugFullOrder.le)))
  simp only [Expr.normalize, alternatives, sort, RustNormalization.sortDedup]

theorem normalize_correct (r : Expr) : (normalize r).denote = r.denote :=
  Expr.normalize_correct RustDebugFullOrder.le r

theorem normalize_then_lower_correct (r : Expr) :
    Regex.denote Atom.test (PublicAst.normalize (normalize r).erase) = r.denote :=
  Expr.normalize_then_lower_correct RustDebugFullOrder.le r

theorem normalize_atoms_subset (r : Expr) :
    ∀ atom ∈ (normalize r).atoms, atom = Atom.charSet RustAstAdapter.emptySet ∨ atom ∈ r.atoms :=
  Expr.normalize_atoms_subset RustDebugFullOrder.le r

theorem normalize_fresh (pool : List (Regex Atom)) (code : Marker pool → Scalar)
    (r : Expr) (h : r.fresh pool code = true) : (normalize r).fresh pool code = true :=
  Expr.normalize_fresh pool code RustDebugFullOrder.le r h

/-- A separately supplied sorting algorithm in exactly the same AST branches. -/
def normalizeWithSort (algorithm : List Expr → List Expr) : Expr → Expr
  | .concat parts span =>
      Expr.collapseConcat span
        ((parts.map (normalizeWithSort algorithm)).flatMap Expr.concatChildren)
  | .alt branches span =>
      Expr.collapseAlt span (RustNormalization.dedupAdjacent Expr.sameKind
        (algorithm (branches.map (normalizeWithSort algorithm))))
  | .repeat body lo hi span => .repeat (normalizeWithSort algorithm body) lo hi span
  | r => r

theorem normalizeWithSort_sort (r : Expr) : normalizeWithSort sort r = normalize r := by
  change normalizeWithSort sort r = Expr.normalize RustDebugFullOrder.le r
  induction r using Expr.rec
      (motive_2 := fun rs => rs.map (normalizeWithSort sort) =
        rs.map (Expr.normalize RustDebugFullOrder.le)) with
  | empty s | literal value s | charSet value s | anchorStart s | anchorEnd s =>
      simp only [normalizeWithSort, Expr.normalize]
  | concat rs s ih =>
      simp only [normalizeWithSort, Expr.normalize, ih]
  | alt rs s ih =>
      simp only [normalizeWithSort, Expr.normalize, ih,
        RustNormalization.sortDedup, sort]
  | «repeat» body lo hi s ih =>
      simp only [normalizeWithSort, Expr.normalize, ih]
  | nil => rfl
  | cons r rs ihr ihs => simp only [List.map_cons, ihr, ihs]

theorem normalizeWithSort_agrees (algorithm : List Expr → List Expr)
    (hperm : ∀ entries, (algorithm entries).Perm entries)
    (hordered : ∀ entries, (algorithm entries).Pairwise Ordered) (r : Expr) :
    normalizeWithSort algorithm r = normalize r := by
  rw [sorting_algorithm_eq algorithm hperm hordered, normalizeWithSort_sort]

/-- Agreement is equality of the complete resulting syntax, hence includes spans. -/
theorem normalization_algorithms_agree (first second : List Expr → List Expr)
    (hfirstPerm : ∀ entries, (first entries).Perm entries)
    (hfirstSorted : ∀ entries, (first entries).Pairwise Ordered)
    (hsecondPerm : ∀ entries, (second entries).Perm entries)
    (hsecondSorted : ∀ entries, (second entries).Pairwise Ordered) (r : Expr) :
    normalizeWithSort first r = normalizeWithSort second r := by
  rw [normalizeWithSort_agrees first hfirstPerm hfirstSorted,
    normalizeWithSort_agrees second hsecondPerm hsecondSorted]

theorem normalizeWithSort_correct (algorithm : List Expr → List Expr)
    (hperm : ∀ entries, (algorithm entries).Perm entries)
    (hordered : ∀ entries, (algorithm entries).Pairwise Ordered) (r : Expr) :
    (normalizeWithSort algorithm r).denote = r.denote := by
  rw [normalizeWithSort_agrees algorithm hperm hordered, normalize_correct]

end RegexRel.RustDebugFullNormalize
