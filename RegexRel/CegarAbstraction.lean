module

public import RegexRel.Abstraction
public import RegexRel.PublicAst
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.Sort

@[expose] public section

/-!
# Executable shared-subexpression abstraction

The candidate selector walks the existing binary core, retains common proper
non-leaf subexpressions, removes duplicates, sorts by decreasing tree size, and
applies a finite capacity. Equal-size candidates retain the sorter's deterministic
list order. This is an executable reference policy, not a proof of Rust's debug
keys, n-ary sorting, or character allocation.

A fixed pool gives every marker a stable `Fin pool.length` identifier. Refinement
can remove identifiers from `active` without renumbering the remaining entries.
The syntax and symbol alphabets both use `Sum`, so a literal class cannot consume
a marker. Every pool entry is an original concrete expression, never a recursive
marker definition. The computed traversal reconstructs the original syntax under
concretization, and therefore reconstructs its language under substitution.

All reconstruction theorems allow empty and nullable pool entries. No semantic
validity field, correctness oracle, finite concrete alphabet, or nonemptiness
assumption is required.
-/

namespace RegexRel.CegarAbstraction

universe u v w
variable {C : Type u} {α : Type v}

/-- Number of core syntax nodes, independent of the representation of classes. -/
def treeSize : Regex C → Nat
  | .zero | .eps | .atom _ => 1
  | .alt left right | .concat left right => 1 + treeSize left + treeSize right
  | .star body => 1 + treeSize body

/-- Preorder traversal including the current expression. -/
def subexpressions : Regex C → List (Regex C)
  | .zero => [.zero]
  | .eps => [.eps]
  | .atom c => [.atom c]
  | .alt left right => .alt left right :: (subexpressions left ++ subexpressions right)
  | .concat left right => .concat left right :: (subexpressions left ++ subexpressions right)
  | .star body => .star body :: subexpressions body

/-- The current root is excluded from candidate discovery. -/
def properSubexpressions : Regex C → List (Regex C)
  | .zero | .eps | .atom _ => []
  | .alt left right | .concat left right => subexpressions left ++ subexpressions right
  | .star body => subexpressions body

def nonLeaf : Regex C → Bool
  | .alt _ _ | .concat _ _ | .star _ => true
  | _ => false

/-- Common proper candidates, with exact syntax equality and no duplicate entry. -/
def sharedCandidates [DecidableEq C] (left right : Regex C) : List (Regex C) :=
  ((properSubexpressions left).filter
    (fun r => nonLeaf r && decide (r ∈ properSubexpressions right))).dedup

/-- Largest-first deterministic finite selection. Tie-breaking uses list order. -/
def selectCandidates [DecidableEq C] (capacity : Nat) (left right : Regex C) :
    List (Regex C) :=
  ((sharedCandidates left right).mergeSort
    (fun a b => decide (treeSize b ≤ treeSize a))).take capacity

theorem sharedCandidates_mem [DecidableEq C] (left right r : Regex C) :
    r ∈ sharedCandidates left right ↔
      r ∈ properSubexpressions left ∧ nonLeaf r = true ∧
        r ∈ properSubexpressions right := by
  simp [sharedCandidates]

theorem selectCandidates_shared [DecidableEq C] (capacity : Nat) (left right : Regex C)
    {r : Regex C} (h : r ∈ selectCandidates capacity left right) :
    r ∈ properSubexpressions left ∧ nonLeaf r = true ∧
      r ∈ properSubexpressions right := by
  apply (sharedCandidates_mem left right r).mp
  exact List.mem_mergeSort.mp (List.mem_of_mem_take h)

theorem selectCandidates_length [DecidableEq C] (capacity : Nat) (left right : Regex C) :
    (selectCandidates capacity left right).length ≤ capacity :=
  List.length_take_le _ _

theorem selectCandidates_nodup [DecidableEq C] (capacity : Nat) (left right : Regex C) :
    (selectCandidates capacity left right).Nodup := by
  exact List.Nodup.sublist (List.take_sublist capacity _)
    ((List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup _))

theorem selectCandidates_largest_first [DecidableEq C]
    (capacity : Nat) (left right : Regex C) :
    (selectCandidates capacity left right).Pairwise
      (fun a b => treeSize b ≤ treeSize a) := by
  have hsorted :
      ((sharedCandidates left right).mergeSort
        (fun a b => decide (treeSize b ≤ treeSize a))).Pairwise
        (fun a b => treeSize b ≤ treeSize a) := by
    simpa using List.pairwise_mergeSort
      (le := fun a b : Regex C => decide (treeSize b ≤ treeSize a))
      (fun a b c hab hbc => by
        have hab' : treeSize b ≤ treeSize a := by simpa using hab
        have hbc' : treeSize c ≤ treeSize b := by simpa using hbc
        simpa using Nat.le_trans hbc' hab')
      (fun a b => by simpa using Nat.le_total (treeSize b) (treeSize a))
      (sharedCandidates left right)
  exact hsorted.take

/-- The pool never changes when a later refinement removes active markers. -/
abbrev Marker (pool : List (Regex C)) := Fin pool.length

def entry (pool : List (Regex C)) (marker : Marker pool) : Regex C := pool.get marker

/-- Literal classes and markers live in disjoint parts of both alphabets. -/
def taggedTest {M : Type w} [DecidableEq M] (test : C → α → Bool) :
    Sum C M → Sum α M → Bool
  | .inl c, .inl a => test c a
  | .inr marker, .inr actual => decide (marker = actual)
  | _, _ => false

@[simp] theorem taggedTest_literal_literal {M : Type w} [DecidableEq M]
    (test : C → α → Bool) (c : C) (a : α) :
    taggedTest (M := M) test (.inl c) (.inl a) = test c a := rfl

@[simp] theorem taggedTest_literal_marker {M : Type w} [DecidableEq M]
    (test : C → α → Bool) (c : C) (marker : M) :
    taggedTest test (.inl c) (.inr marker) = false := rfl

@[simp] theorem taggedTest_marker_literal {M : Type w} [DecidableEq M]
    (test : C → α → Bool) (marker : M) (a : α) :
    taggedTest test (.inr marker) (.inl a) = false := rfl

@[simp] theorem taggedTest_marker_marker {M : Type w} [DecidableEq M]
    (test : C → α → Bool) (marker actual : M) :
    taggedTest test (.inr marker) (.inr actual) = decide (marker = actual) := rfl

def assignment (pool : List (Regex C)) (test : C → α → Bool) :
    Sum α (Marker pool) → Language α :=
  Abstraction.taggedAssignment (fun marker => (entry pool marker).denote test)

/-- Search in stable pool order; only active entries can match. -/
def findMarker [DecidableEq C] (pool : List (Regex C)) (active : Finset (Marker pool))
    (r : Regex C) : Option (Marker pool) :=
  (List.finRange pool.length).find?
    (fun marker => decide (marker ∈ active ∧ entry pool marker = r))

theorem findMarker_some [DecidableEq C] (pool : List (Regex C))
    (active : Finset (Marker pool)) (r : Regex C) {marker : Marker pool}
    (h : findMarker pool active r = some marker) :
    marker ∈ active ∧ entry pool marker = r := by
  have hm := List.find?_some
    (p := fun marker => decide (marker ∈ active ∧ entry pool marker = r)) h
  exact of_decide_eq_true hm

theorem findMarker_none_iff [DecidableEq C] (pool : List (Regex C))
    (active : Finset (Marker pool)) (r : Regex C) :
    findMarker pool active r = none ↔
      ∀ marker ∈ active, entry pool marker ≠ r := by
  simp [findMarker, List.find?_eq_none]

@[simp] theorem findMarker_empty [DecidableEq C] (pool : List (Regex C)) (r : Regex C) :
    findMarker pool ∅ r = none := by
  simp [findMarker]

/-- Replace a matching subtree before descending into its children. -/
def abstract [DecidableEq C] (pool : List (Regex C)) (active : Finset (Marker pool))
    (r : Regex C) : Regex (Sum C (Marker pool)) :=
  match findMarker pool active r with
  | some marker => .atom (.inr marker)
  | none =>
      match r with
      | .zero => .zero
      | .eps => .eps
      | .atom c => .atom (.inl c)
      | .alt left right => .alt (abstract pool active left) (abstract pool active right)
      | .concat left right => .concat (abstract pool active left) (abstract pool active right)
      | .star body => .star (abstract pool active body)

/-- A uniform unfolding equation, also usable when the input constructor is not
yet known to the simplifier. -/
theorem abstract_eq [DecidableEq C] (pool : List (Regex C))
    (active : Finset (Marker pool)) (r : Regex C) :
    abstract pool active r =
      match findMarker pool active r with
      | some marker => .atom (.inr marker)
      | none =>
          match r with
          | .zero => .zero
          | .eps => .eps
          | .atom c => .atom (.inl c)
          | .alt left right => .alt (abstract pool active left) (abstract pool active right)
          | .concat left right => .concat (abstract pool active left) (abstract pool active right)
          | .star body => .star (abstract pool active body) := by
  cases r <;> rw [abstract]

theorem abstract_of_found [DecidableEq C] (pool : List (Regex C))
    (active : Finset (Marker pool)) (r : Regex C) {marker : Marker pool}
    (h : findMarker pool active r = some marker) :
    abstract pool active r = .atom (.inr marker) := by
  rw [abstract_eq, h]

/-- Syntactic substitution of original expressions for marker atoms. -/
def concretize (pool : List (Regex C)) : Regex (Sum C (Marker pool)) → Regex C :=
  Abstraction.replaceAtoms (Sum.elim Regex.atom (entry pool))

theorem concretize_abstract [DecidableEq C] (pool : List (Regex C))
    (active : Finset (Marker pool)) (r : Regex C) :
    concretize pool (abstract pool active r) = r := by
  induction r with
  | zero =>
      cases h : findMarker pool active .zero with
      | none => rw [abstract, h]; rfl
      | some marker =>
          rw [abstract_of_found pool active _ h]
          exact (findMarker_some pool active _ h).2
  | eps =>
      cases h : findMarker pool active .eps with
      | none => rw [abstract, h]; rfl
      | some marker =>
          rw [abstract_of_found pool active _ h]
          exact (findMarker_some pool active _ h).2
  | atom c =>
      cases h : findMarker pool active (.atom c) with
      | none => rw [abstract, h]; rfl
      | some marker =>
          rw [abstract_of_found pool active _ h]
          exact (findMarker_some pool active _ h).2
  | alt left right ihl ihr =>
      cases h : findMarker pool active (.alt left right) with
      | none =>
          rw [abstract, h]
          change Regex.alt (concretize pool (abstract pool active left))
            (concretize pool (abstract pool active right)) = Regex.alt left right
          rw [ihl, ihr]
      | some marker =>
          rw [abstract_of_found pool active _ h]
          exact (findMarker_some pool active _ h).2
  | concat left right ihl ihr =>
      cases h : findMarker pool active (.concat left right) with
      | none =>
          rw [abstract, h]
          change Regex.concat (concretize pool (abstract pool active left))
            (concretize pool (abstract pool active right)) = Regex.concat left right
          rw [ihl, ihr]
      | some marker =>
          rw [abstract_of_found pool active _ h]
          exact (findMarker_some pool active _ h).2
  | star body ih =>
      cases h : findMarker pool active (.star body) with
      | none =>
          rw [abstract, h]
          change Regex.star (concretize pool (abstract pool active body)) = Regex.star body
          rw [ih]
      | some marker =>
          rw [abstract_of_found pool active _ h]
          exact (findMarker_some pool active _ h).2

/-- Every marker occurring syntactically in an abstract expression. -/
def markers {M : Type w} [DecidableEq M] : Regex (Sum C M) → Finset M
  | .zero | .eps | .atom (.inl _) => ∅
  | .atom (.inr marker) => {marker}
  | .alt left right | .concat left right => markers left ∪ markers right
  | .star body => markers body

theorem markers_abstract_subset [DecidableEq C] (pool : List (Regex C))
    (active : Finset (Marker pool)) (r : Regex C) :
    markers (abstract pool active r) ⊆ active := by
  induction r with
  | zero =>
      cases h : findMarker pool active .zero with
      | none => rw [abstract, h]; exact Finset.empty_subset _
      | some marker =>
          rw [abstract_of_found pool active _ h]
          exact Finset.singleton_subset_iff.mpr (findMarker_some pool active _ h).1
  | eps =>
      cases h : findMarker pool active .eps with
      | none => rw [abstract, h]; exact Finset.empty_subset _
      | some marker =>
          rw [abstract_of_found pool active _ h]
          exact Finset.singleton_subset_iff.mpr (findMarker_some pool active _ h).1
  | atom c =>
      cases h : findMarker pool active (.atom c) with
      | none => rw [abstract, h]; exact Finset.empty_subset _
      | some marker =>
          rw [abstract_of_found pool active _ h]
          exact Finset.singleton_subset_iff.mpr (findMarker_some pool active _ h).1
  | alt left right ihl ihr =>
      cases h : findMarker pool active (.alt left right) with
      | none => rw [abstract, h]; exact Finset.union_subset ihl ihr
      | some marker =>
          rw [abstract_of_found pool active _ h]
          exact Finset.singleton_subset_iff.mpr (findMarker_some pool active _ h).1
  | concat left right ihl ihr =>
      cases h : findMarker pool active (.concat left right) with
      | none => rw [abstract, h]; exact Finset.union_subset ihl ihr
      | some marker =>
          rw [abstract_of_found pool active _ h]
          exact Finset.singleton_subset_iff.mpr (findMarker_some pool active _ h).1
  | star body ih =>
      cases h : findMarker pool active (.star body) with
      | none => rw [abstract, h]; exact ih
      | some marker =>
          rw [abstract_of_found pool active _ h]
          exact Finset.singleton_subset_iff.mpr (findMarker_some pool active _ h).1

/-- Without active markers, the traversal only tags the original classes. -/
theorem abstract_empty [DecidableEq C] (pool : List (Regex C)) (r : Regex C) :
    abstract pool ∅ r = Abstraction.replaceAtoms (fun c => .atom (.inl c)) r := by
  induction r with
  | zero => rw [abstract, findMarker_empty]; rfl
  | eps => rw [abstract, findMarker_empty]; rfl
  | atom c => rw [abstract, findMarker_empty]; rfl
  | alt left right ihl ihr =>
      rw [abstract, findMarker_empty]
      simpa only [Abstraction.replaceAtoms] using congrArg₂ Regex.alt ihl ihr
  | concat left right ihl ihr =>
      rw [abstract, findMarker_empty]
      simpa only [Abstraction.replaceAtoms] using congrArg₂ Regex.concat ihl ihr
  | star body ih =>
      rw [abstract, findMarker_empty]
      simpa only [Abstraction.replaceAtoms] using congrArg Regex.star ih

theorem marker_atom_denote {M : Type w} [DecidableEq M]
    (test : C → α → Bool) (marker : M) :
    (Regex.atom (Sum.inr marker) : Regex (Sum C M)).denote (taggedTest test) =
      ({[Sum.inr marker]} : Language (Sum α M)) := by
  ext word
  change (∃ a, taggedTest test (.inr marker) a = true ∧ word = [a]) ↔
    word = [.inr marker]
  constructor
  · rintro ⟨a, ha, rfl⟩
    cases a with
    | inl a => simp [taggedTest] at ha
    | inr other =>
        have heq : marker = other := of_decide_eq_true ha
        rw [heq]
  · rintro rfl
    exact ⟨.inr marker, by simp [taggedTest], rfl⟩

theorem literal_atom_substitute (pool : List (Regex C))
    (test : C → α → Bool) (c : C) :
    Abstraction.substitute (assignment pool test)
      ((Regex.atom (Sum.inl c) : Regex (Sum C (Marker pool))).denote (taggedTest test)) =
      (Regex.atom c).denote test := by
  ext word
  constructor
  · rintro ⟨abstractWord, ⟨a, ha, rfl⟩, hw⟩
    cases a with
    | inl a =>
        have heq : word = [a] := by
          change word ∈ ({[a]} : Language α)
          simpa [Abstraction.wordImage, assignment, Abstraction.taggedAssignment] using hw
        exact ⟨a, ha, heq⟩
    | inr marker => simp [taggedTest] at ha
  · rintro ⟨a, ha, rfl⟩
    refine ⟨[.inl a], ⟨.inl a, ha, rfl⟩, ?_⟩
    simpa [Abstraction.wordImage, assignment, Abstraction.taggedAssignment]
      using (show [a] ∈ ({[a]} : Language α) from rfl)

/-- Mixed class/marker substitution includes all words accepted by a class,
not just singleton-literal class syntax. -/
theorem concretize_denote (pool : List (Regex C)) (test : C → α → Bool)
    (r : Regex (Sum C (Marker pool))) :
    (concretize pool r).denote test =
      Abstraction.substitute (assignment pool test) (r.denote (taggedTest test)) := by
  induction r with
  | zero => simp [concretize, Abstraction.replaceAtoms]
  | eps => simp [concretize, Abstraction.replaceAtoms]
  | atom c =>
      cases c with
      | inl c => exact (literal_atom_substitute pool test c).symm
      | inr marker =>
          rw [marker_atom_denote, Abstraction.substitute_singleton]
          simp [concretize, Abstraction.replaceAtoms, Abstraction.wordImage,
            assignment, Abstraction.taggedAssignment]
  | alt left right ihl ihr =>
      change (concretize pool left).denote test + (concretize pool right).denote test = _
      rw [Regex.denote_alt, Abstraction.substitute_add, ihl, ihr]
  | concat left right ihl ihr =>
      change (concretize pool left).denote test * (concretize pool right).denote test = _
      rw [Regex.denote_concat, Abstraction.substitute_mul, ihl, ihr]
  | star body ih =>
      change KStar.kstar ((concretize pool body).denote test) = _
      rw [Regex.denote_star, Abstraction.substitute_star, ih]

/-- The language of the computed abstraction reconstructs exactly the original
language. All obligations are discharged by the executable traversal. -/
theorem abstract_denote [DecidableEq C] (pool : List (Regex C))
    (active : Finset (Marker pool)) (test : C → α → Bool) (r : Regex C) :
    Abstraction.substitute (assignment pool test)
      ((abstract pool active r).denote (taggedTest test)) = r.denote test := by
  rw [← concretize_denote, concretize_abstract]

theorem abstract_included [DecidableEq C] (pool : List (Regex C))
    (active : Finset (Marker pool)) (test : C → α → Bool) (left right : Regex C)
    (h : (abstract pool active left).denote (taggedTest test) ≤
      (abstract pool active right).denote (taggedTest test)) :
    left.denote test ≤ right.denote test := by
  rw [← abstract_denote pool active test left, ← abstract_denote pool active test right]
  exact Abstraction.substitute_mono _ h

theorem abstract_equivalent [DecidableEq C] (pool : List (Regex C))
    (active : Finset (Marker pool)) (test : C → α → Bool) (left right : Regex C)
    (h : (abstract pool active left).denote (taggedTest test) =
      (abstract pool active right).denote (taggedTest test)) :
    left.denote test = right.denote test := by
  rw [← abstract_denote pool active test left, ← abstract_denote pool active test right]
  exact Abstraction.substitute_equivalent _ h

/-- The same computed abstraction applies after the existing executable public
AST normalizer, including empty lists and nullable counted repetitions. -/
theorem abstract_public_denote [DecidableEq C] (pool : List (Regex C))
    (active : Finset (Marker pool)) (test : C → α → Bool) (r : PublicAst C) :
    Abstraction.substitute (assignment pool test)
      ((abstract pool active (PublicAst.normalize r)).denote (taggedTest test)) =
      PublicAst.denote test r := by
  rw [abstract_denote, PublicAst.normalize_correct]

end RegexRel.CegarAbstraction
