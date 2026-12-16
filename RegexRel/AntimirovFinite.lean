module

public import RegexRel.Antimirov
public import RegexRel.Machine
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Defs

@[expose] public section

/-!
# A finite state space for the actual partial-derivative algorithm

Finiteness of language quotients alone does not prove finiteness of syntactic
residuals.  This module instead constructs a finite syntactic support directly
from a regular expression and proves that partial derivatives remain inside it.
The resulting powerset carrier gives a concrete finite deterministic machine.
-/

universe u v

namespace RegexRel

variable {C : Type u} {α : Type v} [DecidableEq C]

/-- Syntactic residuals that can occur after consuming at least one symbol. -/
def partialSupport : Regex C → Finset (Regex C)
  | .zero => ∅
  | .eps => ∅
  | .atom _ => {.eps}
  | .alt r s => partialSupport r ∪ partialSupport s
  | .concat r s =>
      (partialSupport r).image (fun q => .concat q s) ∪ partialSupport s
  | .star r => (partialSupport r).image (fun q => .concat q (.star r))

/-- Every one-symbol partial derivative belongs to the fixed support. -/
theorem partialDerive_subset_support (test : C → α → Bool) (r : Regex C) (a : α) :
    partialDerive test r a ⊆ partialSupport r := by
  induction r with
  | zero => simp [partialDerive, partialSupport]
  | eps => simp [partialDerive, partialSupport]
  | atom c =>
      by_cases h : test c a = true <;> simp [partialDerive, partialSupport, h]
  | alt r s ihr ihs =>
      exact Finset.union_subset_union ihr ihs
  | concat r s ihr ihs =>
      by_cases h : r.nullable = true
      · simpa only [partialDerive, h, ↓reduceIte, partialSupport] using
          Finset.union_subset_union (Finset.image_subset_image ihr) ihs
      · have hi : (partialDerive test r a).image (fun q => Regex.concat q s) ⊆
            (partialSupport r).image (fun q => Regex.concat q s) :=
          Finset.image_subset_image ihr
        simpa [partialDerive, partialSupport, h] using
          hi.trans (Finset.subset_union_left (s₂ := partialSupport s))
  | star r ihr =>
      exact Finset.image_subset_image ihr

/-- The syntactic support is itself closed under taking supports. -/
theorem partialSupport_closed (r : Regex C) :
    ∀ q ∈ partialSupport r, partialSupport q ⊆ partialSupport r := by
  induction r with
  | zero => simp [partialSupport]
  | eps => simp [partialSupport]
  | atom c =>
      intro q hq
      have h : q = .eps := Finset.mem_singleton.mp hq
      subst q
      simp [partialSupport]
  | alt r s ihr ihs =>
      intro q hq
      rcases Finset.mem_union.mp hq with hq | hq
      · exact (ihr q hq).trans Finset.subset_union_left
      · exact (ihs q hq).trans Finset.subset_union_right
  | concat r s ihr ihs =>
      intro q hq
      rcases Finset.mem_union.mp hq with hq | hq
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        exact Finset.union_subset_union (Finset.image_subset_image (ihr p hp))
          (Finset.Subset.refl _)
      · exact (ihs q hq).trans Finset.subset_union_right
  | star r ihr =>
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.union_subset (Finset.image_subset_image (ihr p hp))
        (Finset.Subset.refl _)

/-- Include the initial expression as well as all proper residuals. -/
def partialBasis (r : Regex C) : Finset (Regex C) :=
  insert r (partialSupport r)

theorem partialDerive_subset_basis (test : C → α → Bool) (r q : Regex C)
    (hq : q ∈ partialBasis r) (a : α) :
    partialDerive test q a ⊆ partialBasis r := by
  rcases Finset.mem_insert.mp hq with heq | hq
  · subst q
    exact (partialDerive_subset_support test r a).trans (Finset.subset_insert _ _)
  · exact ((partialDerive_subset_support test q a).trans
      (partialSupport_closed r q hq)).trans (Finset.subset_insert _ _)

/-- The powerset of the basis is closed under the concrete Antimirov step. -/
theorem partialStep_subset_basis (test : C → α → Bool) (r : Regex C)
    (S : Finset (Regex C)) (hS : S ⊆ partialBasis r) (a : α) :
    partialStep test S a ⊆ partialBasis r := by
  intro q hq
  obtain ⟨p, hp, hqp⟩ := Finset.mem_biUnion.mp hq
  exact partialDerive_subset_basis test r p (hS hp) a hqp

theorem partialWord_subset_basis (test : C → α → Bool) (r : Regex C)
    (S : Finset (Regex C)) (hS : S ⊆ partialBasis r) (word : List α) :
    partialWord test S word ⊆ partialBasis r := by
  induction word generalizing S with
  | nil => exact hS
  | cons a word ih =>
      exact ih (partialStep test S a) (partialStep_subset_basis test r S hS a)

theorem singleton_subset_partialBasis (r : Regex C) :
    ({r} : Finset (Regex C)) ⊆ partialBasis r := by
  simp [partialBasis]

/-- An explicit finite universe contains every reachable residual set. -/
theorem partialWord_mem_powerset (test : C → α → Bool) (r : Regex C)
    (word : List α) :
    partialWord test {r} word ∈ (partialBasis r).powerset := by
  apply Finset.mem_powerset.mpr
  exact partialWord_subset_basis test r {r} (singleton_subset_partialBasis r) word

/-- Finite-state carrier obtained from the proved syntactic basis. -/
abbrev PartialState (r : Regex C) := {S : Finset (Regex C) // S ⊆ partialBasis r}

/-- This enumeration is computable and needs no finiteness assumption on the
class syntax type or the input alphabet. -/
instance partialStateFintype (r : Regex C) : Fintype (PartialState r) :=
  Fintype.subtype (partialBasis r).powerset (fun _ => Finset.mem_powerset)

/-- The actual partial-derivative machine on its finite carrier. -/
def partialMachine (test : C → α → Bool) (r : Regex C) : Machine α (PartialState r) where
  start := ⟨{r}, singleton_subset_partialBasis r⟩
  step S a := ⟨partialStep test S.val a, partialStep_subset_basis test r S.val S.property a⟩
  accept S := linearNullable S.val

theorem partialMachine_runFrom_val (test : C → α → Bool) (r : Regex C)
    (S : PartialState r) (word : List α) :
    ((partialMachine test r).runFrom S word).val = partialWord test S.val word := by
  induction word generalizing S with
  | nil => rfl
  | cons a word ih =>
      exact ih ((partialMachine test r).step S a)

theorem partialMachine_accepts_eq (test : C → α → Bool) (r : Regex C)
    (word : List α) :
    (partialMachine test r).accepts word = antimirovMatch test r word := by
  change linearNullable (((partialMachine test r).runFrom
    (partialMachine test r).start word).val) = _
  rw [partialMachine_runFrom_val]
  rfl

/-- The concrete finite machine recognizes the original regex language. -/
theorem partialMachine_correct (test : C → α → Bool) (r : Regex C) (word : List α) :
    (partialMachine test r).accepts word = true ↔ word ∈ r.denote test := by
  rw [partialMachine_accepts_eq, antimirovMatch_correct]

end RegexRel
