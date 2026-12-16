module

public import RegexRel.Core

@[expose] public section

/-!
# Language derivatives

The proofs here are independent of either regular-expression derivative
algorithm.  They characterize consuming one symbol from a language.
-/

universe u

namespace RegexRel

variable {α : Type u}

/-- The language remaining after a single input symbol. -/
def leftQuotient (a : α) (L : Language α) : Language α :=
  {w | a :: w ∈ L}

@[simp] theorem mem_leftQuotient (a : α) (L : Language α) (w : List α) :
    w ∈ leftQuotient a L ↔ a :: w ∈ L := Iff.rfl

/-- A nonempty concatenation either consumes its first symbol in the first
factor, or the first factor contributes the empty word. -/
theorem mem_concat_cons (a : α) (w : List α) (L M : Language α) :
    a :: w ∈ L * M ↔
      (∃ u v, w = u ++ v ∧ a :: u ∈ L ∧ v ∈ M) ∨
      ([] ∈ L ∧ a :: w ∈ M) := by
  rw [Language.mem_mul]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    cases x with
    | nil =>
        right
        exact ⟨hx, by simpa using hxy ▸ hy⟩
    | cons b t =>
        have h := List.cons.inj hxy
        obtain ⟨rfl, htail⟩ := h
        left
        exact ⟨t, y, htail.symm, hx, hy⟩
  · rintro (⟨u, v, rfl, hu, hv⟩ | ⟨hL, hM⟩)
    · exact ⟨a :: u, hu, v, hv, rfl⟩
    · exact ⟨[], hL, a :: w, hM, rfl⟩

/-- Star membership on a nonempty word has a first nonempty factor. -/
theorem mem_star_cons (a : α) (w : List α) (L : Language α) :
    a :: w ∈ KStar.kstar L ↔
      ∃ u v, w = u ++ v ∧ a :: u ∈ L ∧ v ∈ KStar.kstar L := by
  constructor
  · intro h
    obtain ⟨parts, hparts, hmem⟩ := Language.mem_kstar_iff_exists_nonempty.mp h
    cases parts with
    | nil => simp at hparts
    | cons x xs =>
        have hx := hmem x (by simp)
        cases x with
        | nil => exact False.elim (hx.2 rfl)
        | cons b t =>
            have h := List.cons.inj hparts
            obtain ⟨rfl, htail⟩ := h
            refine ⟨t, xs.flatten, htail, hx.1, ?_⟩
            apply Language.mem_kstar.mpr
            refine ⟨xs, rfl, ?_⟩
            intro y hy
            exact (hmem y (by simp [hy])).1
  · rintro ⟨u, v, rfl, hu, hv⟩
    obtain ⟨parts, hparts, hmem⟩ := Language.mem_kstar.mp hv
    apply Language.mem_kstar.mpr
    refine ⟨(a :: u) :: parts, ?_, ?_⟩
    · simp [hparts]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hu
      · exact hmem x hx

@[simp] theorem leftQuotient_zero (a : α) :
    leftQuotient a (0 : Language α) = 0 := by
  ext w
  simp only [mem_leftQuotient, Language.notMem_zero]

@[simp] theorem leftQuotient_one (a : α) :
    leftQuotient a (1 : Language α) = 0 := by
  ext w
  simp only [mem_leftQuotient, Language.mem_one, List.cons_ne_nil, Language.notMem_zero]

theorem leftQuotient_atom {C : Type*} (test : C → α → Bool) (c : C) (a : α) :
    leftQuotient a (Regex.denote test (.atom c)) =
      (if test c a then 1 else 0) := by
  ext w
  rw [mem_leftQuotient, Regex.mem_denote_atom_cons]
  by_cases h : test c a = true
  · simp [h]
  · simp [h]

theorem leftQuotient_add (a : α) (L M : Language α) :
    leftQuotient a (L + M) = leftQuotient a L + leftQuotient a M := by
  ext w
  simp only [mem_leftQuotient, Language.mem_add]

theorem leftQuotient_concat (a : α) (L M : Language α) [Decidable ([] ∈ L)] :
    leftQuotient a (L * M) =
      leftQuotient a L * M + (if [] ∈ L then leftQuotient a M else 0) := by
  ext w
  rw [mem_leftQuotient, mem_concat_cons, Language.mem_add, Language.mem_mul]
  by_cases h : [] ∈ L
  · simp only [h, ↓reduceIte, mem_leftQuotient, true_and]
    constructor
    · rintro (⟨u, v, huv, hu, hv⟩ | hw)
      · exact Or.inl ⟨u, hu, v, hv, huv.symm⟩
      · exact Or.inr hw
    · rintro (⟨u, hu, v, hv, huv⟩ | hw)
      · exact Or.inl ⟨u, v, huv.symm, hu, hv⟩
      · exact Or.inr hw
  · simp only [h, ↓reduceIte, Language.notMem_zero, mem_leftQuotient,
      false_and, or_false]
    constructor
    · rintro ⟨u, v, huv, hu, hv⟩
      exact ⟨u, hu, v, hv, huv.symm⟩
    · rintro ⟨u, hu, v, hv, huv⟩
      exact ⟨u, v, huv.symm, hu, hv⟩

theorem leftQuotient_star (a : α) (L : Language α) :
    leftQuotient a (KStar.kstar L) = leftQuotient a L * KStar.kstar L := by
  ext w
  rw [mem_leftQuotient, mem_star_cons, Language.mem_mul]
  constructor
  · rintro ⟨u, v, huv, hu, hv⟩
    exact ⟨u, hu, v, hv, huv.symm⟩
  · rintro ⟨u, hu, v, hv, huv⟩
    exact ⟨u, v, huv.symm, hu, hv⟩

end RegexRel
