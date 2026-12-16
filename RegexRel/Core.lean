module

public import Mathlib.Computability.Language

@[expose] public section

/-!
# Symbolic regular-expression semantics

This is the mathematical core used by the independent derivative algorithms.
Character classes are syntax of type `C`; `test` interprets a class on a symbol.
Consequently no enumeration of the input alphabet is required.  The binary
syntax is a model, not a claim that Rust's normalized n-ary representation has
already been verified.
-/

universe u v

namespace RegexRel

inductive Regex (C : Type u) where
  | zero
  | eps
  | atom (c : C)
  | alt (r s : Regex C)
  | concat (r s : Regex C)
  | star (r : Regex C)
  deriving DecidableEq, Repr

namespace Regex

variable {C : Type u} {α : Type v}

/-- Denotation over finite words.  An atom consumes exactly one symbol. -/
def denote (test : C → α → Bool) : Regex C → Language α
  | .zero => 0
  | .eps => 1
  | .atom c => {w | ∃ a, test c a = true ∧ w = [a]}
  | .alt r s => denote test r + denote test s
  | .concat r s => denote test r * denote test s
  | .star r => KStar.kstar (denote test r)

/-- Syntactic empty-word test, independent of the interpretation of atoms. -/
def nullable : Regex C → Bool
  | .zero => false
  | .eps => true
  | .atom _ => false
  | .alt r s => nullable r || nullable s
  | .concat r s => nullable r && nullable s
  | .star _ => true

@[simp] theorem denote_zero (test : C → α → Bool) :
    denote test .zero = 0 := rfl

@[simp] theorem denote_eps (test : C → α → Bool) :
    denote test .eps = 1 := rfl

@[simp] theorem denote_atom (test : C → α → Bool) (c : C) :
    denote test (.atom c) = {w | ∃ a, test c a = true ∧ w = [a]} := rfl

@[simp] theorem denote_alt (test : C → α → Bool) (r s : Regex C) :
    denote test (.alt r s) = denote test r + denote test s := rfl

@[simp] theorem denote_concat (test : C → α → Bool) (r s : Regex C) :
    denote test (.concat r s) = denote test r * denote test s := rfl

@[simp] theorem denote_star (test : C → α → Bool) (r : Regex C) :
    denote test (.star r) = KStar.kstar (denote test r) := rfl

@[simp] theorem mem_denote_atom_cons (test : C → α → Bool) (c : C)
    (a : α) (w : List α) :
    a :: w ∈ denote test (.atom c) ↔ test c a = true ∧ w = [] := by
  change (∃ b, test c b = true ∧ a :: w = [b]) ↔ _
  constructor
  · rintro ⟨b, hb, hab⟩
    obtain ⟨rfl, hw⟩ := List.cons.inj hab
    exact ⟨hb, hw⟩
  · rintro ⟨ha, rfl⟩
    exact ⟨a, ha, rfl⟩

@[simp] theorem nullable_zero : nullable (.zero : Regex C) = false := rfl
@[simp] theorem nullable_eps : nullable (.eps : Regex C) = true := rfl
@[simp] theorem nullable_atom (c : C) : nullable (.atom c) = false := rfl
@[simp] theorem nullable_alt (r s : Regex C) :
    nullable (.alt r s) = (nullable r || nullable s) := rfl
@[simp] theorem nullable_concat (r s : Regex C) :
    nullable (.concat r s) = (nullable r && nullable s) := rfl
@[simp] theorem nullable_star (r : Regex C) : nullable (.star r) = true := rfl

/-- Nullability computes precisely membership of the empty word. -/
theorem nullable_correct (test : C → α → Bool) (r : Regex C) :
    nullable r = true ↔ [] ∈ denote test r := by
  induction r with
  | zero => simp only [nullable_zero, Bool.false_eq_true, denote_zero, Language.notMem_zero]
  | eps => simp only [nullable_eps, denote_eps, Language.mem_one]
  | atom c =>
      change (false = true) ↔ ∃ a, test c a = true ∧ ([] : List α) = [a]
      simp
  | alt r s ihr ihs =>
      simp only [nullable_alt, Bool.or_eq_true, denote_alt, Language.mem_add,
        ihr, ihs]
  | concat r s ihr ihs =>
      rw [nullable_concat, Bool.and_eq_true, ihr, ihs, denote_concat,
        Language.mem_mul]
      constructor
      · rintro ⟨hr, hs⟩
        exact ⟨[], hr, [], hs, rfl⟩
      · rintro ⟨x, hx, y, hy, hxy⟩
        obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hxy
        exact ⟨hx, hy⟩
  | star r ihr =>
      constructor
      · intro _
        exact Language.nil_mem_kstar _
      · intro _
        rfl

end Regex
end RegexRel
