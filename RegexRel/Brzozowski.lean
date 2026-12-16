module

public import RegexRel.Quotient

@[expose] public section

/-!
# Brzozowski derivatives

This module defines the derivative algorithm by recursion on regular-expression
syntax and proves its language semantics.  In particular, correctness is not an
assumption attached to an abstract transition function.

The syntax is the binary mathematical core corresponding to `derivative.rs`.
Rust normalization, caching, resource limits, and the parser are separate
refinement obligations.
-/

universe u v

namespace RegexRel.Regex

variable {C : Type u} {α : Type v}

/-- A single Brzozowski derivative. -/
def derive (test : C → α → Bool) : Regex C → α → Regex C
  | .zero, _ => .zero
  | .eps, _ => .zero
  | .atom c, a => if test c a then .eps else .zero
  | .alt r s, a => .alt (derive test r a) (derive test s a)
  | .concat r s, a =>
      if r.nullable then
        .alt (.concat (derive test r a) s) (derive test s a)
      else .concat (derive test r a) s
  | .star r, a => .concat (derive test r a) (.star r)

/-- The algorithm computes precisely the language left quotient. -/
theorem derive_correct (test : C → α → Bool) (r : Regex C) (a : α) :
    (derive test r a).denote test = leftQuotient a (r.denote test) := by
  classical
  induction r with
  | zero => simp [derive]
  | eps => simp [derive]
  | atom c =>
      rw [leftQuotient_atom]
      by_cases h : test c a = true <;>
        simp [derive, h]
  | alt r s ihr ihs =>
      simp [derive, ihr, ihs, leftQuotient_add]
  | concat r s ihr ihs =>
      by_cases h : r.nullable = true
      · have hmem : [] ∈ r.denote test := (nullable_correct test r).mp h
        simp [derive, h, ihr, ihs, leftQuotient_concat, hmem]
      · have hmem : [] ∉ r.denote test := fun hm => h ((nullable_correct test r).mpr hm)
        simp [derive, h, ihr, leftQuotient_concat, hmem]
  | star r ihr =>
      simp [derive, ihr, leftQuotient_star]

/-- One-step derivative membership, convenient for execution proofs. -/
theorem mem_derive (test : C → α → Bool) (r : Regex C) (a : α) (w : List α) :
    w ∈ (derive test r a).denote test ↔ a :: w ∈ r.denote test := by
  rw [derive_correct]
  rfl

/-- Consume an entire finite input word. -/
def deriveWord (test : C → α → Bool) : Regex C → List α → Regex C
  | r, [] => r
  | r, a :: w => deriveWord test (derive test r a) w

/-- The residual after a prefix accepts exactly the possible suffixes. -/
theorem mem_deriveWord (test : C → α → Bool) (r : Regex C)
    (consumed suffix : List α) :
    suffix ∈ (deriveWord test r consumed).denote test ↔
      consumed ++ suffix ∈ r.denote test := by
  induction consumed generalizing r with
  | nil => simp [deriveWord]
  | cons a consumed ih =>
      simpa only [deriveWord, List.cons_append, mem_derive] using
        (ih (derive test r a))

/-- Executable full-string matching through Brzozowski derivatives. -/
def brzozowskiMatch (test : C → α → Bool) (r : Regex C) (w : List α) : Bool :=
  (deriveWord test r w).nullable

/-- Universal matching correctness; no bound on regex or word size is assumed. -/
theorem brzozowskiMatch_correct (test : C → α → Bool) (r : Regex C) (w : List α) :
    brzozowskiMatch test r w = true ↔ w ∈ r.denote test := by
  rw [brzozowskiMatch, nullable_correct test, mem_deriveWord, List.append_nil]

end RegexRel.Regex
