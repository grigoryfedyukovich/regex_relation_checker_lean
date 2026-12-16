module

public import RegexRel.RawForm

@[expose] public section

/-!
# Universal agreement of independently defined matchers

These theorems concern mathematical algorithms on a shared symbolic syntax.
They quantify over every finite input word, every regular expression, and every
interpretation of character classes.  They do not identify internal states or
claim equal resource usage.
-/

universe u v

namespace RegexRel

variable {C : Type u} {α : Type v} [DecidableEq C]

/-- Brzozowski and Antimirov matching always return the same Boolean answer. -/
theorem brzozowski_eq_antimirov (test : C → α → Bool) (r : Regex C) (w : List α) :
    Regex.brzozowskiMatch test r w = antimirovMatch test r w := by
  have h : Regex.brzozowskiMatch test r w = true ↔ antimirovMatch test r w = true :=
    (Regex.brzozowskiMatch_correct test r w).trans (antimirovMatch_correct test r w).symm
  cases hb : Regex.brzozowskiMatch test r w <;>
    cases ha : antimirovMatch test r w <;> simp_all

/-- Both residual constructions recognize precisely the same suffix language
after any common consumed prefix. -/
theorem derivative_residuals_agree (test : C → α → Bool) (r : Regex C)
    (consumed : List α) :
    (Regex.deriveWord test r consumed).denote test =
      linearDenote test (partialWord test {r} consumed) := by
  ext suffix
  rw [Regex.mem_deriveWord, mem_partialWord, linearDenote_singleton]

/-- A word produced as a witness by either mathematical matcher has the same
membership status in the other; no identical witness-selection policy is used. -/
theorem matcher_witness_agreement (test : C → α → Bool) (r : Regex C) (w : List α) :
    Regex.brzozowskiMatch test r w = true ↔ antimirovMatch test r w = true := by
  rw [brzozowski_eq_antimirov]

end RegexRel
