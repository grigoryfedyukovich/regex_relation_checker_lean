module

public import RegexRel.ThompsonMatching
public import RegexRel.RegexRelations

@[expose] public section

/-!
# End-to-end agreement between independent algorithm families

Thompson compilation, executable epsilon elimination and subset execution are
connected here to the two derivative matchers. For finite alphabets, total
relation search on the Thompson machine agrees with the finite Antimirov
decision procedures for equivalence, inclusion, disjointness and emptiness.

These are universal semantic/Boolean theorems. They make no identification of
internal states, resource budgets, reports, or selected witnesses.
-/

namespace RegexRel

universe u v
variable {C : Type u} {α : Type v}

section Relations

variable [Fintype α] [DecidableEq C]

theorem thompson_equivalent_eq_partial (test : C → α → Bool) (r s : Regex C) :
    Search.decideEquivalent (thompsonMachine test r) (thompsonMachine test s) =
      RegexDecision.equivalent test r s := by
  apply Bool.eq_iff_iff.mpr
  change Search.decideEquivalent _ _ = true ↔ RegexDecision.equivalent test r s = true
  rw [Search.decideEquivalent_iff, RegexDecision.equivalent_brzozowski]
  simp only [thompson_eq_brzozowski]

theorem thompson_included_eq_partial (test : C → α → Bool) (r s : Regex C) :
    Search.decideIncluded (thompsonMachine test r) (thompsonMachine test s) =
      RegexDecision.included test r s := by
  apply Bool.eq_iff_iff.mpr
  change Search.decideIncluded _ _ = true ↔ RegexDecision.included test r s = true
  rw [Search.decideIncluded_iff, RegexDecision.included_correct]
  simp only [thompsonMachine_correct]
  rfl

theorem thompson_empty_eq_partial (test : C → α → Bool) (r : Regex C) :
    Search.decideEmpty (thompsonMachine test r) = RegexDecision.empty test r := by
  apply Bool.eq_iff_iff.mpr
  change Search.decideEmpty _ = true ↔ RegexDecision.empty test r = true
  rw [RegexDecision.empty, Search.decideEmpty_iff, Search.decideEmpty_iff]
  simp only [thompson_eq_antimirov, partialMachine_accepts_eq]

theorem thompson_disjoint_eq_partial (test : C → α → Bool) (r s : Regex C) :
    Search.decideDisjoint (thompsonMachine test r) (thompsonMachine test s) =
      Search.decideDisjoint (partialMachine test r) (partialMachine test s) := by
  apply Bool.eq_iff_iff.mpr
  change Search.decideDisjoint _ _ = true ↔ Search.decideDisjoint _ _ = true
  rw [Search.decideDisjoint_iff, Search.decideDisjoint_iff]
  simp only [thompson_eq_antimirov, partialMachine_accepts_eq]

theorem thompson_overlap_eq_partial (test : C → α → Bool) (r s : Regex C) :
    (!Search.decideDisjoint (thompsonMachine test r) (thompsonMachine test s)) =
      RegexDecision.overlap test r s := by
  rw [thompson_disjoint_eq_partial]
  rfl

end Relations
end RegexRel
