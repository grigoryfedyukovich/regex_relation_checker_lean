module

public import RegexRel.Thompson
public import RegexRel.EpsilonClosure
public import RegexRel.MatchingAgreement

@[expose] public section

/-! # Universal matching agreement across automata and residual algorithms -/

namespace RegexRel

universe u v
variable {C : Type u} {α : Type v}

def thompsonMachine (test : C → α → Bool) (r : Regex C) :
    Machine α (Finset (Thompson.compile test r).State) :=
  (Thompson.compile test r).toENFA.eliminate.toMachine

theorem thompsonMachine_correct (test : C → α → Bool) (r : Regex C)
    (word : List α) :
    (thompsonMachine test r).accepts word = true ↔ word ∈ r.denote test := by
  rw [thompsonMachine, FinENFA.eliminate_correct, Thompson.accepts_iff]

theorem thompson_eq_brzozowski (test : C → α → Bool) (r : Regex C)
    (word : List α) :
    (thompsonMachine test r).accepts word = Regex.brzozowskiMatch test r word := by
  apply Bool.eq_iff_iff.mpr
  change (thompsonMachine test r).accepts word = true ↔
    Regex.brzozowskiMatch test r word = true
  rw [thompsonMachine_correct, Regex.brzozowskiMatch_correct]

theorem thompson_eq_antimirov [DecidableEq C] (test : C → α → Bool) (r : Regex C)
    (word : List α) :
    (thompsonMachine test r).accepts word = antimirovMatch test r word := by
  rw [thompson_eq_brzozowski, brzozowski_eq_antimirov]

end RegexRel
