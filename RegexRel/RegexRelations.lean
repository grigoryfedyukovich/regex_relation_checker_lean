module

public import RegexRel.AntimirovFinite
public import RegexRel.MatchingAgreement
public import RegexRel.Search

@[expose] public section

/-!
# Regex relation decision procedures and checked certificates

The total procedures instantiate finite graph search with the concrete
Antimirov machine proved correct in `AntimirovFinite`.  The bounded certificate
procedures operate on ordinary finite sets of residual syntax.  A successful
certificate establishes a universal language property; failure to certify is
inconclusive.  Concrete witness checkers establish the opposite properties.

These procedures enumerate a finite alphabet.  Using alphabet representatives
for a larger symbol universe additionally requires a proved partition adapter.
-/

universe u v

namespace RegexRel.RegexDecision

variable {C : Type u} {α : Type v} [DecidableEq C]

/-- The same concrete transition algorithm without a finite-carrier subtype,
which makes bounded certificates compact and directly kernel-reducible. -/
def residualMachine (test : C → α → Bool) (r : Regex C) :
    Machine α (Finset (Regex C)) where
  start := {r}
  step := partialStep test
  accept := linearNullable

theorem residualMachine_runFrom (test : C → α → Bool) (r : Regex C)
    (S : Finset (Regex C)) (word : List α) :
    (residualMachine test r).runFrom S word = partialWord test S word := by
  induction word generalizing S with
  | nil => rfl
  | cons a word ih => exact ih (partialStep test S a)

theorem residualMachine_accepts_eq (test : C → α → Bool) (r : Regex C)
    (word : List α) :
    (residualMachine test r).accepts word = antimirovMatch test r word := by
  change linearNullable ((residualMachine test r).runFrom {r} word) = _
  rw [residualMachine_runFrom]
  rfl

theorem residualMachine_correct (test : C → α → Bool) (r : Regex C)
    (word : List α) :
    (residualMachine test r).accepts word = true ↔ word ∈ r.denote test := by
  rw [residualMachine_accepts_eq, antimirovMatch_correct]

section FiniteAlphabet

variable [Fintype α]

/-- Total language-equivalence decision. -/
def equivalent (test : C → α → Bool) (r s : Regex C) : Bool :=
  Search.decideEquivalent (partialMachine test r) (partialMachine test s)

theorem equivalent_correct (test : C → α → Bool) (r s : Regex C) :
    equivalent test r s = true ↔ r.denote test = s.denote test := by
  rw [equivalent, Search.decideEquivalent_iff]
  constructor
  · intro h
    apply Language.ext
    intro word
    rw [← partialMachine_correct test r word, ← partialMachine_correct test s word, h word]
  · intro h word
    apply Bool.eq_iff_iff.mpr
    change (partialMachine test r).accepts word = true ↔
      (partialMachine test s).accepts word = true
    rw [partialMachine_correct, partialMachine_correct, h]

/-- Total inclusion decision, with the repository's left-to-right direction. -/
def included (test : C → α → Bool) (r s : Regex C) : Bool :=
  Search.decideIncluded (partialMachine test r) (partialMachine test s)

theorem included_correct (test : C → α → Bool) (r s : Regex C) :
    included test r s = true ↔ r.denote test ≤ s.denote test := by
  rw [included, Search.decideIncluded_iff]
  constructor
  · intro h word hw
    exact (partialMachine_correct test s word).mp
      (h word ((partialMachine_correct test r word).mpr hw))
  · intro h word hw
    exact (partialMachine_correct test s word).mpr
      (h ((partialMachine_correct test r word).mp hw))

/-- Total language-emptiness decision. -/
def empty (test : C → α → Bool) (r : Regex C) : Bool :=
  Search.decideEmpty (partialMachine test r)

theorem empty_correct (test : C → α → Bool) (r : Regex C) :
    empty test r = true ↔ r.denote test = 0 := by
  rw [empty, Search.decideEmpty_iff]
  constructor
  · intro h
    apply Language.ext
    intro word
    have hn : word ∉ r.denote test := by
      intro hw
      have hm := (partialMachine_correct test r word).mpr hw
      rw [h word] at hm
      contradiction
    exact iff_of_false hn (Language.notMem_zero word)
  · intro h word
    apply Bool.eq_false_iff.mpr
    intro hm
    have hw := (partialMachine_correct test r word).mp hm
    rw [h] at hw
    exact Language.notMem_zero word hw

/-- Total decision that the languages share at least one word. -/
def overlap (test : C → α → Bool) (r s : Regex C) : Bool :=
  !(Search.decideDisjoint (partialMachine test r) (partialMachine test s))

theorem overlap_correct (test : C → α → Bool) (r s : Regex C) :
    overlap test r s = true ↔ ∃ word, word ∈ r.denote test ∧ word ∈ s.denote test := by
  classical
  rw [overlap, Bool.not_eq_true', Bool.eq_false_iff]
  constructor
  · intro h
    by_contra hn
    apply h
    apply (Search.decideDisjoint_iff (partialMachine test r) (partialMachine test s)).mpr
    intro word hw
    exact hn ⟨word, (partialMachine_correct test r word).mp hw.1,
      (partialMachine_correct test s word).mp hw.2⟩
  · rintro ⟨word, hw⟩ hdisjoint
    exact ((Search.decideDisjoint_iff (partialMachine test r) (partialMachine test s)).mp
      hdisjoint) word
      ⟨(partialMachine_correct test r word).mpr hw.1,
        (partialMachine_correct test s word).mpr hw.2⟩

/-- Relation checking agrees with the independently proved Brzozowski matcher
on every word, not merely on a bounded test corpus. -/
theorem equivalent_brzozowski (test : C → α → Bool) (r s : Regex C) :
    equivalent test r s = true ↔
      ∀ word, Regex.brzozowskiMatch test r word = Regex.brzozowskiMatch test s word := by
  rw [equivalent_correct]
  constructor
  · intro h word
    apply Bool.eq_iff_iff.mpr
    change Regex.brzozowskiMatch test r word = true ↔ Regex.brzozowskiMatch test s word = true
    rw [Regex.brzozowskiMatch_correct, Regex.brzozowskiMatch_correct, h]
  · intro h
    apply Language.ext
    intro word
    rw [← Regex.brzozowskiMatch_correct test r word,
      ← Regex.brzozowskiMatch_correct test s word, h word]

/-- Search for, then independently check, a finite closed equivalence relation. -/
def certifyEquivalent (test : C → α → Bool) (r s : Regex C) (fuel : Nat) : Bool :=
  Search.verifyWithFuel ((residualMachine test r).product (residualMachine test s))
    (fun pair => decide (linearNullable pair.1 = linearNullable pair.2)) fuel

theorem certifyEquivalent_sound (test : C → α → Bool) (r s : Regex C) (fuel : Nat)
    (checked : certifyEquivalent test r s fuel = true) :
    r.denote test = s.denote test := by
  apply Language.ext
  intro word
  have h := Search.verifyWithFuel_sound
    ((residualMachine test r).product (residualMachine test s))
    (fun pair => decide (linearNullable pair.1 = linearNullable pair.2)) fuel checked word
  have hb : (residualMachine test r).accepts word = (residualMachine test s).accepts word := by
    simpa only [Machine.product_run, decide_eq_true_eq, Machine.accepts,
      residualMachine] using h
  rw [← residualMachine_correct test r word, ← residualMachine_correct test s word, hb]

/-- A checked closed invariant for left-to-right language inclusion. -/
def certifyIncluded (test : C → α → Bool) (r s : Regex C) (fuel : Nat) : Bool :=
  Search.verifyWithFuel ((residualMachine test r).product (residualMachine test s))
    (fun pair => decide (linearNullable pair.1 = true → linearNullable pair.2 = true)) fuel

theorem certifyIncluded_sound (test : C → α → Bool) (r s : Regex C) (fuel : Nat)
    (checked : certifyIncluded test r s fuel = true) :
    r.denote test ≤ s.denote test := by
  intro word hw
  have h := Search.verifyWithFuel_sound
    ((residualMachine test r).product (residualMachine test s))
    (fun pair => decide (linearNullable pair.1 = true → linearNullable pair.2 = true))
    fuel checked word
  have hb : (residualMachine test r).accepts word = true →
      (residualMachine test s).accepts word = true := by
    simpa only [Machine.product_run, decide_eq_true_eq, Machine.accepts,
      residualMachine] using h
  exact (residualMachine_correct test s word).mp
    (hb ((residualMachine_correct test r word).mpr hw))

/-- A checked closed invariant certifying that no accepting state is reachable. -/
def certifyEmpty (test : C → α → Bool) (r : Regex C) (fuel : Nat) : Bool :=
  Search.verifyWithFuel (residualMachine test r) (fun S => decide (linearNullable S = false)) fuel

theorem certifyEmpty_sound (test : C → α → Bool) (r : Regex C) (fuel : Nat)
    (checked : certifyEmpty test r fuel = true) : r.denote test = 0 := by
  apply Language.ext
  intro word
  have h := Search.verifyWithFuel_sound (residualMachine test r)
    (fun S => decide (linearNullable S = false)) fuel checked word
  have hb : (residualMachine test r).accepts word = false := by
    simpa only [Machine.accepts, residualMachine] using (of_decide_eq_true h)
  have hn : word ∉ r.denote test := by
    intro hw
    have htrue := (residualMachine_correct test r word).mpr hw
    rw [hb] at htrue
    contradiction
  exact iff_of_false hn (Language.notMem_zero word)

/-- A checked invariant certifying absence of a common accepted word. -/
def certifyDisjoint (test : C → α → Bool) (r s : Regex C) (fuel : Nat) : Bool :=
  Search.verifyWithFuel ((residualMachine test r).product (residualMachine test s))
    (fun pair => decide (¬ (linearNullable pair.1 = true ∧ linearNullable pair.2 = true))) fuel

theorem certifyDisjoint_sound (test : C → α → Bool) (r s : Regex C) (fuel : Nat)
    (checked : certifyDisjoint test r s fuel = true) :
    ∀ word, ¬ (word ∈ r.denote test ∧ word ∈ s.denote test) := by
  intro word hw
  have h := Search.verifyWithFuel_sound
    ((residualMachine test r).product (residualMachine test s))
    (fun pair => decide (¬ (linearNullable pair.1 = true ∧ linearNullable pair.2 = true)))
    fuel checked word
  have hb : ¬ ((residualMachine test r).accepts word = true ∧
      (residualMachine test s).accepts word = true) := by
    simpa only [Machine.product_run, decide_eq_true_eq, Machine.accepts,
      residualMachine] using h
  exact hb ⟨(residualMachine_correct test r word).mpr hw.1,
    (residualMachine_correct test s word).mpr hw.2⟩

end FiniteAlphabet

/-- A concrete word distinguishes the two languages. -/
def checkSeparation (test : C → α → Bool) (r s : Regex C) (word : List α) : Bool :=
  decide (antimirovMatch test r word ≠ antimirovMatch test s word)

theorem checkSeparation_sound (test : C → α → Bool) (r s : Regex C) (word : List α)
    (checked : checkSeparation test r s word = true) : r.denote test ≠ s.denote test := by
  intro heq
  have h := of_decide_eq_true checked
  apply h
  apply Bool.eq_iff_iff.mpr
  rw [antimirovMatch_correct, antimirovMatch_correct, heq]

/-- A concrete counterexample to left-to-right inclusion. -/
def checkOutside (test : C → α → Bool) (r s : Regex C) (word : List α) : Bool :=
  antimirovMatch test r word && !(antimirovMatch test s word)

theorem checkOutside_sound (test : C → α → Bool) (r s : Regex C) (word : List α)
    (checked : checkOutside test r s word = true) : ¬ r.denote test ≤ s.denote test := by
  simp only [checkOutside, Bool.and_eq_true, Bool.not_eq_true'] at checked
  intro hsub
  have hr := (antimirovMatch_correct test r word).mp checked.1
  have hs := (antimirovMatch_correct test s word).mpr (hsub hr)
  rw [checked.2] at hs
  contradiction

/-- A concrete witness that belongs to both languages. -/
def checkOverlap (test : C → α → Bool) (r s : Regex C) (word : List α) : Bool :=
  antimirovMatch test r word && antimirovMatch test s word

theorem checkOverlap_sound (test : C → α → Bool) (r s : Regex C) (word : List α)
    (checked : checkOverlap test r s word = true) :
    ∃ w, w ∈ r.denote test ∧ w ∈ s.denote test := by
  simp only [checkOverlap, Bool.and_eq_true, antimirovMatch_correct] at checked
  exact ⟨word, checked⟩

end RegexRel.RegexDecision
