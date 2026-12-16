module

public import RegexRel.MinimumWord
public import RegexRel.Brzozowski

@[expose] public section

/-!
# Canonical concrete overlap shortcut

The repaired Rust abstraction path first tries the minimum word of each full
language. If such a minimum is common to both languages, it is the canonical
minimum of their intersection. When neither test establishes an answer, the
shortcut must defer to a concrete search. An abstract marker word is never
used to justify a concrete minimum here.

This executable model uses the already verified derivative matcher for replay.
The existing matcher/Thompson agreement results give the same language-level
membership contract. Mutable Rust NFA replay, wall-clock scheduling and the
concrete fallback queue remain source-refinement obligations.
-/

namespace RegexRel.CanonicalOverlap

open WordOrder MinimumWord
universe u v
variable {C : Type u} {α : Type v} [LinearOrder α]

theorem common_minimum_left {L K : Language α} {word : List α}
    (hmin : IsMinimum L word) (hcommon : word ∈ K) :
    IsMinimum (L ⊓ K) word :=
  ⟨⟨hmin.1, hcommon⟩, fun other hother => hmin.2 other hother.1⟩

theorem common_minimum_right {L K : Language α} {word : List α}
    (hmin : IsMinimum K word) (hcommon : word ∈ L) :
    IsMinimum (L ⊓ K) word :=
  ⟨⟨hcommon, hmin.1⟩, fun other hother => hmin.2 other hother.2⟩

inductive Outcome (α : Type v) where
  | disjoint
  | found (word : List α)
  | deferred
  deriving DecidableEq, Repr

def Sound (L K : Language α) : Outcome α → Prop
  | .disjoint => L ⊓ K = 0
  | .found word => IsMinimum (L ⊓ K) word
  | .deferred => True

/-- Replay on both original expressions. Only a proved whole-language minimum
can be supplied to the soundness theorem below. -/
def inspect (test : C → α → Bool) (left right : Regex C) :
    BoundedResult α → Outcome α
  | .empty => .disjoint
  | .word value =>
      if left.brzozowskiMatch test value && right.brzozowskiMatch test value then
        .found value
      else .deferred
  | .deferred => .deferred

theorem inspect_sound_left (test : C → α → Bool) (left right : Regex C)
    (answer : BoundedResult α) (h : BoundedSpec (left.denote test) answer) :
    Sound (left.denote test) (right.denote test) (inspect test left right answer) := by
  cases answer with
  | empty =>
      change left.denote test = 0 at h
      change left.denote test ⊓ right.denote test = 0
      ext word
      change (word ∈ left.denote test ∧ word ∈ right.denote test) ↔
        word ∈ (0 : Language α)
      simp only [h, Language.notMem_zero, false_and]
  | word value =>
      simp only [inspect]
      split
      · rename_i hboth
        exact common_minimum_left h
          ((Regex.brzozowskiMatch_correct test right value).mp
            (Bool.and_eq_true_iff.mp hboth).2)
      · trivial
  | deferred => trivial

theorem inspect_sound_right (test : C → α → Bool) (left right : Regex C)
    (answer : BoundedResult α) (h : BoundedSpec (right.denote test) answer) :
    Sound (left.denote test) (right.denote test) (inspect test left right answer) := by
  cases answer with
  | empty =>
      change right.denote test = 0 at h
      change left.denote test ⊓ right.denote test = 0
      ext word
      change (word ∈ left.denote test ∧ word ∈ right.denote test) ↔
        word ∈ (0 : Language α)
      simp only [h, Language.notMem_zero, and_false]
  | word value =>
      simp only [inspect]
      split
      · rename_i hboth
        exact common_minimum_right h
          ((Regex.brzozowskiMatch_correct test left value).mp
            (Bool.and_eq_true_iff.mp hboth).1)
      · trivial
  | deferred => trivial

def firstDefinitive (first second : Outcome α) : Outcome α :=
  match first with
  | .deferred => second
  | answer => answer

theorem firstDefinitive_sound {L K : Language α} {first second : Outcome α}
    (hfirst : Sound L K first) (hsecond : Sound L K second) :
    Sound L K (firstDefinitive first second) := by
  cases first <;> assumption

/-- Try both independently computed whole-language minima. A deferred result
requires the external concrete fallback; it is not a disjointness answer. -/
def shortcut (alphabet : List α) (test : C → α → Bool) (maxSymbols : Nat)
    (left right : Regex C) : Outcome α :=
  firstDefinitive
    (inspect test left right (boundedMinimum alphabet test maxSymbols left))
    (inspect test left right (boundedMinimum alphabet test maxSymbols right))

/-- Universal correctness of the actual executable shortcut, including its
strict concrete witness order. No correctness premise about an arbitrary
overlap solver is used. -/
theorem shortcut_sound (alphabet : List α) (covers : ∀ a, a ∈ alphabet)
    (test : C → α → Bool) (maxSymbols : Nat) (left right : Regex C) :
    Sound (left.denote test) (right.denote test)
      (shortcut alphabet test maxSymbols left right) := by
  apply firstDefinitive_sound
  · exact inspect_sound_left test left right _
      (boundedMinimum_spec alphabet covers test maxSymbols left)
  · exact inspect_sound_right test left right _
      (boundedMinimum_spec alphabet covers test maxSymbols right)

theorem shortcut_found (alphabet : List α) (covers : ∀ a, a ∈ alphabet)
    (test : C → α → Bool) (maxSymbols : Nat) (left right : Regex C)
    {word : List α} (h : shortcut alphabet test maxSymbols left right = .found word) :
    IsMinimum (left.denote test ⊓ right.denote test) word := by
  have hs := shortcut_sound alphabet covers test maxSymbols left right
  simpa only [h, Sound] using hs

theorem shortcut_disjoint (alphabet : List α) (covers : ∀ a, a ∈ alphabet)
    (test : C → α → Bool) (maxSymbols : Nat) (left right : Regex C)
    (h : shortcut alphabet test maxSymbols left right = .disjoint) :
    left.denote test ⊓ right.denote test = 0 := by
  have hs := shortcut_sound alphabet covers test maxSymbols left right
  simpa only [h, Sound] using hs

/-- An output guard can defer even for a nonempty language. The witness remains
a mathematical minimum; deferral records only operational incompleteness. -/
theorem defer_nonempty (alphabet : List α) (covers : ∀ a, a ∈ alphabet)
    (test : C → α → Bool) (r : Regex C) {word : List α} {maxSymbols : Nat}
    (hword : minimum alphabet test r = some word) (hlimit : maxSymbols < word.length) :
    boundedMinimum alphabet test maxSymbols r = .deferred ∧ (r.denote test).Nonempty := by
  constructor
  · simp only [boundedMinimum, hword]
    exact output_limit_defers hlimit
  · exact ⟨word, (minimum_some alphabet covers test r hword).1⟩

end RegexRel.CanonicalOverlap
