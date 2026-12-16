module

public import RegexRel.NFA
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# Executable union-congruence certificates

This is the soundness direction needed by HKC. Saturation performs the concrete
subset-triggered union updates. Equality of two bounded saturations is proved
sound for every interpretation respecting the relation equations. An induction
on words then proves the bisimulation-up-to rule without assuming its correctness.

An insufficient saturation/search budget may reject a valid certificate. No
completeness claim for a particular budget is made here.
-/

namespace RegexRel.HKC

universe u v

variable {α : Type u} {σ : Type v} [DecidableEq σ]

abbrev Pair (σ : Type v) := Finset σ × Finset σ
abbrev Relation (σ : Type v) := List (Pair σ)

def addIfCovered (need extra states : Finset σ) : Finset σ :=
  if need ⊆ states then states ∪ extra else states

def closePass : Relation σ → Finset σ → Finset σ
  | [], states => states
  | pair :: rest, states =>
      let first := addIfCovered pair.1 pair.2 states
      let second := addIfCovered pair.2 pair.1 first
      closePass rest second

def closure : Nat → Relation σ → Finset σ → Finset σ
  | 0, _, states => states
  | fuel + 1, rel, states => closure fuel rel (closePass rel states)

def congruent (fuel : Nat) (rel : Relation σ) (left right : Finset σ) : Bool :=
  decide (closure fuel rel left = closure fuel rel right)

theorem addIfCovered_preserves (N : FinNFA α σ) (need extra states : Finset σ)
    (word : List α) (equation : N.AcceptsSet need word ↔ N.AcceptsSet extra word) :
    N.AcceptsSet (addIfCovered need extra states) word ↔ N.AcceptsSet states word := by
  unfold addIfCovered
  split
  · rename_i h
    rw [N.acceptsSet_union]
    constructor
    · intro hacc
      rcases hacc with hacc | hacc
      · exact hacc
      · exact N.acceptsSet_mono h word (equation.mpr hacc)
    · exact Or.inl
  · rfl

theorem closePass_preserves (N : FinNFA α σ) (rel : Relation σ) (states : Finset σ)
    (word : List α)
    (equations : ∀ pair ∈ rel, N.AcceptsSet pair.1 word ↔ N.AcceptsSet pair.2 word) :
    N.AcceptsSet (closePass rel states) word ↔ N.AcceptsSet states word := by
  induction rel generalizing states with
  | nil => rfl
  | cons pair rest ih =>
      have heq := equations pair List.mem_cons_self
      have hfirst := addIfCovered_preserves N pair.1 pair.2 states word heq
      have hsecond := addIfCovered_preserves N pair.2 pair.1
        (addIfCovered pair.1 pair.2 states) word heq.symm
      exact (ih _ (fun p hp => equations p (List.mem_cons_of_mem _ hp))).trans
        (hsecond.trans hfirst)

theorem closure_preserves (N : FinNFA α σ) (fuel : Nat) (rel : Relation σ)
    (states : Finset σ) (word : List α)
    (equations : ∀ pair ∈ rel, N.AcceptsSet pair.1 word ↔ N.AcceptsSet pair.2 word) :
    N.AcceptsSet (closure fuel rel states) word ↔ N.AcceptsSet states word := by
  induction fuel generalizing states with
  | zero => rfl
  | succ fuel ih =>
      exact (ih (closePass rel states)).trans (closePass_preserves N rel states word equations)

theorem congruent_sound (N : FinNFA α σ) (fuel : Nat) (rel : Relation σ)
    (left right : Finset σ) (word : List α)
    (equations : ∀ pair ∈ rel, N.AcceptsSet pair.1 word ↔ N.AcceptsSet pair.2 word)
    (checked : congruent fuel rel left right = true) :
    N.AcceptsSet left word ↔ N.AcceptsSet right word := by
  have heq : closure fuel rel left = closure fuel rel right := of_decide_eq_true checked
  have hleft := closure_preserves N fuel rel left word equations
  have hright := closure_preserves N fuel rel right word equations
  rw [heq] at hleft
  exact hleft.symm.trans hright

def Valid (N : FinNFA α σ) (fuel : Nat) (rel : Relation σ) : Prop :=
  ∀ pair ∈ rel,
    N.acceptSet pair.1 = N.acceptSet pair.2 ∧
    ∀ a, congruent fuel rel (N.post pair.1 a) (N.post pair.2 a) = true

instance [Fintype α] (N : FinNFA α σ) (fuel : Nat) (rel : Relation σ) :
    Decidable (Valid N fuel rel) := by
  unfold Valid
  infer_instance

def check [Fintype α] (N : FinNFA α σ) (fuel : Nat) (rel : Relation σ)
    (left right : Finset σ) : Bool :=
  decide (congruent fuel rel left right = true ∧ Valid N fuel rel)

/-- The up-to proof: the induction hypothesis supplies the relation equations
for the shorter suffix, so successor saturation is justified noncircularly. -/
theorem pairs_sound (N : FinNFA α σ) (fuel : Nat) (rel : Relation σ)
    (valid : Valid N fuel rel) (word : List α) :
    ∀ pair ∈ rel, N.AcceptsSet pair.1 word ↔ N.AcceptsSet pair.2 word := by
  induction word with
  | nil =>
      intro pair hp
      rw [N.acceptsSet_nil, N.acceptsSet_nil, (valid pair hp).1]
  | cons a word ih =>
      intro pair hp
      rw [N.acceptsSet_cons, N.acceptsSet_cons]
      exact congruent_sound N fuel rel _ _ word ih ((valid pair hp).2 a)

theorem check_sound [Fintype α] (N : FinNFA α σ) (fuel : Nat) (rel : Relation σ)
    (left right : Finset σ) (checked : check N fuel rel left right = true)
    (word : List α) : N.AcceptsSet left word ↔ N.AcceptsSet right word := by
  have h : congruent fuel rel left right = true ∧ Valid N fuel rel := of_decide_eq_true checked
  exact congruent_sound N fuel rel left right word (pairs_sound N fuel rel h.2 word) h.1

/-- Concrete HKC worklist: skip congruent pairs; otherwise compare outputs and
enqueue all symbolic successors after extending the equation relation. -/
def discover [Fintype α] [LinearOrder α] (N : FinNFA α σ) (closureFuel : Nat) :
    Nat → List (Pair σ) → Relation σ → Relation σ
  | 0, _, rel => rel
  | _ + 1, [], rel => rel
  | fuel + 1, pair :: todo, rel =>
      if congruent closureFuel rel pair.1 pair.2 then discover N closureFuel fuel todo rel
      else if N.acceptSet pair.1 = N.acceptSet pair.2 then
        discover N closureFuel fuel
          (todo ++ (Finset.univ.sort (· ≤ ·)).map
            (fun a => (N.post pair.1 a, N.post pair.2 a)))
          (pair :: rel)
      else rel

/-- `true` proves equivalence. `false` is an inconclusive bounded attempt. -/
def verifyEquivalence [Fintype α] [LinearOrder α]
    (N : FinNFA α σ) (closureFuel searchFuel : Nat)
    (left right : Finset σ) : Bool :=
  check N closureFuel (discover N closureFuel searchFuel [(left, right)] []) left right

theorem verifyEquivalence_sound [Fintype α] [LinearOrder α] (N : FinNFA α σ)
    (closureFuel searchFuel : Nat) (left right : Finset σ)
    (h : verifyEquivalence N closureFuel searchFuel left right = true) (word : List α) :
    N.AcceptsSet left word ↔ N.AcceptsSet right word :=
  check_sound N closureFuel _ left right h word

def verifyInclusion [Fintype α] [LinearOrder α]
    (N : FinNFA α σ) (closureFuel searchFuel : Nat)
    (left right : Finset σ) : Bool :=
  verifyEquivalence N closureFuel searchFuel (left ∪ right) right

theorem verifyInclusion_sound [Fintype α] [LinearOrder α] (N : FinNFA α σ)
    (closureFuel searchFuel : Nat) (left right : Finset σ)
    (h : verifyInclusion N closureFuel searchFuel left right = true) (word : List α) :
    N.AcceptsSet left word → N.AcceptsSet right word := by
  intro hw
  apply (verifyEquivalence_sound N closureFuel searchFuel (left ∪ right) right h word).mp
  exact (N.acceptsSet_union left right word).mpr (Or.inl hw)

end RegexRel.HKC
