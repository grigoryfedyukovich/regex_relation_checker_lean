module

public import RegexRel.Machine
public import Mathlib.Data.Finset.Union

@[expose] public section

/-! # Finitely branching executable NFAs and their subset machines -/

namespace RegexRel

universe u v

structure FinNFA (α : Type u) (σ : Type v) where
  start : Finset σ
  step : σ → α → Finset σ
  accept : σ → Bool

namespace FinNFA

variable {α : Type u} {σ : Type v} [DecidableEq σ]

def post (N : FinNFA α σ) (states : Finset σ) (a : α) : Finset σ :=
  states.biUnion (fun q => N.step q a)

def acceptSet (N : FinNFA α σ) (states : Finset σ) : Bool :=
  decide (∃ q ∈ states, N.accept q = true)

def toMachine (N : FinNFA α σ) : Machine α (Finset σ) where
  start := N.start
  step := N.post
  accept := N.acceptSet

def AcceptsFrom (N : FinNFA α σ) (q : σ) : List α → Prop
  | [] => N.accept q = true
  | a :: word => ∃ next ∈ N.step q a, N.AcceptsFrom next word

def AcceptsSet (N : FinNFA α σ) (states : Finset σ) (word : List α) : Prop :=
  ∃ q ∈ states, N.AcceptsFrom q word

omit [DecidableEq σ] in
theorem acceptsSet_mono (N : FinNFA α σ) {left right : Finset σ}
    (h : left ⊆ right) (word : List α) :
    N.AcceptsSet left word → N.AcceptsSet right word := by
  rintro ⟨q, hq, hw⟩
  exact ⟨q, h hq, hw⟩

theorem post_mono (N : FinNFA α σ) {left right : Finset σ} (h : left ⊆ right)
    (a : α) : N.post left a ⊆ N.post right a := by
  intro q hq
  obtain ⟨r, hr, hqr⟩ := Finset.mem_biUnion.mp hq
  exact Finset.mem_biUnion.mpr ⟨r, h hr, hqr⟩

omit [DecidableEq σ] in
@[simp] theorem acceptsSet_nil (N : FinNFA α σ) (states : Finset σ) :
    N.AcceptsSet states [] ↔ N.acceptSet states = true := by
  simp [AcceptsSet, AcceptsFrom, acceptSet]

theorem acceptsSet_cons (N : FinNFA α σ) (states : Finset σ) (a : α) (word : List α) :
    N.AcceptsSet states (a :: word) ↔ N.AcceptsSet (N.post states a) word := by
  constructor
  · rintro ⟨q, hq, next, hn, hw⟩
    exact ⟨next, Finset.mem_biUnion.mpr ⟨q, hq, hn⟩, hw⟩
  · rintro ⟨next, hn, hw⟩
    obtain ⟨q, hq, hnext⟩ := Finset.mem_biUnion.mp hn
    exact ⟨q, hq, next, hnext, hw⟩

theorem acceptsSet_union (N : FinNFA α σ) (left right : Finset σ) (word : List α) :
    N.AcceptsSet (left ∪ right) word ↔
      N.AcceptsSet left word ∨ N.AcceptsSet right word := by
  constructor
  · rintro ⟨q, hq, hw⟩
    rcases Finset.mem_union.mp hq with hq | hq
    · exact Or.inl ⟨q, hq, hw⟩
    · exact Or.inr ⟨q, hq, hw⟩
  · rintro (⟨q, hq, hw⟩ | ⟨q, hq, hw⟩)
    · exact ⟨q, Finset.mem_union_left _ hq, hw⟩
    · exact ⟨q, Finset.mem_union_right _ hq, hw⟩

theorem subset_run_spec (N : FinNFA α σ) (states : Finset σ) (word : List α) :
    N.acceptSet (N.toMachine.runFrom states word) = true ↔ N.AcceptsSet states word := by
  induction word generalizing states with
  | nil => exact (acceptsSet_nil N states).symm
  | cons a word ih =>
      exact (ih (N.post states a)).trans (acceptsSet_cons N states a word).symm

theorem subset_accepts_spec (N : FinNFA α σ) (word : List α) :
    N.toMachine.accepts word = true ↔ N.AcceptsSet N.start word :=
  subset_run_spec N N.start word

end FinNFA
end RegexRel
