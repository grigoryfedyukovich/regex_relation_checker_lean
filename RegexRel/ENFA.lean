module

public import RegexRel.Core
public import Mathlib.Computability.EpsilonNFA
public import Mathlib.Data.List.ReduceOption
public import Mathlib.Data.Finset.Basic

@[expose] public section

/-! # Epsilon paths and executable finite-graph data

`EPath` erases epsilon labels while retaining a real path through the graph.
`FinENFA` stores Boolean edges; it becomes a finite automaton when its state
carrier has a `Fintype` instance.  No decision procedure for reachability is
assumed here.
-/

universe u v w

namespace RegexRel

inductive EPath {α : Type u} {σ : Type v}
    (edge : σ → Option α → σ → Prop) : σ → List α → σ → Prop where
  | refl (q : σ) : EPath edge q [] q
  | step {p q r : σ} (a : Option α) {word : List α}
      (he : edge p a q) (tail : EPath edge q word r) :
      EPath edge p (a.toList ++ word) r

namespace EPath

variable {α : Type u} {σ : Type v} {τ : Type w}
variable {edge : σ → Option α → σ → Prop}

theorem append {p q r : σ} {left right : List α}
    (hl : EPath edge p left q) (hr : EPath edge q right r) :
    EPath edge p (left ++ right) r := by
  induction hl with
  | refl => exact hr
  | step a he tail ih => simpa only [List.append_assoc] using EPath.step a he (ih hr)

theorem single {p q : σ} (a : Option α) (he : edge p a q) :
    EPath edge p a.toList q := by
  simpa using EPath.step a he (EPath.refl q)

theorem map {other : τ → Option α → τ → Prop} (f : σ → τ)
    (hf : ∀ p a q, edge p a q → other (f p) a (f q))
    {p q : σ} {word : List α} (h : EPath edge p word q) :
    EPath other (f p) word (f q) := by
  induction h with
  | refl q => exact EPath.refl _
  | step a he tail ih => exact EPath.step a (hf _ _ _ he) ih

/-- Local continuation-language invariants imply soundness of every path. -/
theorem sound (I : σ → Language α)
    (hI : ∀ p a q, edge p a q → ∀ word ∈ I q, a.toList ++ word ∈ I p)
    {p q : σ} {word suffix : List α} (h : EPath edge p word q)
    (hs : suffix ∈ I q) : word ++ suffix ∈ I p := by
  induction h with
  | refl => exact hs
  | step a he tail ih =>
      simpa only [List.append_assoc] using hI _ _ _ he _ (ih hs)

end EPath

structure FinENFA (α : Type u) (σ : Type v) where
  start : Finset σ
  edge : σ → Option α → σ → Bool
  accept : σ → Bool

namespace FinENFA

variable {α : Type u} {σ : Type v}

def Path (N : FinENFA α σ) := EPath (fun p a q => N.edge p a q = true)

def Accepts (N : FinENFA α σ) (word : List α) : Prop :=
  ∃ p ∈ N.start, ∃ q, N.accept q = true ∧ N.Path p word q

def toMathlib (N : FinENFA α σ) : εNFA α σ where
  start := {q | q ∈ N.start}
  step p a := {q | N.edge p a q = true}
  accept := {q | N.accept q = true}

theorem path_labels (N : FinENFA α σ) {p q : σ} {word : List α}
    (h : N.Path p word q) :
    ∃ labels, labels.reduceOption = word ∧ N.toMathlib.IsPath p q labels := by
  induction h with
  | refl q => exact ⟨[], rfl, εNFA.IsPath.nil q⟩
  | @step p q r a word he tail ih =>
      obtain ⟨labels, hl, hp⟩ := ih
      refine ⟨a :: labels, ?_, εNFA.IsPath.cons q p r a labels he hp⟩
      cases a <;> simp [hl]

theorem labels_path (N : FinENFA α σ) {p q : σ} {labels : List (Option α)}
    (h : N.toMathlib.IsPath p q labels) : N.Path p labels.reduceOption q := by
  induction h with
  | nil q => exact EPath.refl q
  | cons t s r a labels he tail ih =>
      have hp := EPath.step a he ih
      cases a <;> simpa [Path] using hp

/-- The finite Boolean graph and mathlib's epsilon-NFA have the same language. -/
theorem accepts_iff_mathlib (N : FinENFA α σ) (word : List α) :
    N.Accepts word ↔ word ∈ N.toMathlib.accepts := by
  rw [εNFA.mem_accepts_iff_exists_path]
  constructor
  · rintro ⟨p, hp, q, hq, hw⟩
    obtain ⟨labels, hl, hpath⟩ := N.path_labels hw
    exact ⟨p, q, labels, hp, hq, hl, hpath⟩
  · rintro ⟨p, q, labels, hp, hq, hl, hpath⟩
    refine ⟨p, hp, q, hq, ?_⟩
    simpa only [← hl] using N.labels_path hpath

/-- The existing, proved epsilon-elimination construction preserves our graph
semantics.  This is a mathematical bridge, not an executable closure algorithm. -/
theorem accepts_iff_eliminated (N : FinENFA α σ) (word : List α) :
    N.Accepts word ↔ word ∈ N.toMathlib.toNFA.accepts := by
  rw [εNFA.toNFA_correct]
  exact N.accepts_iff_mathlib word

end FinENFA
end RegexRel
