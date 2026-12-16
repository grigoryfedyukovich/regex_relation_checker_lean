module

public import RegexRel.Machine
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
# Finite reachability and checked closed invariants

`saturate` computes a least transition-closed finite set. Its recursive calls
strictly increase the set of visited states, and termination is proved from the
finite carrier. The independent invariant checker also works for infinite state
types, provided the supplied certificate itself is finite.
-/

namespace RegexRel.Search

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w}

def Closed (M : Machine α σ) (states : Finset σ) : Prop :=
  ∀ q ∈ states, ∀ a, M.step q a ∈ states

instance [Fintype α] [DecidableEq σ] (M : Machine α σ) (states : Finset σ) :
    Decidable (Closed M states) := by
  unfold Closed
  infer_instance

theorem runFrom_mem [DecidableEq σ] (M : Machine α σ) (states : Finset σ)
    (closed : Closed M states) {q : σ} (hq : q ∈ states) (word : List α) :
    M.runFrom q word ∈ states := by
  induction word generalizing q with
  | nil => exact hq
  | cons a word ih => exact ih (closed q hq a)

section Certificate

variable [Fintype α] [DecidableEq σ]

def checkInvariant (M : Machine α σ) (good : σ → Bool) (states : Finset σ) : Bool :=
  decide (M.start ∈ states ∧ (∀ q ∈ states, good q = true) ∧ Closed M states)

theorem checkInvariant_sound (M : Machine α σ) (good : σ → Bool) (states : Finset σ)
    (checked : checkInvariant M good states = true) (word : List α) :
    good (M.run word) = true := by
  have h := of_decide_eq_true checked
  exact h.2.1 _ (runFrom_mem M states h.2.2 h.1 word)

/-- A real bounded saturation procedure; the caller cannot infer completeness
from the fuel alone. The final check below makes every definitive answer sound. -/
def expand (M : Machine α σ) (states : Finset σ) : Finset σ :=
  states ∪ states.biUnion (fun q => Finset.univ.image (M.step q))

def explore (M : Machine α σ) : Nat → Finset σ → Finset σ
  | 0, states => states
  | fuel + 1, states =>
      let next := expand M states
      if next = states then states else explore M fuel next

/-- `true` certifies that no bad state is reachable. `false` is inconclusive. -/
def verifyWithFuel (M : Machine α σ) (good : σ → Bool) (fuel : Nat) : Bool :=
  checkInvariant M good (explore M fuel {M.start})

theorem verifyWithFuel_sound (M : Machine α σ) (good : σ → Bool) (fuel : Nat)
    (checked : verifyWithFuel M good fuel = true) (word : List α) :
    good (M.run word) = true :=
  checkInvariant_sound M good _ checked word

theorem subset_expand (M : Machine α σ) (states : Finset σ) :
    states ⊆ expand M states := Finset.subset_union_left

theorem step_mem_expand (M : Machine α σ) (states : Finset σ)
    {q : σ} (hq : q ∈ states) (a : α) : M.step q a ∈ expand M states := by
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩

theorem expand_induction (M : Machine α σ) (states : Finset σ) (P : σ → Prop)
    (seed : ∀ q ∈ states, P q) (next : ∀ q a, P q → P (M.step q a)) :
    ∀ q ∈ expand M states, P q := by
  intro q hq
  rcases Finset.mem_union.mp hq with hq | hq
  · exact seed q hq
  · obtain ⟨r, hr, hqr⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨a, _, hqa⟩ := Finset.mem_image.mp hqr
    subst q
    exact next r a (seed r hr)

end Certificate

section Finite

variable [Fintype α] [DecidableEq σ]

/-- A computed least closed region, including its semantic induction principle. -/
structure Closure (M : Machine α σ) (seed : Finset σ) where
  states : Finset σ
  contains : seed ⊆ states
  closed : Closed M states
  inductionPrinciple : ∀ P : σ → Prop, (∀ q ∈ seed, P q) →
    (∀ q a, P q → P (M.step q a)) → ∀ q ∈ states, P q

def saturate [Fintype σ] (M : Machine α σ) (seed : Finset σ) : Closure M seed :=
  if h : expand M seed ⊆ seed then
    { states := seed
      contains := Finset.Subset.refl _
      closed := fun _ hq a => h (step_mem_expand M seed hq a)
      inductionPrinciple := fun _ hp _ => hp }
  else
    let recResult := saturate M (expand M seed)
    { states := recResult.states
      contains := fun _ hq => recResult.contains (subset_expand M seed hq)
      closed := recResult.closed
      inductionPrinciple := fun P hp hs =>
        recResult.inductionPrinciple P (expand_induction M seed P hp hs) hs }
termination_by Fintype.card σ - seed.card
decreasing_by
  have hstrict : seed ⊂ expand M seed := ⟨subset_expand M seed, h⟩
  have hcard := Finset.card_lt_card hstrict
  have hbound := Finset.card_le_univ (expand M seed)
  omega

variable [Fintype σ]

def reachable (M : Machine α σ) : Finset σ := (saturate M {M.start}).states

theorem mem_reachable_iff (M : Machine α σ) (q : σ) :
    q ∈ reachable M ↔ ∃ word, M.run word = q := by
  constructor
  · intro hq
    apply (saturate M {M.start}).inductionPrinciple (fun q => ∃ word, M.run word = q) ?_ ?_ q hq
    · intro r hr
      have hr' : r = M.start := Finset.mem_singleton.mp hr
      subst r
      exact ⟨[], rfl⟩
    · intro r a hr
      obtain ⟨word, hw⟩ := hr
      refine ⟨word ++ [a], ?_⟩
      change M.runFrom M.start (word ++ [a]) = M.step r a
      rw [Machine.runFrom_append]
      exact congrArg (fun q => M.step q a) hw
  · rintro ⟨word, rfl⟩
    exact runFrom_mem M _ (saturate M {M.start}).closed
      ((saturate M {M.start}).contains (Finset.mem_singleton_self _)) word

/-- A total finite-state decision procedure, distinct from the bounded checker. -/
def decideSafety (M : Machine α σ) (good : σ → Bool) : Bool :=
  decide (∀ q ∈ reachable M, good q = true)

theorem decideSafety_iff (M : Machine α σ) (good : σ → Bool) :
    decideSafety M good = true ↔ ∀ word, good (M.run word) = true := by
  simp only [decideSafety, decide_eq_true_eq]
  constructor
  · intro h word
    exact h _ ((mem_reachable_iff M _).mpr ⟨word, rfl⟩)
  · intro h q hq
    obtain ⟨word, rfl⟩ := (mem_reachable_iff M q).mp hq
    exact h word

end Finite

section Relations

variable [Fintype α] [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]

def decideEquivalent (A : Machine α σ) (B : Machine α τ) : Bool :=
  decideSafety (A.product B) (fun pair => decide (A.accept pair.1 = B.accept pair.2))

theorem decideEquivalent_iff (A : Machine α σ) (B : Machine α τ) :
    decideEquivalent A B = true ↔ ∀ word, A.accepts word = B.accepts word := by
  rw [decideEquivalent, decideSafety_iff]
  simp only [Machine.product_run, decide_eq_true_eq, Machine.accepts]

def decideIncluded (A : Machine α σ) (B : Machine α τ) : Bool :=
  decideSafety (A.product B)
    (fun pair => decide (A.accept pair.1 = true → B.accept pair.2 = true))

theorem decideIncluded_iff (A : Machine α σ) (B : Machine α τ) :
    decideIncluded A B = true ↔ ∀ word, A.accepts word = true → B.accepts word = true := by
  rw [decideIncluded, decideSafety_iff]
  simp only [Machine.product_run, decide_eq_true_eq, Machine.accepts]

def decideDisjoint (A : Machine α σ) (B : Machine α τ) : Bool :=
  decideSafety (A.product B)
    (fun pair => decide (¬ (A.accept pair.1 = true ∧ B.accept pair.2 = true)))

theorem decideDisjoint_iff (A : Machine α σ) (B : Machine α τ) :
    decideDisjoint A B = true ↔
      ∀ word, ¬ (A.accepts word = true ∧ B.accepts word = true) := by
  rw [decideDisjoint, decideSafety_iff]
  simp only [Machine.product_run, decide_eq_true_eq, Machine.accepts]

def decideEmpty (M : Machine α σ) : Bool :=
  decideSafety M (fun q => decide (M.accept q = false))

theorem decideEmpty_iff (M : Machine α σ) :
    decideEmpty M = true ↔ ∀ word, M.accepts word = false := by
  rw [decideEmpty, decideSafety_iff]
  simp only [decide_eq_true_eq, Machine.accepts]

end Relations

end RegexRel.Search
