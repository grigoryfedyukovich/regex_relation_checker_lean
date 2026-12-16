module

public import RegexRel.Search
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Moore refinement and a language-preserving quotient machine

The executable refinement begins with all pairs of states and repeatedly removes
pairs whose outputs differ or whose successors are no longer related. Strict
decrease of the finite relation proves termination. The quotient uses computed
equivalence classes; unreachable powerset values are irrelevant to its run.
This proves preservation, not the Rust class-numbering/sink representation.
-/

namespace RegexRel.Moore

universe u v
variable {α : Type u} {σ : Type v}

def AgreeFrom (M : Machine α σ) (p q : σ) : Prop :=
  ∀ word, M.accept (M.runFrom p word) = M.accept (M.runFrom q word)

theorem agree_refl (M : Machine α σ) (p : σ) : AgreeFrom M p p := fun _ => rfl

theorem agree_symm (M : Machine α σ) {p q : σ} (h : AgreeFrom M p q) :
    AgreeFrom M q p := fun word => (h word).symm

theorem agree_trans (M : Machine α σ) {p q r : σ}
    (h : AgreeFrom M p q) (h' : AgreeFrom M q r) : AgreeFrom M p r :=
  fun word => (h word).trans (h' word)

theorem agree_step (M : Machine α σ) {p q : σ} (h : AgreeFrom M p q) (a : α) :
    AgreeFrom M (M.step p a) (M.step q a) := fun word => h (a :: word)

section Finite
variable [Fintype α] [Fintype σ] [DecidableEq σ]

def refine (M : Machine α σ) (R : Finset (σ × σ)) : Finset (σ × σ) :=
  R.filter (fun pair => M.accept pair.1 = M.accept pair.2 ∧
    ∀ a, (M.step pair.1 a, M.step pair.2 a) ∈ R)

omit [Fintype σ] in
theorem refine_subset (M : Machine α σ) (R : Finset (σ × σ)) :
    refine M R ⊆ R := Finset.filter_subset _ _

omit [Fintype σ] in
theorem refine_keeps_agreement (M : Machine α σ) (R : Finset (σ × σ))
    (hR : ∀ p q, AgreeFrom M p q → (p, q) ∈ R) :
    ∀ p q, AgreeFrom M p q → (p, q) ∈ refine M R := by
  intro p q hpq
  apply Finset.mem_filter.mpr
  exact ⟨hR p q hpq, hpq [], fun a => hR _ _ (agree_step M hpq a)⟩

structure Result (M : Machine α σ) where
  relation : Finset (σ × σ)
  stable : refine M relation = relation
  complete : ∀ p q, AgreeFrom M p q → (p, q) ∈ relation

def refineUntilStable (M : Machine α σ) (R : Finset (σ × σ))
    (complete : ∀ p q, AgreeFrom M p q → (p, q) ∈ R) : Result M :=
  if h : refine M R = R then
    ⟨R, h, complete⟩
  else
    refineUntilStable M (refine M R) (refine_keeps_agreement M R complete)
termination_by R.card
decreasing_by
  exact Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨refine_subset M R, h⟩)

def result (M : Machine α σ) : Result M :=
  refineUntilStable M Finset.univ (fun _ _ _ => Finset.mem_univ _)

def relation (M : Machine α σ) : Finset (σ × σ) := (result M).relation

theorem stable_outputs (M : Machine α σ) {p q : σ}
    (h : (p, q) ∈ relation M) :
    M.accept p = M.accept q ∧ ∀ a, (M.step p a, M.step q a) ∈ relation M := by
  have h' : (p, q) ∈ refine M (relation M) := by
    rw [show refine M (relation M) = relation M from (result M).stable]
    exact h
  exact (Finset.mem_filter.mp h').2

theorem relation_sound (M : Machine α σ) {p q : σ} (h : (p, q) ∈ relation M) :
    AgreeFrom M p q := by
  intro word
  induction word generalizing p q with
  | nil => exact (stable_outputs M h).1
  | cons a word ih => exact ih ((stable_outputs M h).2 a)

theorem mem_relation_iff (M : Machine α σ) (p q : σ) :
    (p, q) ∈ relation M ↔ AgreeFrom M p q :=
  ⟨relation_sound M, (result M).complete p q⟩

def classOf (M : Machine α σ) (p : σ) : Finset σ :=
  Finset.univ.filter (fun q => (p, q) ∈ relation M)

theorem mem_classOf (M : Machine α σ) (p q : σ) :
    q ∈ classOf M p ↔ AgreeFrom M p q := by
  simp [classOf, mem_relation_iff]

theorem classOf_nonempty (M : Machine α σ) (p : σ) : (classOf M p).Nonempty :=
  ⟨p, (mem_classOf M p p).mpr (agree_refl M p)⟩

theorem classOf_eq_of_agree (M : Machine α σ) {p q : σ} (h : AgreeFrom M p q) :
    classOf M p = classOf M q := by
  ext r
  rw [mem_classOf, mem_classOf]
  exact ⟨fun hp => agree_trans M (agree_symm M h) hp,
    fun hq => agree_trans M h hq⟩

end Finite

section Quotient
variable [Fintype α] [Fintype σ] [LinearOrder σ]

def representative (M : Machine α σ) (S : Finset σ) : σ :=
  if h : S.Nonempty then S.min' h else M.start

omit [Fintype α] [Fintype σ] in
theorem representative_mem (M : Machine α σ) (S : Finset σ) (h : S.Nonempty) :
    representative M S ∈ S := by
  simp only [representative, h, ↓reduceDIte]
  exact Finset.min'_mem S h

theorem representative_agrees (M : Machine α σ) (p : σ) :
    AgreeFrom M p (representative M (classOf M p)) :=
  (mem_classOf M p _).mp (representative_mem M _ (classOf_nonempty M p))

def quotient (M : Machine α σ) : Machine α (Finset σ) where
  start := classOf M M.start
  step S a := classOf M (M.step (representative M S) a)
  accept S := M.accept (representative M S)

theorem quotient_runFrom (M : Machine α σ) (p : σ) (word : List α) :
    (quotient M).runFrom (classOf M p) word = classOf M (M.runFrom p word) := by
  induction word generalizing p with
  | nil => rfl
  | cons a word ih =>
      have hs : classOf M (M.step (representative M (classOf M p)) a) =
          classOf M (M.step p a) :=
        classOf_eq_of_agree M (agree_step M (agree_symm M (representative_agrees M p)) a)
      change (quotient M).runFrom
        (classOf M (M.step (representative M (classOf M p)) a)) word = _
      rw [hs, ih]
      rfl

theorem quotient_accepts (M : Machine α σ) (word : List α) :
    (quotient M).accepts word = M.accepts word := by
  change M.accept (representative M ((quotient M).runFrom (classOf M M.start) word)) = _
  rw [quotient_runFrom]
  exact ((representative_agrees M (M.runFrom M.start word)) []).symm

end Quotient
end RegexRel.Moore

namespace RegexRel.Machine

universe u v w
variable {α : Type u} {σ : Type v} {τ : Type w}

/-- A concrete state map preserves the observable behavior. Bijection is not
needed for soundness; canonical DFA isomorphisms are a special case. -/
structure Hom (A : Machine α σ) (B : Machine α τ) where
  map : σ → τ
  start : map A.start = B.start
  step : ∀ q a, map (A.step q a) = B.step (map q) a
  accept : ∀ q, A.accept q = B.accept (map q)

theorem Hom.runFrom {A : Machine α σ} {B : Machine α τ} (h : Hom A B)
    (q : σ) (word : List α) : h.map (A.runFrom q word) = B.runFrom (h.map q) word := by
  induction word generalizing q with
  | nil => rfl
  | cons a word ih =>
      change h.map (A.runFrom (A.step q a) word) = B.runFrom (B.step (h.map q) a) word
      rw [ih, h.step]

theorem Hom.accepts {A : Machine α σ} {B : Machine α τ} (h : Hom A B)
    (word : List α) : A.accepts word = B.accepts word := by
  change A.accept (A.runFrom A.start word) = B.accept (B.runFrom B.start word)
  rw [h.accept, h.runFrom, h.start]

end RegexRel.Machine
