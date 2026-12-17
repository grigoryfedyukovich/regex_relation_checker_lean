module

public import RegexRel.HKC
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace RegexRel.HKCClosureComplete

open HKC

variable {σ : Type} [DecidableEq σ]

def Stable (rel : Relation σ) (s : Finset σ) : Prop :=
  ∀ p ∈ rel, (p.1 ⊆ s → p.2 ⊆ s) ∧ (p.2 ⊆ s → p.1 ⊆ s)

theorem add_extensive (need extra s : Finset σ) : s ⊆ addIfCovered need extra s := by
  unfold addIfCovered
  split
  · exact Finset.subset_union_left
  · exact Finset.Subset.refl _

theorem add_mono (need extra : Finset σ) {s t : Finset σ} (le : s ⊆ t) :
    addIfCovered need extra s ⊆ addIfCovered need extra t := by
  by_cases hit : need ⊆ s
  · rw [addIfCovered,ite_eq_left hit,addIfCovered,ite_eq_left (hit.trans le)]
    exact Finset.union_subset_union le (Finset.Subset.refl _)
  · rw [addIfCovered,ite_eq_right hit]
    exact le.trans (add_extensive _ _ _)

theorem add_fixed (need extra s : Finset σ) :
    addIfCovered need extra s = s ↔ (need ⊆ s → extra ⊆ s) := by
  unfold addIfCovered
  by_cases hit : need ⊆ s
  · rw [ite_eq_left hit]
    exact ⟨fun h _ => h ▸ Finset.subset_union_right,
      fun entail => Finset.Subset.antisymm (Finset.union_subset (Finset.Subset.refl _) (entail hit))
        Finset.subset_union_left⟩
  · rw [ite_eq_right hit]
    exact ⟨fun _ h => False.elim (hit h),fun _ => rfl⟩

theorem pass_extensive (rel : Relation σ) (s : Finset σ) : s ⊆ closePass rel s := by
  induction rel generalizing s with
  | nil => exact Finset.Subset.refl _
  | cons p ps ih =>
    exact (add_extensive p.1 p.2 s).trans ((add_extensive p.2 p.1 _).trans (ih _))

theorem pass_mono (rel : Relation σ) {s t : Finset σ} (le : s ⊆ t) :
    closePass rel s ⊆ closePass rel t := by
  induction rel generalizing s t with
  | nil => exact le
  | cons p ps ih => exact ih (add_mono p.2 p.1 (add_mono p.1 p.2 le))

theorem pass_fixed (rel : Relation σ) (s : Finset σ) : closePass rel s = s ↔ Stable rel s := by
  induction rel generalizing s with
  | nil => simp [Stable,closePass]
  | cons p ps ih =>
    let a := addIfCovered p.1 p.2 s
    let b := addIfCovered p.2 p.1 a
    change closePass ps b = s ↔ _
    constructor
    · intro fixed
      have sa := add_extensive p.1 p.2 s
      have ab := add_extensive p.2 p.1 a
      have bs : b ⊆ s := fixed ▸ pass_extensive ps b
      have aEq := Finset.Subset.antisymm (ab.trans bs) sa
      have bEq := Finset.Subset.antisymm bs (sa.trans ab)
      have second : addIfCovered p.2 p.1 s = s := by simpa only [b,aEq] using bEq
      have rest : Stable ps s := (ih s).mp (by simpa only [bEq] using fixed)
      intro q h
      rcases List.mem_cons.mp h with rfl | there
      · exact ⟨(add_fixed _ _ _).mp aEq,(add_fixed _ _ _).mp second⟩
      · exact rest _ there
    · intro stable
      obtain ⟨first,second⟩ := stable p List.mem_cons_self
      have aEq : a = s := (add_fixed _ _ _).mpr first
      have bEq : b = s := by
        change addIfCovered p.2 p.1 a = s
        rw [aEq]
        exact (add_fixed _ _ _).mpr second
      rw [bEq]
      exact (ih s).mpr (fun q h => stable q (List.mem_cons_of_mem _ h))

theorem closure_extensive (fuel : Nat) (rel : Relation σ) (s : Finset σ) :
    s ⊆ closure fuel rel s := by
  induction fuel generalizing s with
  | zero => exact Finset.Subset.refl _
  | succ n ih => exact (pass_extensive rel s).trans (ih _)

theorem closure_mono (fuel : Nat) (rel : Relation σ) {s t : Finset σ} (le : s ⊆ t) :
    closure fuel rel s ⊆ closure fuel rel t := by
  induction fuel generalizing s t with
  | zero => exact le
  | succ n ih => exact ih (pass_mono rel le)

theorem closure_fixed (fuel : Nat) (rel : Relation σ) (s : Finset σ)
    (stable : Stable rel s) : closure fuel rel s = s := by
  induction fuel with
  | zero => rfl
  | succ n ih => rw [closure,(pass_fixed rel s).mpr stable,ih]

theorem closure_least (fuel : Nat) (rel : Relation σ) {s t : Finset σ}
    (le : s ⊆ t) (stable : Stable rel t) : closure fuel rel s ⊆ t :=
  (closure_fixed fuel rel t stable) ▸ closure_mono fuel rel le

theorem closure_stable [Fintype σ] (fuel : Nat) (rel : Relation σ) (s : Finset σ)
    (enough : Fintype.card σ ≤ s.card + fuel) : Stable rel (closure fuel rel s) := by
  induction fuel generalizing s with
  | zero =>
    apply (pass_fixed rel s).mp
    have ext := pass_extensive rel s
    by_contra unequal
    have more := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ext,Ne.symm unequal⟩)
    have bound := Finset.card_le_univ (closePass rel s)
    omega
  | succ n ih =>
    by_cases fixed : closePass rel s = s
    · have stable := (pass_fixed rel s).mp fixed
      rw [closure_fixed (n+1) rel s stable]
      exact stable
    · have more := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨pass_extensive rel s,Ne.symm fixed⟩)
      exact ih _ (by omega)

theorem closure_idempotent [Fintype σ] (fuel : Nat) (rel : Relation σ) (s : Finset σ)
    (enough : Fintype.card σ ≤ s.card + fuel) :
    closure fuel rel (closure fuel rel s) = closure fuel rel s :=
  closure_fixed fuel rel _ (closure_stable fuel rel s enough)

/-- The least equivalence relation containing the equations and preserved
by joining the same set on either side. -/
inductive Generated (rel : Relation σ) : Finset σ → Finset σ → Prop where
  | equation (p : Pair σ) (member : p ∈ rel) : Generated rel p.1 p.2
  | refl (s : Finset σ) : Generated rel s s
  | symm {s t} : Generated rel s t → Generated rel t s
  | trans {s t u} : Generated rel s t → Generated rel t u → Generated rel s u
  | join {s t} (u : Finset σ) : Generated rel s t → Generated rel (s ∪ u) (t ∪ u)

theorem generated_least (rel : Relation σ) (R : Finset σ → Finset σ → Prop)
    (equations : ∀ p ∈ rel, R p.1 p.2) (equiv : Equivalence R)
    (join : ∀ {s t}, R s t → ∀ u, R (s ∪ u) (t ∪ u))
    {s t : Finset σ} (derived : Generated rel s t) : R s t := by
  induction derived with
  | equation p hp => exact equations p hp
  | refl s => exact equiv.refl s
  | symm _ ih => exact equiv.symm ih
  | trans _ _ ih₁ ih₂ => exact equiv.trans ih₁ ih₂
  | join u _ ih => exact join ih u

theorem generated_stable (rel : Relation σ) {s t : Finset σ}
    (derived : Generated rel s t) (target : Finset σ) (stable : Stable rel target) :
    s ⊆ target ↔ t ⊆ target := by
  induction derived with
  | equation p hp => exact ⟨(stable p hp).1,(stable p hp).2⟩
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ one two => exact one.trans two
  | join u _ ih => simp only [Finset.union_subset_iff,ih]

theorem generated_add (rel : Relation σ) {need extra : Finset σ}
    (generated : Generated rel need extra) (s : Finset σ) :
    Generated rel s (addIfCovered need extra s) := by
  unfold addIfCovered
  by_cases ready : need ⊆ s
  · rw [ite_eq_left ready]
    have unit : need ∪ s = s := Finset.union_eq_right.mpr ready
    simpa only [unit,Finset.union_comm extra s] using Generated.join s generated
  · rw [ite_eq_right ready]
    exact Generated.refl _

theorem generated_pass (rel equations : Relation σ)
    (known : ∀ p ∈ rel, Generated equations p.1 p.2) (s : Finset σ) :
    Generated equations s (closePass rel s) := by
  induction rel generalizing s with
  | nil => exact Generated.refl _
  | cons p ps ih =>
    have equation := known p List.mem_cons_self
    exact (generated_add equations equation s).trans
      ((generated_add equations equation.symm _).trans
        (ih (fun q h => known q (List.mem_cons_of_mem _ h)) _))

theorem generated_closure (fuel : Nat) (rel : Relation σ) (s : Finset σ) :
    Generated rel s (closure fuel rel s) := by
  induction fuel generalizing s with
  | zero => exact Generated.refl _
  | succ n ih => exact (generated_pass rel rel Generated.equation s).trans (ih _)

theorem closure_iff_generated_congruence [Fintype σ] (fuel : Nat) (rel : Relation σ)
    (s t : Finset σ) (leftFuel : Fintype.card σ ≤ s.card + fuel)
    (rightFuel : Fintype.card σ ≤ t.card + fuel) :
    closure fuel rel s = closure fuel rel t ↔ Generated rel s t := by
  constructor
  · intro same
    exact (generated_closure fuel rel s).trans (same.symm ▸ (generated_closure fuel rel t).symm)
  · intro eq
    have leftStable := closure_stable fuel rel s leftFuel
    have rightStable := closure_stable fuel rel t rightFuel
    apply Finset.Subset.antisymm
    · apply closure_least fuel rel _ rightStable
      exact (generated_stable rel eq _ rightStable).mpr (closure_extensive fuel rel t)
    · apply closure_least fuel rel _ leftStable
      exact (generated_stable rel eq _ leftStable).mp (closure_extensive fuel rel s)

theorem congruent_iff_generated [Fintype σ] (rel : Relation σ) (s t : Finset σ)
    (fuel : Nat) (enough : Fintype.card σ ≤ fuel) :
    congruent fuel rel s t = true ↔ Generated rel s t := by
  rw [congruent,decide_eq_true_eq]
  exact closure_iff_generated_congruence fuel rel s t (by omega) (by omega)

theorem generated_mono {r r' : Relation σ} (subset : ∀ p ∈ r, p ∈ r')
    {s t : Finset σ} (h : Generated r s t) : Generated r' s t :=
  generated_least r (Generated r') (fun p hp => .equation p (subset p hp))
    ⟨Generated.refl,Generated.symm,Generated.trans⟩ (fun h u => h.join u) h

def sourceUpdate (need extra s : Finset σ) : Finset σ :=
  if need ⊆ s ∧ ¬ extra ⊆ s then s ∪ extra else s

theorem sourceUpdate_eq (need extra s : Finset σ) : sourceUpdate need extra s = addIfCovered need extra s := by
  by_cases req : need ⊆ s
  · by_cases already : extra ⊆ s
    · simp [sourceUpdate,addIfCovered,req,already,Finset.union_eq_left.mpr already]
    · simp [sourceUpdate,addIfCovered,req,already]
  · simp [sourceUpdate,addIfCovered,req]

def sourcePass : Relation σ → Finset σ → Finset σ
  | [], states => states
  | p :: rest, states =>
      sourcePass rest (sourceUpdate p.2 p.1 (sourceUpdate p.1 p.2 states))

theorem sourcePass_eq (rel : Relation σ) (s : Finset σ) : sourcePass rel s = closePass rel s := by
  induction rel generalizing s with
  | nil => rfl
  | cons p rest ih => simp only [sourcePass,sourceUpdate_eq,closePass,ih]

theorem pass_strict (rel : Relation σ) (s : Finset σ) (changed : closePass rel s ≠ s) :
    s.card < (closePass rel s).card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨pass_extensive rel s,Ne.symm changed⟩)

/-- The source stops after the first pass that adds no bit. Every other
pass strictly increases the finite bitset cardinality. -/
def sourceClosure [Fintype σ] (rel : Relation σ) (s : Finset σ) : Finset σ :=
  let next := sourcePass rel s
  if next = s then s else sourceClosure rel next
termination_by Fintype.card σ - s.card
decreasing_by
  have h := pass_strict rel s (by simpa only [sourcePass_eq,next] using ‹next ≠ s›)
  have bound := Finset.card_le_univ (sourcePass rel s)
  rw [sourcePass_eq] at bound
  simp only [sourcePass_eq]
  omega

theorem sourceClosure_eq [Fintype σ] (rel : Relation σ) (s : Finset σ) (fuel : Nat)
    (enough : Fintype.card σ ≤ s.card + fuel) :
    sourceClosure rel s = closure fuel rel s := by
  induction fuel generalizing s with
  | zero =>
    have stable := closure_stable 0 rel s enough
    have fixed := (pass_fixed rel s).mpr stable
    rw [sourceClosure,sourcePass_eq,ite_eq_left fixed,closure]
  | succ fuel ih =>
    by_cases fixed : closePass rel s = s
    · rw [sourceClosure,sourcePass_eq,ite_eq_left fixed,
        closure_fixed (fuel+1) rel s ((pass_fixed rel s).mp fixed)]
    · rw [sourceClosure,sourcePass_eq,ite_eq_right fixed,closure]
      have more := pass_strict rel s fixed
      exact ih _ (by omega)

theorem source_congruent_iff [Fintype σ] (rel : Relation σ) (s t : Finset σ) :
    sourceClosure rel s = sourceClosure rel t ↔ Generated rel s t := by
  rw [sourceClosure_eq rel s (Fintype.card σ) (by omega),
    sourceClosure_eq rel t (Fintype.card σ) (by omega)]
  exact closure_iff_generated_congruence _ rel s t (by omega) (by omega)

end RegexRel.HKCClosureComplete
