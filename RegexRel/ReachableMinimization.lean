module

public import RegexRel.RustMooreRefinement

@[expose] public section

namespace RegexRel.ReachableMinimization

open RustMooreRefinement (CompleteColumns AcceptanceClasses KeepsAgreement round numericQuotient)

variable {Alphabet State : Type} {n : Nat}

def Reachable (M : Machine Alphabet State) (state : State) : Prop :=
  ∃ word, M.run word = state

noncomputable def reachableStates [Fintype State] (M : Machine Alphabet State) : Finset State := by
  classical
  exact Finset.univ.filter fun state => Reachable M state

theorem mem_reachableStates [Fintype State] (M : Machine Alphabet State) (q : State) :
    q ∈ reachableStates M ↔ Reachable M q := by
  classical
  simp [reachableStates]

noncomputable def reachableClasses (M : Machine Alphabet (Fin n)) (classes : Fin n → Nat) :
    Finset Nat := (reachableStates M).image classes

theorem mem_reachableClasses (M : Machine Alphabet (Fin n)) (classes : Fin n → Nat) (id : Nat) :
    id ∈ reachableClasses M classes ↔ ∃ w, classes (M.run w) = id := by
  simp only [reachableClasses,Finset.mem_image,mem_reachableStates,Reachable]
  exact ⟨fun ⟨q,⟨word,reaches⟩,label⟩ => ⟨word,reaches ▸ label⟩,
    fun ⟨word,equal⟩ => ⟨M.run word,⟨word,rfl⟩,equal⟩⟩

theorem quotient_reachability (M : Machine Alphabet (Fin n)) (reps : List Alphabet) (p : Fin n → Nat)
    (columns : CompleteColumns M reps) (outputs : AcceptanceClasses M p)
    (fixed : round M reps p = p) (id : Nat) :
    id ∈ reachableClasses M p ↔ Reachable (numericQuotient M p) id := by
  let hom := RustMooreRefinement.quotientHom M reps p columns outputs fixed
  have run (word : List Alphabet) : p (M.run word) = (numericQuotient M p).run word := by
    have reached := hom.runFrom M.start word
    have exactMap : hom.map = p := rfl
    rw [hom.start,exactMap] at reached
    simpa only [Machine.run] using reached
  rw [mem_reachableClasses,Reachable]
  simp only [run]

private theorem accepts_append (M : Machine Alphabet State) (first rest : List Alphabet) :
    M.accepts (first ++ rest) = M.accept (M.runFrom (M.run first) rest) :=
  congrArg M.accept (Machine.runFrom_append M M.start first rest)

theorem equal_reached_state_implies_agreement (M : Machine Alphabet (Fin n)) (B : Machine Alphabet State)
    (language : ∀ word, B.accepts word = M.accepts word)
    (u v : List Alphabet) (same : B.run u = B.run v) :
    Moore.AgreeFrom M (M.run u) (M.run v) := by
  intro rest
  rw [← accepts_append M u rest,← accepts_append M v rest,
    ← language (u ++ rest),← language (v ++ rest),accepts_append,accepts_append,same]

noncomputable def classFromState (M : Machine Alphabet (Fin n)) (p : Fin n → Nat)
    (B : Machine Alphabet State) (b : State) : Nat := by
  classical
  exact if h : Reachable B b then p (M.run (Classical.choose h)) else 0

theorem class_from_state_exact (M : Machine Alphabet (Fin n)) (p : Fin n → Nat)
    (B : Machine Alphabet State) (language : ∀ word, B.accepts word = M.accepts word)
    (complete : KeepsAgreement M p) (w : List Alphabet) :
    classFromState M p B (B.run w) = p (M.run w) := by
  let reachable : Reachable B (B.run w) := ⟨w,rfl⟩
  rw [classFromState,dite_eq_left reachable]
  exact complete _ _ (equal_reached_state_implies_agreement M B language
    (Classical.choose reachable) w (Classical.choose_spec reachable))

theorem class_map_image [Fintype State] (M : Machine Alphabet (Fin n)) (p : Fin n → Nat)
    (B : Machine Alphabet State) (language : ∀ word, B.accepts word = M.accepts word)
    (complete : KeepsAgreement M p) :
    (reachableStates B).image (classFromState M p B) = reachableClasses M p := by
  ext id
  rw [Finset.mem_image,mem_reachableClasses]
  constructor
  · rintro ⟨b,hb,output⟩
    obtain ⟨word,rfl⟩ := (mem_reachableStates B b).mp hb
    exact ⟨word,(class_from_state_exact M p B language complete word).symm.trans output⟩
  · rintro ⟨word,output⟩
    exact ⟨B.run word,(mem_reachableStates B _).mpr ⟨word,rfl⟩,
      (class_from_state_exact M p B language complete word).trans output⟩

theorem quotient_cardinality_minimal [Fintype State]
    (M : Machine Alphabet (Fin n)) (reps : List Alphabet) (p : Fin n → Nat)
    (columns : CompleteColumns M reps) (outputs : AcceptanceClasses M p)
    (complete : KeepsAgreement M p) (fixed : round M reps p = p)
    (B : Machine Alphabet State) (language : ∀ word, B.accepts word = M.accepts word) :
    (∀ q, q ∈ reachableClasses M p ↔ Reachable (numericQuotient M p) q) ∧
    (reachableClasses M p).card ≤ (reachableStates B).card ∧
    ∀ word, (numericQuotient M p).accepts word = M.accepts word := by
  refine ⟨quotient_reachability M reps p columns outputs fixed,?_,
    RustMooreRefinement.quotient_preserves_language M reps p columns outputs fixed⟩
  rw [← class_map_image M p B language complete]
  exact Finset.card_image_le

theorem unreachable_class_absent (M : Machine Alphabet (Fin n)) (p : Fin n → Nat) (id : Nat)
    (unreachable : ∀ q, p q = id → ¬ Reachable M q) : id ∉ reachableClasses M p := by
  intro included
  obtain ⟨word,reaches⟩ := (mem_reachableClasses M p id).mp included
  exact unreachable (M.run word) reaches ⟨word,rfl⟩

namespace Controls

def reservedExample : Machine Bool (Fin 2) where
  start := 1
  step state _ := state
  accept state := decide (state = 1)

def classId : Fin 2 → Nat := Fin.val

theorem reaches_only_start (word : List Bool) (state : Fin 2) :
    reservedExample.runFrom state word = state := by
  induction word with
  | nil => rfl
  | cons head tail ih => exact ih

theorem singleton_reachable_with_reserved_zero :
    reachableClasses reservedExample classId = {1} := by
  ext id
  rw [mem_reachableClasses,Finset.mem_singleton]
  constructor
  · rintro ⟨word,equal⟩
    change classId (reservedExample.runFrom 1 word) = id at equal
    rw [reaches_only_start] at equal
    exact equal.symm
  · rintro rfl
    exact ⟨[],rfl⟩

theorem reserved_zero_unreachable : 0 ∉ reachableClasses reservedExample classId := by
  simp [singleton_reachable_with_reserved_zero]

end Controls

end RegexRel.ReachableMinimization
