module

public import RegexRel.RustPreparedNfa
public import RegexRel.Antichain

@[expose] public section

namespace RegexRel.AntichainComplete

open Antichain

variable {α σ τ : Type} [Fintype α] [LinearOrder α] [Fintype σ] [LinearOrder σ]
  [Fintype τ] [DecidableEq τ]

abbrev Pair (σ τ : Type) := σ × Finset τ

def reached (A : FinNFA α σ) (B : FinNFA α τ) (p : Pair σ τ) : Prop :=
  ∃ w, p.1 ∈ A.toMachine.runFrom A.start w ∧ p.2 = B.toMachine.runFrom B.start w

def seedPairs (A : FinNFA α σ) (B : FinNFA α τ) : List (Pair σ τ) :=
  (A.start.sort (· ≤ ·)).map (fun q => (q,B.start))

def enqueue (A : FinNFA α σ) (B : FinNFA α τ) (p : Pair σ τ) : List (Pair σ τ) :=
  (Finset.univ.sort (· ≤ ·)).flatMap (fun c =>
    ((A.step p.1 c).sort (· ≤ ·)).map (fun q => (q,B.post p.2 c)))

omit [Fintype σ] [Fintype τ] in
theorem enqueue_exact (A : FinNFA α σ) (B : FinNFA α τ) (p q : Pair σ τ) :
    q ∈ enqueue A B p ↔ q ∈ successors A B p := by
  simp [enqueue,successors,List.mem_flatMap,List.mem_map,Finset.mem_biUnion,Finset.mem_image]

omit [Fintype τ] in
theorem enqueue_count (A : FinNFA α σ) (B : FinNFA α τ) (p : Pair σ τ) :
    (enqueue A B p).length ≤ Fintype.card α * Fintype.card σ := by
  let expand (c : α) := ((A.step p.1 c).sort (· ≤ ·)).map (fun q => (q,B.post p.2 c))
  have each (c : α) : (expand c).length ≤ Fintype.card σ := by
    simp only [expand,List.length_map,Finset.length_sort]
    exact Finset.card_le_univ _
  have bound (cs : List α) : (cs.flatMap expand).length ≤ cs.length * Fintype.card σ := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
        simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
        have ec := each c
        omega
  have final := bound ((Finset.univ : Finset α).sort (· ≤ ·))
  simpa only [Finset.length_sort,Finset.card_univ,enqueue,expand] using final

omit [Fintype α] [LinearOrder α] in
theorem right_after_append {T : Type} [DecidableEq T] (N : FinNFA α T) (s : Finset T)
    (w : List α) (c : α) :
    N.toMachine.runFrom s (w ++ [c]) = N.post (N.toMachine.runFrom s w) c := by
  induction w generalizing s with
  | nil => rfl
  | cons a as ih => exact ih (N.post s a)

omit [LinearOrder α] [Fintype σ] [Fintype τ] in
theorem reached_successor (A : FinNFA α σ) (B : FinNFA α τ) (p q : Pair σ τ)
    (h : reached A B p) (step : q ∈ successors A B p) : reached A B q := by
  obtain ⟨w,hw,right⟩ := h
  obtain ⟨a,_,ht⟩ := Finset.mem_biUnion.mp step
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
  refine ⟨w ++ [a],?_,?_⟩
  · rw [right_after_append]
    exact Finset.mem_biUnion.mpr ⟨p.1,hw,hu⟩
  · rw [right_after_append]
    exact congrArg (B.post · a) right

omit [Fintype α] [LinearOrder α] [Fintype σ] [Fintype τ] in
theorem reached_acceptance (A : FinNFA α σ) (B : FinNFA α τ) (p : Pair σ τ)
    (inclusion : ∀ w, A.toMachine.accepts w = true → B.toMachine.accepts w = true)
    (path : reached A B p) (accept : A.accept p.1 = true) : B.acceptSet p.2 = true := by
  obtain ⟨w,hw,right⟩ := path
  have one : A.toMachine.accepts w = true := by
    change A.acceptSet (A.toMachine.runFrom A.start w) = true
    exact decide_eq_true ⟨p.1,hw,accept⟩
  rw [right]
  exact inclusion w one

def coveredPairs (cert : Certificate σ τ) : Finset (Pair σ τ) :=
  Finset.univ.filter (fun p => Covered cert p.1 p.2)

theorem coveredPairs_mem (p : Pair σ τ) (cert : Certificate σ τ) :
    p ∈ coveredPairs cert ↔ Covered cert p.1 p.2 := by simp [coveredPairs]

theorem coveredPairs_grows (cert : Certificate σ τ) (p : Pair σ τ) :
    coveredPairs cert ⊆ coveredPairs (insertMinimal cert p.1 p.2) := by
  intro q h
  exact (coveredPairs_mem q _).mpr
    (insertion_preserves_coverage cert p.1 p.2 ((coveredPairs_mem q _).mp h))

theorem coveredPairs_strict (cert : Certificate σ τ) (p : Pair σ τ)
    (fresh : ¬ Covered cert p.1 p.2) :
    (coveredPairs cert).card < (coveredPairs (insertMinimal cert p.1 p.2)).card := by
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨coveredPairs_grows cert p,fun same =>
    fresh ((coveredPairs_mem p cert).mp (same.symm ▸ (coveredPairs_mem p _).mpr
      (inserted_covered cert p.1 p.2)))⟩

/-- Charge all queued work plus one full enqueue allowance for each
uncovered pair. Removing a dominated stored pair cannot increase this
allowance because it cannot remove that pair's coverage. -/
def remaining (todo : List (Pair σ τ)) (cert : Certificate σ τ) : Nat :=
  todo.length + (Fintype.card (Pair σ τ) - (coveredPairs cert).card) *
    (Fintype.card α * Fintype.card σ + 1)

omit [LinearOrder α] in
theorem remaining_skip (p : Pair σ τ) (todo : List (Pair σ τ)) (cert : Certificate σ τ) :
    remaining (α := α) todo cert < remaining (α := α) (p :: todo) cert := by
  simp only [remaining,List.length_cons]
  omega

theorem remaining_insert (A : FinNFA α σ) (B : FinNFA α τ) (p : Pair σ τ)
    (todo : List (Pair σ τ)) (cert : Certificate σ τ) (fresh : ¬ Covered cert p.1 p.2) :
    remaining (α := α) (todo ++ enqueue A B p) (insertMinimal cert p.1 p.2) <
      remaining (α := α) (p :: todo) cert := by
  have strict := coveredPairs_strict cert p fresh
  have bound := Finset.card_le_univ (coveredPairs (insertMinimal cert p.1 p.2))
  have budget := enqueue_count A B p
  have fewer :
      Fintype.card (Pair σ τ) - (coveredPairs (insertMinimal cert p.1 p.2)).card + 1 ≤
        Fintype.card (Pair σ τ) - (coveredPairs cert).card := by omega
  have scale := Nat.mul_le_mul_right (Fintype.card α * Fintype.card σ + 1) fewer
  rw [Nat.add_mul,Nat.one_mul] at scale
  simp only [remaining,List.length_append,List.length_cons]
  omega

def Pending (todo : List (Pair σ τ)) (cert : Certificate σ τ) (p : Pair σ τ) : Prop :=
  Covered cert p.1 p.2 ∨ p ∈ todo

structure Invariant (A : FinNFA α σ) (B : FinNFA α τ)
    (todo : List (Pair σ τ)) (cert : Certificate σ τ) : Prop where
  reachedTodo : ∀ p ∈ todo, reached A B p
  reachedCert : ∀ p ∈ cert, reached A B p
  initial : ∀ q ∈ A.start, Pending todo cert (q,B.start)
  obligations : ∀ p ∈ cert, ∀ q ∈ successors A B p, Pending todo cert q

omit [LinearOrder α] [Fintype σ] [Fintype τ] in
theorem start_invariant (A : FinNFA α σ) (B : FinNFA α τ) :
    Invariant A B (seedPairs A B) ∅ := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact ⟨[],(Finset.mem_sort _).mp hq,rfl⟩
  · intro p hp
    exact False.elim (Finset.notMem_empty _ hp)
  · intro q hq
    exact Or.inr (List.mem_map.mpr ⟨q,(Finset.mem_sort _).mpr hq,rfl⟩)
  · intro p hp
    exact False.elim (Finset.notMem_empty _ hp)

omit [LinearOrder α] [Fintype σ] [Fintype τ] in
theorem skip_invariant (A : FinNFA α σ) (B : FinNFA α τ) (todo : List (Pair σ τ))
    (cert : Certificate σ τ) (p : Pair σ τ) (h : Invariant A B (p :: todo) cert)
    (skip : Covered cert p.1 p.2) : Invariant A B todo cert := by
  have transfer (q) (need : Pending (p :: todo) cert q) : Pending todo cert q := by
    rcases need with cover | member
    · exact Or.inl cover
    · rcases List.mem_cons.mp member with rfl | later
      · exact Or.inl skip
      · exact Or.inr later
  exact ⟨fun q hq => h.reachedTodo q (List.mem_cons_of_mem _ hq),h.reachedCert,
    fun q hq => transfer _ (h.initial q hq),
    fun q hq t ht => transfer _ (h.obligations q hq t ht)⟩

omit [Fintype σ] [Fintype τ] in
theorem insert_invariant (A : FinNFA α σ) (B : FinNFA α τ) (todo : List (Pair σ τ))
    (cert : Certificate σ τ) (p : Pair σ τ) (h : Invariant A B (p :: todo) cert)
    (fresh : ¬ Covered cert p.1 p.2) :
    Invariant A B (todo ++ enqueue A B p) (insertMinimal cert p.1 p.2) := by
  let new := insertMinimal cert p.1 p.2
  have base := h.reachedTodo p List.mem_cons_self
  have transfer (q) (need : Pending (p :: todo) cert q) :
      Pending (todo ++ enqueue A B p) new q := by
    rcases need with cover | member
    · exact Or.inl (insertion_preserves_coverage cert _ _ cover)
    · rcases List.mem_cons.mp member with rfl | later
      · exact Or.inl (inserted_covered cert _ _)
      · exact Or.inr (List.mem_append_left _ later)
  have oldOrNew (q) (member : q ∈ new) : q = p ∨ q ∈ cert := by
    simp only [new,insertMinimal,ite_eq_right fresh,Finset.mem_insert,Finset.mem_filter] at member
    exact member.imp_right And.left
  refine ⟨?_,?_,fun q hq => transfer _ (h.initial q hq),?_⟩
  · intro q hq
    rcases List.mem_append.mp hq with earlier | more
    · exact h.reachedTodo q (List.mem_cons_of_mem _ earlier)
    · exact reached_successor A B p q base ((enqueue_exact A B p q).mp more)
  · intro q hq
    rcases oldOrNew q hq with rfl | old
    · exact base
    · exact h.reachedCert q old
  · intro q hq r hr
    rcases oldOrNew q hq with rfl | old
    · exact Or.inr (List.mem_append_right _ ((enqueue_exact A B _ r).mpr hr))
    · exact transfer _ (h.obligations q old r hr)

omit [LinearOrder α] [Fintype σ] [Fintype τ] in
theorem empty_valid (A : FinNFA α σ) (B : FinNFA α τ) (cert : Certificate σ τ)
    (h : Invariant A B [] cert)
    (inclusion : ∀ w, A.toMachine.accepts w = true → B.toMachine.accepts w = true) :
    Valid A B cert := by
  refine ⟨?_,?_⟩
  · intro q hq
    exact (h.initial q hq).elim id (fun h => by cases h)
  · intro p hp
    refine ⟨reached_acceptance A B p inclusion (h.reachedCert p hp),?_⟩
    intro c q hq
    have member : (q,B.post p.2 c) ∈ successors A B p :=
      Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,Finset.mem_image.mpr ⟨q,hq,rfl⟩⟩
    exact (h.obligations p hp _ member).elim id (fun h => by cases h)

theorem discover_valid (A : FinNFA α σ) (B : FinNFA α τ) (fuel : Nat)
    (todo : List (Pair σ τ)) (cert : Certificate σ τ)
    (h : Invariant A B todo cert)
    (inclusion : ∀ w, A.toMachine.accepts w = true → B.toMachine.accepts w = true)
    (enough : remaining (α := α) todo cert ≤ fuel) :
    Valid A B (discover A B fuel todo cert) := by
  induction fuel generalizing todo cert with
  | zero =>
      cases todo with
      | nil => exact empty_valid A B cert h inclusion
      | cons p todo =>
        unfold remaining at enough
        simp only [List.length_cons] at enough
        omega
  | succ fuel ih =>
      cases todo with
      | nil => exact empty_valid A B cert h inclusion
      | cons p todo =>
          unfold discover
          by_cases already : Covered cert p.1 p.2
          · rw [ite_eq_left already]
            exact ih todo cert (skip_invariant A B todo cert p h already)
              (Nat.le_of_lt_succ (remaining_skip (α := α) p todo cert |>.trans_le enough))
          · rw [ite_eq_right already]
            change Valid A B (discover A B fuel (todo ++ enqueue A B p)
              (insertMinimal cert p.1 p.2))
            exact ih _ _ (insert_invariant A B todo cert p h already)
              (Nat.le_of_lt_succ (remaining_insert A B p todo cert already |>.trans_le enough))

def sufficientFuel (A : FinNFA α σ) (B : FinNFA α τ) : Nat :=
  (seedPairs A B).length + (Fintype.card σ * 2 ^ Fintype.card τ) *
    (Fintype.card α * Fintype.card σ + 1)

theorem discover_complete_of_sufficient_fuel (A : FinNFA α σ) (B : FinNFA α τ)
    (inclusion : ∀ w, A.toMachine.accepts w = true → B.toMachine.accepts w = true)
    (fuel : Nat) (ready : sufficientFuel A B ≤ fuel) :
    verifyInclusion A B fuel = true := by
  have exactCard : Fintype.card (Pair σ τ) = Fintype.card σ * 2 ^ Fintype.card τ := by
    simp [Pair,Fintype.card_finset]
  have covered : coveredPairs (∅ : Certificate σ τ) = ∅ := by
    ext p
    simp [coveredPairs_mem,Covered]
  refine decide_eq_true (discover_valid A B fuel (seedPairs A B) ∅
    (start_invariant A B) inclusion ?_)
  simpa [remaining,covered,exactCard,sufficientFuel] using ready

end RegexRel.AntichainComplete
