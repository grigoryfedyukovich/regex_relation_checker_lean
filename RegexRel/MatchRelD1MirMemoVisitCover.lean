module

public import RegexRel.MatchRelD1MirMemoSharingBudget

@[expose] public section
namespace RegexRel.MatchRelD1MirCallKeyBudget

open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalForm)
open MatchRelD2MirDerivative (callKeys normal_call_smaller)

inductive MayVisit : Reg → Reg → Prop where
  | root (key : Reg) : MayVisit key key
  | child {key sub leaf : Reg} : sub ∈ callKeys key → MayVisit sub leaf → MayVisit key leaf

def Covers (roots : List Reg) (keys : Finset Reg) : Prop :=
  ∀ root ∈ roots, ∀ q, MayVisit root q → q ∈ keys

theorem cover_many (roots : List Reg)
    (one : ∀ root ∈ roots, ∃ keys : Finset Reg, keys.card ≤ sizeOf root ∧
      ∀ query, MayVisit root query → query ∈ keys) :
    ∃ keys : Finset Reg, keys.card ≤ measure roots ∧ Covers roots keys := by
  induction roots with
  | nil => exact ⟨∅,le_rfl,by simp [Covers]⟩
  | cons root rest ih =>
    obtain ⟨here,hereSize,hereVisits⟩ := one root List.mem_cons_self
    obtain ⟨later,laterSize,laterVisits⟩ := ih (fun child present => one child (List.mem_cons_of_mem _ present))
    refine ⟨here ∪ later,?_,?_⟩
    · rw [measure_cons]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add hereSize laterSize)
    · intro child present query visited
      rcases List.mem_cons.mp present with rfl | inRest
      · exact Finset.mem_union_left _ (hereVisits query visited)
      · exact Finset.mem_union_right _ (laterVisits child inRest query visited)

/-- Cover the reachable private call keys by a finite set. The union
counts a structural key once even if several branches can invoke it. -/
theorem cover_normal_key (root : Reg) (normal : root.Normal) :
    ∃ keys : Finset Reg, keys.card ≤ sizeOf root ∧ ∀ query, MayVisit root query → query ∈ keys := by
  have sub (child : Reg) (member : child ∈ callKeys root) :=
    cover_normal_key child (normal_call_smaller normal member).1
  obtain ⟨keys,size,covered⟩ := cover_many (callKeys root) sub
  refine ⟨insert root keys,?_,?_⟩
  · have parent := additive_call_measure root normal
    have add := Finset.card_insert_le root keys
    omega
  · intro q visited
    cases visited with
    | root => exact Finset.mem_insert_self ..
    | child member later => exact Finset.mem_insert_of_mem (covered _ member _ later)
termination_by sizeOf root
decreasing_by exact (normal_call_smaller normal member).2

theorem cover_normal_form (form : NormalForm) :
    ∃ keys : Finset Reg, keys.card ≤ measure form.val ∧ Covers form.val keys :=
  cover_many form.val (fun root member => cover_normal_key root (form.property root member))

theorem derivative_distinct_visits_bound (root : Reg) (normal : root.Normal) (seen : Finset Reg)
    (observed : ∀ query ∈ seen, MayVisit root query) : seen.card ≤ sizeOf root := by
  obtain ⟨known,bound,cover⟩ := cover_normal_key root normal
  exact (Finset.card_le_card (fun query present => cover query (observed query present))).trans bound

theorem partial_distinct_visits_bound (form : NormalForm) (seen : Finset Reg)
    (observed : ∀ query ∈ seen, ∃ root ∈ form.val, MayVisit root query) :
    seen.card ≤ measure form.val := by
  obtain ⟨known,bound,cover⟩ := cover_normal_form form
  refine (Finset.card_le_card ?_).trans bound
  intro query present
  obtain ⟨root,member,reached⟩ := observed query present
  exact cover root member query reached

end RegexRel.MatchRelD1MirCallKeyBudget
