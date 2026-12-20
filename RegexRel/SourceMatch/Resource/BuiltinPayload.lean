module

public import RegexRel.SourceMatch.Resource.BuiltinPrimitives
public import RegexRel.MatchRelE2Ideal
public import RegexRel.MatchRelD2MirDerivativeBudget

/-! Structural payload bounds for normalized residuals and for the
Antimirov plan allocator. Structural weights charge each occurrence and include endpoint values. Shared or
interned values may occupy fewer cells. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource

open RustResidualAlgebra (Reg)
open RustResidualMatch (Model)
open RustAntimirovSearch (NormalForm Plan Cursor compile compileMany formPlan nextForm)
open MatchRelE2 (attempted idealKeys)

/-- Includes the initial key and the first dead successor when present. -/
def keyMaximum (m : Model K) (measure : K → Nat) (start : K) (word : List Scalar) : Nat :=
  ((idealKeys m start word).map measure).foldr max 0

private theorem le_fold_max {xs : List Nat} {n : Nat} (h : n ∈ xs) :
    n ≤ xs.foldr max 0 := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | member
    · exact le_max_left ..
    · exact (ih member).trans (le_max_right ..)

theorem ideal_key_bound (m : Model K) (measure : K → Nat) (start : K) (word : List Scalar)
    {k : K} (used : k ∈ idealKeys m start word) :
    measure k ≤ keyMaximum m measure start word :=
  le_fold_max (List.mem_map.mpr ⟨k,used,rfl⟩)

noncomputable def derivativeKeyWeight (start : Reg) (word : List Scalar) : Nat :=
  keyMaximum RustResidualMatch.brzozowski sizeOf start word

noncomputable def partialKeyWeight (start : NormalForm) (word : List Scalar) : Nat :=
  keyMaximum RustResidualMatch.antimirov (fun f => sizeOf f.val) start word

def partialTerms (start : NormalForm) (word : List Scalar) : Nat :=
  keyMaximum RustResidualMatch.antimirov (fun f => f.val.length) start word

theorem derivative_key_bound (start : Reg) (word : List Scalar) {key : Reg}
    (used : key ∈ idealKeys RustResidualMatch.brzozowski start word) :
    sizeOf key ≤ derivativeKeyWeight start word :=
  ideal_key_bound _ _ _ _ used

theorem partial_key_bounds (start : NormalForm) (word : List Scalar) {key : NormalForm}
    (used : key ∈ idealKeys RustResidualMatch.antimirov start word) :
    sizeOf key.val ≤ partialKeyWeight start word ∧ key.val.length ≤ partialTerms start word :=
  ⟨ideal_key_bound RustResidualMatch.antimirov (fun f => sizeOf f.val) _ _ used,
    ideal_key_bound RustResidualMatch.antimirov (fun f => f.val.length) _ _ used⟩

mutual
  /-- Count DAG records before applying any sharing. A parent record is
  allocated only after its children have been allocated. -/
  def planRecords : Plan → Nat
    | .empty | .leaf _ => 1
    | .union p q => planRecords p + planRecords q + 1
    | .many ps => planListRecords ps + 1
    | .thenAll p _ => planRecords p + 1
  termination_by p => sizeOf p
  decreasing_by all_goals simp_wf <;> omega

  def planListRecords : List Plan → Nat
    | [] => 0
    | p :: ps => planRecords p + planListRecords ps
  termination_by ps => sizeOf ps
  decreasing_by all_goals simp_wf <;> omega
end

theorem plan_allocations (p : Plan) (s : Cursor) :
    (compile p s).after.next = s.next + planRecords p := by
  revert s
  induction p using Plan.rec
    (motive_2 := fun ps => ∀ s, (compileMany ps s).after.next = s.next + planListRecords ps) with
  | empty => intro s; rw [compile, planRecords]; rfl
  | leaf r => intro s; rw [compile, planRecords]; rfl
  | union a b ia ib =>
    intro s
    simp only [compile, planRecords, RustAntimirovSearch.Build.transfer,
      RustAntimirovSearch.finish, RustAntimirovSearch.allocate, ib, ia]
    omega
  | many ps ih =>
    intro s
    simp only [compile, planRecords, RustAntimirovSearch.Build.transfer,
      RustAntimirovSearch.finish, RustAntimirovSearch.allocate, ih]
    omega
  | thenAll p t ih =>
    intro s
    simp only [compile, planRecords, RustAntimirovSearch.Build.transfer,
      RustAntimirovSearch.finish, RustAntimirovSearch.allocate, ih]
    omega
  | nil => simp [compileMany, planListRecords]
  | cons p ps ih tail =>
    simp only [compileMany, planListRecords, tail, ih]
    omega

theorem form_allocations (form : NormalForm) (scalar : Scalar) :
    (compile (formPlan scalar form) RustAntimirovSearch.emptyCursor).after.next =
      planRecords (formPlan scalar form) :=
  by simpa [RustAntimirovSearch.emptyCursor] using
    (plan_allocations (formPlan scalar form) RustAntimirovSearch.emptyCursor)

theorem canonical_does_not_expand (parts : List Reg) :
    (RustLinearForm.canonical parts).length ≤ parts.length := by
  have nodup := (RustLinearForm.canonical_form parts).1
  have subset : (RustLinearForm.canonical parts).toFinset ⊆ parts.toFinset := by
    intro r hr
    exact List.mem_toFinset.mpr
      ((RustLinearForm.mem_canonical r parts).mp (List.mem_toFinset.mp hr)).1
  rw [← List.toFinset_card_of_nodup nodup]
  exact (Finset.card_le_card subset).trans (List.toFinset_card_le _)

theorem partial_normalization_rows (form : NormalForm) (c : Scalar) :
    (nextForm c form).val.Nodup ∧
    (nextForm c form).val.length ≤ (form.val.flatMap (RustLinearForm.rawPartial c)).length := by
  change (RustAntimirovSearch.lazyVector c form).Nodup ∧
    (RustAntimirovSearch.lazyVector c form).length ≤ _
  rw [RustAntimirovSearch.lazyVector_eq]
  exact ⟨(RustLinearForm.canonical_form _).1, canonical_does_not_expand _⟩

end RegexRel.SourceMatch.Resource
