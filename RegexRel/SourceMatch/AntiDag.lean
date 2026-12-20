module

public import RegexRel.SourceMatch.AntiFrontier

/-!
# Shared partial derivatives and flattening

Treat allocation identity separately from the residual paired with it.
The memo invariant allows arbitrary hash collisions. Equality of vectors
after normalization is structural, so it also preserves interning costs.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Anti

open MatchRelD3MirDag (Address Present install capturedWalk visit captured_visit
  present_install install_already flattenWithThen)
open MatchRelD3MirRawConstruct (checkedMemo rawRecursiveCalls raw_recursive_frame_exact
  runRaw computeRaw flatten_construct_terms plan_terms_normal capturedRaw many captured_many_terms)
open MatchRelD3MirPartial (Valid meaning pinnedControl)
open MatchRelD1MirCallKeyBudget (checked_partial_budget measure recursive_partial_budget
  additive_call_measure shared_partial_no_second_write solved_partial_has_row)
open MatchRelD2MirDerivative (callKeys normal_call_smaller residualSize residualSize_exact)
open MatchRelD3MemoWalk (TermKey FormMemo)
open RustAntimirovSearch (NormalForm NormalReg Plan render_terms next_correct lazyVector_eq)
open RustResidualAlgebra (Reg)
open RustResidualMatch (antimirov)
open RustLinearForm (canonical rawPartial Canonical)
open RustPartialDag (render_canonical render_mem)

abbrev Visits := MatchRelD3MirDag.State

theorem visit_fresh (s : Visits) (ptr : Address) (tail : Reg) :
    (visit capturedWalk ptr tail s).1 = true ↔ ¬Present s ptr tail := by
  simp only [captured_visit,decide_eq_true_eq]

theorem visit_again (s : Visits) (ptr : Address) (tail : Reg) :
    let first := (visit capturedWalk ptr tail s).2
    visit capturedWalk ptr tail first = (false,first) := by
  dsimp only
  have old : Present (install ptr tail s) ptr tail := (present_install _ _ _ _ _).mpr
    (Or.inl ⟨rfl,rfl⟩)
  simp only [captured_visit,install_already _ _ _ old,old,not_true_eq_false,decide_false]

theorem visit_distinct (s : Visits) (p q : Address) (u v : Reg)
    (fresh : ¬Present s q v) :
    (visit capturedWalk q v (visit capturedWalk p u s).2).1 = true ↔ q ≠ p ∨ v ≠ u := by
  rw [visit_fresh,captured_visit]
  simp only [present_install,fresh,or_false,not_and_or]

theorem shared_tail (s : Visits) (p : Address) (u v : Reg)
    (fresh : ¬Present s p v) (different : v ≠ u) :
    (visit capturedWalk p v (visit capturedWalk p u s).2).1 = true :=
  (visit_distinct s p p u v fresh).mpr (.inr different)

theorem separate_vectors (s : Visits) (n : Nat) (u : Reg)
    (fresh : ¬Present s (.group n) u) :
    (visit capturedWalk (.group n) u (visit capturedWalk (.node n) u s).2).1 = true :=
  (visit_distinct s _ _ _ _ fresh).mpr (.inl (by intro h; cases h))

theorem survivors (plan : Plan) :
    Canonical (flattenWithThen plan) ∧
    (∀ r, r ∈ flattenWithThen plan ↔ r ∈ plan.terms) ∧
    (∀ r ∈ flattenWithThen plan, r.Normal) := by
  rw [flatten_construct_terms]
  exact ⟨render_canonical _ (plan_terms_normal plan).1,render_mem _,
    fun r hr => (plan_terms_normal plan).2 r ((render_mem _ _).mp hr)⟩

theorem flatten_identity (p q : Plan) :
    flattenWithThen p = flattenWithThen q ↔ p.terms = q.terms := by
  constructor
  · intro eq
    ext r
    rw [← (survivors p).2.1, ← (survivors q).2.1, eq]
  · intro same
    rw [flatten_construct_terms,flatten_construct_terms,same]

theorem union_same (p : Plan) :
    flattenWithThen (many capturedRaw [p,p]) = flattenWithThen p := by
  rw [flatten_identity,captured_many_terms]
  simp [Plan.terms,RustPartialDag.unionResults]

theorem recursive_decrease (key : NormalReg) (child : Reg) (selected : child ∈ callKeys key.val) :
    child.Normal ∧ residualSize child < residualSize key.val ∧
      1 + measure (callKeys key.val) ≤ sizeOf key.val := by
  obtain ⟨normal,small⟩ := normal_call_smaller key.property selected
  exact ⟨normal,by simpa only [residualSize_exact] using small,additive_call_measure _ key.property⟩

def partialCall (hash : TermKey → UInt64) (memo : FormMemo) (key : NormalReg) (c : Scalar) :=
  (rawRecursiveCalls hash).call memo key c

theorem hit_plan (hash : TermKey → UInt64) (memo : FormMemo) (key : NormalReg)
    (c : Scalar) (plan : Plan) (hit : RustResidualCache.lookup hash (key,c) memo = some plan) :
    partialCall hash memo key c = (plan,memo) := by
  rw [partialCall,raw_recursive_frame_exact,runRaw,hit]

theorem miss_plan (hash : TermKey → UInt64) (memo : FormMemo) (key : NormalReg)
    (c : Scalar) (miss : RustResidualCache.lookup hash (key,c) memo = none) :
    let computed := computeRaw pinnedControl (rawRecursiveCalls hash) memo key c
    partialCall hash memo key c =
      (computed.1, ⟨hash (key,c),(key,c),computed.1⟩ :: computed.2) := by
  rw [partialCall,raw_recursive_frame_exact,runRaw,miss]

theorem collision_skip (hash : TermKey → UInt64) (memo : FormMemo) (a b : TermKey)
    (plan : Plan) (different : a ≠ b) :
    RustResidualCache.lookup hash b (⟨hash a,a,plan⟩ :: memo) =
      RustResidualCache.lookup hash b memo := by
  simp [RustResidualCache.lookup,different]

theorem partial_exact (hash : TermKey → UInt64) (memo : FormMemo) (key : NormalReg)
    (c : Scalar) (ok : Valid hash memo) :
    let out := partialCall hash memo key c
    flattenWithThen out.1 = canonical (rawPartial c key.val) ∧ Valid hash out.2 ∧
      RustResidualCache.lookup hash (key,c) out.2 = some out.1 ∧
      partialCall hash out.2 key c = out ∧ out.2.length ≤ memo.length + sizeOf key.val := by
  obtain ⟨denote,valid⟩ := (rawRecursiveCalls hash).exact memo key c ok
  refine ⟨?_,valid,solved_partial_has_row hash key c memo,shared_partial_no_second_write hash key c memo,
    recursive_partial_budget hash key c memo⟩
  dsimp only [partialCall]
  rw [flatten_construct_terms,denote]
  exact render_terms _

theorem resolve_exact (hash : TermKey → UInt64) (memo : FormMemo) (form : NormalForm)
    (c : Scalar) (ok : Valid hash memo) :
    let out := (checkedMemo hash).resolve memo form c
    out.1.val = canonical (form.val.flatMap (rawPartial c)) ∧
      Canonical out.1.val ∧ Valid hash out.2 ∧ out.2.length ≤ memo.length + measure form.val ∧
      (∀ r, r ∈ out.1.val ↔ (∃ key ∈ form.val, r ∈ rawPartial c key) ∧ r ≠ .null) := by
  obtain ⟨same,valid⟩ := (checkedMemo hash).exact memo form c ok
  have eq : ((checkedMemo hash).resolve memo form c).1.val =
      canonical (form.val.flatMap (rawPartial c)) := by
    rw [same]
    exact lazyVector_eq _ _
  refine ⟨eq,?_,valid,checked_partial_budget hash form c memo,?_⟩
  · rw [same]; exact step_canonical _ _
  · intro r
    rw [eq,RustLinearForm.mem_canonical,List.mem_flatMap]

end RegexRel.SourceMatch.Anti
