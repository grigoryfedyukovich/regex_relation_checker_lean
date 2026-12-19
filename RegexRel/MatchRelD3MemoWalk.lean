module

public import RegexRel.MatchRelD2MemoWalk
public import RegexRel.MatchRelD3Worker

@[expose] public section

namespace RegexRel.MatchRelD3MemoWalk

open RustResidualAlgebra RustAntimirovSearch
open RustResidualMatch (antimirov seed)
open MatchRelD2MemoWalk (PrivateMemo walkWith walk_with_exact)

abbrev TermKey := NormalReg × Scalar
abbrev FormMemo := List (RustResidualCache.Entry TermKey Plan)

def computePlan (key : TermKey) : Plan := termPlan key.2 key.1.val key.1.property

/-- Cache uncontextualized plans by their structural residual and scalar.
A plan is only applied under a pending tail during the separate DAG walk. -/
def memoPlans (hash : TermKey → UInt64) (c : Scalar) :
    (rs : List Reg) → (∀ r ∈ rs, r.Normal) → FormMemo → List Plan × FormMemo
  | [], _, memo => ([], memo)
  | r :: rs, normal, memo =>
      let key : TermKey := (⟨r, normal r List.mem_cons_self⟩, c)
      let (head, stored) := RustResidualCache.memo hash computePlan key memo
      let (tail, out) := memoPlans hash c rs (fun t ht => normal t (List.mem_cons_of_mem _ ht)) stored
      (head :: tail, out)

theorem memo_plans_exact (hash : TermKey → UInt64) (c : Scalar) (rs : List Reg)
    (normal : ∀ r ∈ rs, r.Normal) (memo : FormMemo)
    (valid : RustResidualCache.Valid hash computePlan memo) :
    (memoPlans hash c rs normal memo).1 = (termRows c rs normal).map Prod.snd ∧
      RustResidualCache.Valid hash computePlan (memoPlans hash c rs normal memo).2 := by
  induction rs generalizing memo with
  | nil => exact ⟨by simp only [memoPlans, termRows, List.map_nil], valid⟩
  | cons r rs ih =>
      let key : TermKey := (⟨r, normal r List.mem_cons_self⟩, c)
      let pre (t : Reg) (ht : t ∈ rs) := normal t (List.mem_cons_of_mem _ ht)
      have head := RustResidualCache.cache_transparency hash computePlan key memo valid
      cases ran : RustResidualCache.memo hash computePlan key memo with
      | mk value stored =>
        have next : value = termPlan c r (normal r List.mem_cons_self) ∧
            RustResidualCache.Valid hash computePlan stored := by
          simpa only [ran, computePlan, key] using head
        have rest := ih pre stored next.2
        cases tail : memoPlans hash c rs pre stored with
        | mk plans out =>
          have exactRest : plans = (termRows c rs pre).map Prod.snd ∧
              RustResidualCache.Valid hash computePlan out := by simpa only [tail] using rest
          simp only [memoPlans, termRows, List.map_cons]
          have unfolded : RustResidualCache.memo hash computePlan
              (⟨r, normal r List.mem_cons_self⟩, c) memo = (value, stored) := ran
          rw [unfolded]
          dsimp only
          have ready : memoPlans hash c rs
              (fun t ht => normal t (List.mem_cons_of_mem _ ht)) stored = (plans, out) := tail
          rw [ready]
          exact ⟨congrArg₂ List.cons next.1 exactRest.1, exactRest.2⟩

def entryPlan (p : Plan) : RustLinearForm.LinearForm :=
  let built := compile p emptyCursor
  RustPartialDag.render (MatchRelD3.walkAtEntry built.after.graph built.root .eps ⟨∅, ∅⟩).collected

theorem entry_plan_normal (p : Plan) :
    ∀ r ∈ entryPlan p, r.Normal := by
  intro r present
  simp only [entryPlan, MatchRelD3.entry_memo_exact] at present
  let built := compile p emptyCursor
  have found : r ∈ RustPartialDag.flattenMemo built.after.graph built.root := present
  rw [RustPartialDag.flatten_memo_correct, RustPartialDag.flattenEager, RustPartialDag.render_mem] at found
  exact (RustPartialDag.eager_good built.after.graph built.root).2 r found

/-- Build the candidate from the cached plans, using the pair-key
entry-marking DAG walk on the actual result accepted by the interner. -/
def resolve (hash : TermKey → UInt64) (memo : FormMemo) (form : NormalForm)
    (c : Scalar) : NormalForm × FormMemo :=
  let result := memoPlans hash c form.val form.property memo
  let chosen := Plan.many result.1
  (⟨entryPlan chosen, entry_plan_normal chosen⟩, result.2)

theorem resolve_exact (hash : TermKey → UInt64) (memo : FormMemo) (form : NormalForm) (c : Scalar)
    (valid : RustResidualCache.Valid hash computePlan memo) :
    (resolve hash memo form c).1 = antimirov.step form c ∧
      RustResidualCache.Valid hash computePlan (resolve hash memo form c).2 := by
  obtain ⟨plans, remains⟩ := memo_plans_exact hash c form.val form.property memo valid
  refine ⟨Subtype.ext ?_, remains⟩
  change entryPlan (.many (memoPlans hash c form.val form.property memo).1) = (nextForm c form).val
  rw [plans]
  exact (MatchRelD3.entry_vector_exact c form).1

def antimirovMemo (hash : TermKey → UInt64) : PrivateMemo antimirov FormMemo where
  Valid := RustResidualCache.Valid hash computePlan
  resolve := resolve hash
  exact := resolve_exact hash

theorem antimirov_memo_run_exact (hash : TermKey → UInt64) (expr : RustAstAdapter.Expr)
    (lim : RustDerivativeSearch.Limits) (word : List Scalar) :
    let cached := walkWith (antimirovMemo hash) lim word (seed (sourceForm expr)) []
    cached.1 = RustResidualMatch.run antimirov lim (sourceForm expr) word ∧
      (antimirovMemo hash).Valid cached.2 :=
  walk_with_exact (antimirovMemo hash) lim word _ [] (by intro entry h; cases h)

/-- The same full memo-threaded report is selected by the existing model
entry point, including the first stop, table, charges and sampled time. -/
theorem selected_partial_memo_projection {text : List String}
    (selected : MatchSource.decodePartial text = some .antimirov)
    (hash : TermKey → UInt64) (expr : RustAstAdapter.Expr) (cap deadline : Nat)
    (samples : MatchSource.Samples) (word : List Scalar) :
    let lim := MatchSource.limits cap deadline samples
    let cached := walkWith (antimirovMemo hash) lim word (seed (sourceForm expr)) []
    MatchSource.partialFromSource text expr cap deadline samples word =
      some (cached.1, MatchSource.clock samples (MatchSource.residualPolls cached.1)) ∧
      (antimirovMemo hash).Valid cached.2 := by
  let lim := MatchSource.limits cap deadline samples
  let cached := walkWith (antimirovMemo hash) lim word (seed (sourceForm expr)) []
  obtain ⟨same, ready⟩ := antimirov_memo_run_exact hash expr lim word
  refine ⟨?_, ready⟩
  change _ = some (cached.1, MatchSource.clock samples (MatchSource.residualPolls cached.1))
  rw [same]
  simp [MatchSource.partialFromSource, selected, MatchSource.timedResidual, lim]

end RegexRel.MatchRelD3MemoWalk
