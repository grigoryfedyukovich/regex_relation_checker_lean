module

public import RegexRel.MatchRelD3MirDagRefine
public import RegexRel.MatchRelD3MirPartialRefinement

@[expose] public section
namespace RegexRel.MatchRelD3MirDag

open RustAntimirovSearch (Plan NormalForm compile emptyCursor)
open MatchRelD3MemoWalk (entryPlan entry_plan_normal)
open MatchRelD3MirPartial (RecursiveCalls collect rawForm)
open RustResidualAlgebra (Reg)
open RustDerivativeCarrier (thenReg)
open RustPartialDag (Dag)

def flattenPlan (plan : Plan) : List Reg :=
  let built := compile plan emptyCursor
  MatchRelD3MirOrder.flatten MatchRelD3MirOrder.capturedOrder flattenCalls (built.after.graph,built.root)

theorem captured_plan_exact (plan : Plan) : flattenPlan plan = entryPlan plan := by
  unfold flattenPlan entryPlan
  dsimp only
  rw [captured_flatten_exact, MatchRelD3.entry_memo_exact]
  exact (RustPartialDag.flatten_memo_correct _ _).symm

def rawFormWithTraversal {Memo : Type} (control : MatchRelD3MirForm.Control)
    (calls : RecursiveCalls Memo) (memo : Memo) (form : NormalForm) (scalar : Scalar) :
    NormalForm × Memo :=
  let raw := collect calls (control.derivativeScalar.read scalar) form.val form.property memo
  let combined : Plan := .many raw.1
  (⟨flattenPlan combined,by rw [captured_plan_exact]; exact entry_plan_normal combined⟩,raw.2)

/-- Replace the flatten call in the decoded form closure by the checked
traversal and structural sort. The loaded term callback remains explicit. -/
theorem raw_form_traversal_exact {Memo : Type} (control : MatchRelD3MirForm.Control)
    (calls : RecursiveCalls Memo) (memo : Memo) (form : NormalForm) (scalar : Scalar) :
    rawFormWithTraversal control calls memo form scalar = rawForm control calls memo form scalar := by
  apply Prod.ext
  · apply Subtype.ext
    exact captured_plan_exact _
  · rfl

def epsilonLeaf : Dag := fun _ => .leaf .eps .eps

def vectorLeaf : Dag
  | 0 => .leaf .eps .eps
  | 1 => .many [⟨0,by decide⟩]
  | _ => .empty

theorem mutation_changes_survivors :
    (execute capturedWalk thenReg epsilonLeaf 0 .eps empty).seen = {.eps} ∧
    (execute {capturedWalk with discardTag := 1} thenReg epsilonLeaf 0 .eps empty).seen = ∅ ∧
    (execute capturedWalk thenReg vectorLeaf 1 .eps empty).seen = {.eps} ∧
    (execute {capturedWalk with groupFresh := false} thenReg vectorLeaf 1 .eps empty).seen = ∅ := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [captured_survivors,RustPartialDag.eager]
    simp [epsilonLeaf]
  · rw [execute]
    simp [epsilonLeaf,tag,capturedWalk,empty]
  · rw [captured_survivors,RustPartialDag.eager]
    simp only [vectorLeaf,List.map_cons,List.map_nil,RustPartialDag.unionResults,List.foldr_cons,List.foldr_nil]
    rw [RustPartialDag.eager]
    simp [vectorLeaf]
  · rw [execute]
    simp [vectorLeaf,entered,visit,tag,capturedWalk,empty]

theorem epsilon_and_tailed_visits_are_distinct (ptr : Address) :
    let eps := (visit capturedWalk ptr .eps empty).2
    (visit capturedWalk ptr (.star .eps) eps).1 = true ∧
      (visit capturedWalk ptr .eps eps).1 = false := by
  dsimp only
  simp [visit,capturedWalk,tag,empty]

end RegexRel.MatchRelD3MirDag
