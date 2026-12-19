module

public import RegexRel.MatchRelD3MirDagPlan
public import RegexRel.MatchRelD3MirPartialConstruct

@[expose] public section
namespace RegexRel.MatchRelD3MirDag

open RustResidualAlgebra (Reg)
open RustAntimirovSearch (Plan NormalForm compile emptyCursor)
open MatchRelD3MirPartial (RecursiveCalls collect recursiveCallsWithConcat recursiveRawMemo)
open MatchRelD3MemoWalk (FormMemo TermKey entryPlan entry_plan_normal)
open MatchRelD1MirConstruct (thenImage capturedConstruct captured_then_exact)
open MatchRelD2MemoWalk (PrivateMemo)
open RustResidualMatch (antimirov)

def flattenCallsWithThen : MatchRelD3MirOrder.FlattenCalls (RustPartialDag.Dag × Nat)
    (Finset Address) (Finset (Address × Reg)) (Finset Reg) :=
  {flattenCalls with walk := fun (g,root) tail ep tailed seen =>
    let result := execute capturedWalk (thenImage capturedConstruct) g root tail ⟨ep,tailed,seen⟩
    (result.epsilon,result.tailed,result.seen)}

theorem flatten_calls_with_then_eq : flattenCallsWithThen = flattenCalls := by
  have implementation : thenImage capturedConstruct = RustDerivativeCarrier.thenReg :=
    funext fun left => funext fun right => captured_then_exact left right
  unfold flattenCallsWithThen
  rw [implementation]
  rfl

def flattenWithThen (plan : Plan) : List Reg :=
  let built := compile plan emptyCursor
  MatchRelD3MirOrder.flatten MatchRelD3MirOrder.capturedOrder flattenCallsWithThen
    (built.after.graph,built.root)

theorem flatten_with_then_exact (plan : Plan) : flattenWithThen plan = entryPlan plan := by
  unfold flattenWithThen
  rw [flatten_calls_with_then_eq]
  exact captured_plan_exact plan

def rawFormWithConstructs {Memo : Type} (control : MatchRelD3MirForm.Control)
    (calls : RecursiveCalls Memo) (memo : Memo) (form : NormalForm) (scalar : Scalar) :
    NormalForm × Memo :=
  let raw := collect calls (control.derivativeScalar.read scalar) form.val form.property memo
  let combined : Plan := .many raw.1
  (⟨flattenWithThen combined,by rw [flatten_with_then_exact]; exact entry_plan_normal combined⟩,raw.2)

theorem raw_form_with_constructs_exact {Memo : Type} (control : MatchRelD3MirForm.Control)
    (calls : RecursiveCalls Memo) (memo : Memo) (form : NormalForm) (scalar : Scalar) :
    rawFormWithConstructs control calls memo form scalar =
      MatchRelD3MirPartial.rawForm control calls memo form scalar := by
  apply Prod.ext
  · apply Subtype.ext
    exact flatten_with_then_exact _
  · rfl

theorem composed_resolve_eq (hash : TermKey → UInt64) :
    rawFormWithConstructs MatchRelD3MirFormCaptured.captured (recursiveCallsWithConcat hash) =
      (recursiveRawMemo hash).resolve := by
  rw [MatchRelD3MirPartial.recursive_calls_with_concat_eq]
  funext memo form scalar
  exact raw_form_with_constructs_exact _ _ memo form scalar

/-- The worker's private memo uses the decoded recursive suffix constructor,
the captured form and DAG traversal, and the decoded binary concatenation
constructor at the DAG leaf and tail-attachment calls. -/
def composedMemo (hash : TermKey → UInt64) : PrivateMemo antimirov FormMemo where
  Valid := (recursiveRawMemo hash).Valid
  resolve := rawFormWithConstructs MatchRelD3MirFormCaptured.captured (recursiveCallsWithConcat hash)
  exact := by rw [composed_resolve_eq]; exact (recursiveRawMemo hash).exact

theorem composed_memo_eq (hash : TermKey → UInt64) : composedMemo hash = recursiveRawMemo hash := by
  have same := composed_resolve_eq hash
  generalize h : composedMemo hash = updated
  have valid : updated.Valid = (recursiveRawMemo hash).Valid := by rw [← h]; rfl
  have calls : updated.resolve = (recursiveRawMemo hash).resolve := by rw [← h]; exact same
  clear h same
  generalize recursiveRawMemo hash = original at *
  cases updated
  cases original
  cases valid
  cases calls
  rfl

end RegexRel.MatchRelD3MirDag
