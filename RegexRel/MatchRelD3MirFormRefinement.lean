module

public import RegexRel.MatchRelD3MirFormCaptured

@[expose] public section
namespace RegexRel.MatchRelD3MirForm

open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalForm initialForm termRows)
open MatchRelD3MemoWalk (FormMemo TermKey entryPlan memoPlans)
open MatchRelD3MirFormCaptured (captured captured_scalar scalarChanged)

theorem captured_form_exact {Memo : Type} (calls : TermCalls Memo) (memo : Memo)
    (form : NormalForm) (scalar : Scalar) (valid : calls.Valid memo) :
    (captured.run calls memo form scalar).1 = RustResidualMatch.antimirov.step form scalar ∧
      calls.Valid (captured.run calls memo form scalar).2 := by
  simpa only [captured_scalar] using form_calls_exact captured calls memo form scalar valid

/-- The extractor-backed form control executes in the timed worker's
    private memo interface, with the term-plan and flatten callees modeled. -/
def capturedMemo (hash : TermKey → UInt64) :
    MatchRelD2MemoWalk.PrivateMemo RustResidualMatch.antimirov FormMemo where
  Valid := (bucketTermCalls hash).Valid
  resolve := captured.run (bucketTermCalls hash)
  exact := captured_form_exact (bucketTermCalls hash)

theorem collect_bucket_equal (hash : TermKey → UInt64) (scalar : Scalar) (terms : List Reg)
    (normal : ∀ term ∈ terms, term.Normal) (memo : FormMemo) :
    collect (bucketTermCalls hash) scalar terms normal memo = memoPlans hash scalar terms normal memo := by
  induction terms generalizing memo with
  | nil => rfl
  | cons term rest ih =>
    let key : TermKey := (⟨term, normal term List.mem_cons_self⟩, scalar)
    have resolves : (bucketTermCalls hash).resolve memo key.1 scalar =
        RustResidualCache.memo hash MatchRelD3MemoWalk.computePlan key memo := rfl
    simp only [collect, memoPlans, show (bucketTermCalls hash).resolve memo
      ⟨term, normal term List.mem_cons_self⟩ scalar = _ from resolves]
    cases RustResidualCache.memo hash MatchRelD3MemoWalk.computePlan key memo
    rw [ih]

theorem captured_memo_exact (hash : TermKey → UInt64) (memo : FormMemo)
    (form : NormalForm) (scalar : Scalar) :
    (capturedMemo hash).resolve memo form scalar = MatchRelD3MemoWalk.resolve hash memo form scalar := by
  unfold capturedMemo Control.run MatchRelD3MemoWalk.resolve
  simp only [captured_scalar, collect_bucket_equal]

/-- A changed captured scalar changes membership of a singleton form's
    derivative, while both executions retain coherent memo entries. -/
theorem captured_scalar_mutation :
    let calls := bucketTermCalls (fun _ => 0)
    let form := initialForm (.atom [⟨97, 97⟩]) (.atom (by simp))
    let scalar := RustDebugChar.ofChar 'b'
    (captured.run calls [] form scalar).1.val = [] ∧
      (scalarChanged.run calls [] form scalar).1.val = [.eps] := by
  dsimp only
  let calls := bucketTermCalls (fun _ => 0)
  let form := initialForm (.atom [⟨97, 97⟩]) (.atom (by simp))
  have valid : calls.Valid [] := by intro entry present; cases present
  have original := (captured_form_exact calls [] form (RustDebugChar.ofChar 'b') valid).1
  have changed := (form_calls_exact scalarChanged calls [] form (RustDebugChar.ofChar 'b') valid).1
  change (captured.run calls [] form (RustDebugChar.ofChar 'b')).1.val = [] ∧
    (scalarChanged.run calls [] form (RustDebugChar.ofChar 'b')).1.val = [.eps]
  rw [original, changed]
  change RustAntimirovSearch.lazyVector (RustDebugChar.ofChar 'b') form = [] ∧
    RustAntimirovSearch.lazyVector (RustDebugChar.ofChar 'a') form = [.eps]
  have miss : Reg.label [⟨97, 97⟩] (RustDebugChar.ofChar 'b') = false := by decide +kernel
  have hit : Reg.label [⟨97, 97⟩] (RustDebugChar.ofChar 'a') = true := by decide +kernel
  simp [RustAntimirovSearch.lazyVector_eq, RustLinearForm.step, form, initialForm,
    RustLinearForm.canonical, RustLinearForm.rawPartial, miss, hit]

end RegexRel.MatchRelD3MirForm
