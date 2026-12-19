module

public import RegexRel.MatchRelD3MirPartialCaptured

@[expose] public section
namespace RegexRel.MatchRelD3MirPartial

open RustResidualAlgebra (Reg)
open RustAntimirovSearch (Plan NormalReg NormalForm termPlan termPlan_correct termSet termSet_flatMap
  render_terms nextForm lazyVector_eq runPlan_terms)
open MatchRelD3MemoWalk (TermKey FormMemo entryPlan entry_plan_normal)
open MatchRelD3MirPartialCaptured (captured captured_control cacheHitBypassed atomBranchChanged)

def modelCalls (hash : TermKey → UInt64) : RecursiveCalls FormMemo where
  Valid := Valid hash
  call := fun memo key scalar => RustResidualCache.memo hash MatchRelD3MemoWalk.computePlan (key, scalar) memo
  exact := by
    intro memo key scalar valid
    let term : TermKey := (key, scalar)
    cases lookup : RustResidualCache.lookup hash term memo with
    | some plan =>
      obtain ⟨row, member, _, sameKey, samePlan⟩ :=
        MatchRelD1Hash.hit_witness hash term memo plan lookup
      have correct := (valid row member).2
      rw [sameKey, samePlan] at correct
      simpa only [RustResidualCache.memo, show (key, scalar) = term from rfl, lookup]
        using And.intro correct valid
    | none =>
      have exactPlan := termPlan_correct scalar key.val key.property
      simp only [RustResidualCache.memo, show (key, scalar) = term from rfl, lookup]
      refine ⟨exactPlan, ?_⟩
      intro row member
      rcases List.mem_cons.mp member with rfl | prior
      · exact ⟨rfl, exactPlan⟩
      · exact valid row prior

theorem captured_partial_exact (hash : TermKey → UInt64) (calls : RecursiveCalls FormMemo)
    (representation : ∀ memo, calls.Valid memo ↔ Valid hash memo)
    (memo : FormMemo) (key : NormalReg) (scalar : Scalar) (good : calls.Valid memo) :
    let out := captured.run hash calls memo key scalar
    out.1.terms = meaning (key, scalar) ∧ Valid hash out.2 := by
  rw [captured_control]
  exact memo_exact hash calls representation memo key scalar good

def capturedCalls (hash : TermKey → UInt64) : RecursiveCalls FormMemo where
  Valid := Valid hash
  call := captured.run hash (modelCalls hash)
  exact := captured_partial_exact hash (modelCalls hash) (fun _ => Iff.rfl)

/-- Plug the decoded term routine into the form closure that consumes its
    raw plans. The cache retains actual plan trees up to their term-set
    meaning, including the normalized suffix path. -/
def rawForm {Memo : Type} (formControl : MatchRelD3MirForm.Control)
    (calls : RecursiveCalls Memo) (memo : Memo) (form : NormalForm) (scalar : Scalar) : NormalForm × Memo :=
  let out := collect calls (formControl.derivativeScalar.read scalar) form.val form.property memo
  let combined : Plan := .many out.1
  (⟨entryPlan combined, entry_plan_normal combined⟩, out.2)

theorem raw_form_exact {Memo : Type} (calls : RecursiveCalls Memo) (memo : Memo)
    (form : NormalForm) (scalar : Scalar) (good : calls.Valid memo) :
    let out := rawForm MatchRelD3MirFormCaptured.captured calls memo form scalar
    out.1 = RustResidualMatch.antimirov.step form scalar ∧ calls.Valid out.2 := by
  have ordered := collect_exact calls scalar form.val form.property memo good
  have combined :
      (Plan.many (collect calls scalar form.val form.property memo).1).terms =
        termSet (form.val.flatMap (RustLinearForm.rawPartial scalar)) := by
    rw [Plan.terms, ordered.1, termSet_flatMap]
    rfl
  simp only [rawForm, MatchRelD3MirFormCaptured.captured_scalar]
  refine ⟨Subtype.ext ?_, ordered.2⟩
  change entryPlan (.many (collect calls scalar form.val form.property memo).1) = (nextForm scalar form).val
  have flush (p : Plan) : entryPlan p = RustAntimirovSearch.runPlan p := by
    simp only [entryPlan, MatchRelD3.entry_memo_exact]
    rfl
  rw [flush, runPlan_terms, combined, render_terms]
  exact (lazyVector_eq scalar form).symm

/-- This memo adapter executes the captured form and partial frames. Lower
    recursive partial calls use the explicit plan model and keep the same
    term-equivalent cache invariant. -/
def capturedRawMemo (hash : TermKey → UInt64) :
    MatchRelD2MemoWalk.PrivateMemo RustResidualMatch.antimirov FormMemo where
  Valid := Valid hash
  resolve := rawForm MatchRelD3MirFormCaptured.captured (capturedCalls hash)
  exact := raw_form_exact (capturedCalls hash)

theorem captured_partial_mutations :
    let hash : TermKey → UInt64 := fun _ => 0
    let calls := modelCalls hash
    let key : NormalReg := ⟨.atom [⟨97, 97⟩], .atom (by simp)⟩
    let scalar := RustDebugChar.ofChar 'a'
    let memo : FormMemo := [⟨0, (key, scalar), .leaf ⟨.eps, .eps⟩⟩]
    let leaf := fun result : Plan => match result with | .leaf _ => true | _ => false
    (captured.run hash calls memo key scalar).2.length = 1 ∧
    (cacheHitBypassed.run hash calls memo key scalar).2.length = 2 ∧
    leaf (captured.run hash calls [] key scalar).1 = true ∧
    leaf (atomBranchChanged.run hash calls [] key scalar).1 = false := by
  decide +kernel

end RegexRel.MatchRelD3MirPartial
