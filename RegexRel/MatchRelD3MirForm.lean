module

public import RegexRel.MatchRelD3MemoWalk

@[expose] public section
namespace RegexRel.MatchRelD3MirForm

open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalForm NormalReg Plan termPlan termRows)
open MatchRelD3MemoWalk (entryPlan entry_plan_normal)

structure TermCalls (Memo : Type) where
  Valid : Memo → Prop
  resolve : Memo → NormalReg → Scalar → Plan × Memo
  exact : ∀ memo key scalar, Valid memo →
    (resolve memo key scalar).1 = termPlan scalar key.val key.property ∧
      Valid (resolve memo key scalar).2

inductive ScalarOperand where
  | input
  | fixedAsciiA
  deriving DecidableEq

def ScalarOperand.read (operand : ScalarOperand) (input : Scalar) : Scalar :=
  match operand with
  | .input => input
  | .fixedAsciiA => RustDebugChar.ofChar 'a'

structure Control where
  derivativeScalar : ScalarOperand
  deriving DecidableEq

/-- Iteration and collection thread the same writable memo through the form
    in list order. The raw term call is explicit. -/
def collect {Memo : Type} (calls : TermCalls Memo) (scalar : Scalar) :
    (terms : List Reg) → (∀ term ∈ terms, term.Normal) → Memo → List Plan × Memo
  | [], _, memo => ([], memo)
  | term :: rest, normal, memo =>
    let first := calls.resolve memo ⟨term, normal term List.mem_cons_self⟩ scalar
    let later := collect calls scalar rest (fun term member => normal term (List.mem_cons_of_mem _ member)) first.2
    (first.1 :: later.1, later.2)

/-- The checked form closure gathers one raw plan per term, builds the
    multi-union and invokes the existing DAG flatten interpretation. -/
def Control.run {Memo : Type} (control : Control) (calls : TermCalls Memo)
    (memo : Memo) (form : NormalForm) (input : Scalar) : NormalForm × Memo :=
  let raw := collect calls (control.derivativeScalar.read input) form.val form.property memo
  let plan : Plan := .many raw.1
  (⟨entryPlan plan, entry_plan_normal plan⟩, raw.2)

theorem collect_exact {Memo : Type} (calls : TermCalls Memo) (scalar : Scalar) (terms : List Reg)
    (normal : ∀ term ∈ terms, term.Normal) (memo : Memo) (valid : calls.Valid memo) :
    (collect calls scalar terms normal memo).1 = (termRows scalar terms normal).map Prod.snd ∧
      calls.Valid (collect calls scalar terms normal memo).2 := by
  induction terms generalizing memo with
  | nil => exact ⟨by simp [collect, termRows], valid⟩
  | cons term rest ih =>
    let head : NormalReg := ⟨term, normal term List.mem_cons_self⟩
    have first := calls.exact memo head scalar valid
    have later := ih (fun term member => normal term (List.mem_cons_of_mem _ member)) _ first.2
    simp only [collect, RustAntimirovSearch.termRows, List.map_cons]
    exact ⟨congrArg₂ List.cons first.1 later.1, later.2⟩

theorem form_calls_exact {Memo : Type} (control : Control) (calls : TermCalls Memo)
    (memo : Memo) (form : NormalForm) (scalar : Scalar) (valid : calls.Valid memo) :
    let selected := control.derivativeScalar.read scalar
    (control.run calls memo form scalar).1 = RustResidualMatch.antimirov.step form selected ∧
      calls.Valid (control.run calls memo form scalar).2 := by
  have gathered := collect_exact calls (control.derivativeScalar.read scalar) form.val form.property memo valid
  refine ⟨Subtype.ext ?_, gathered.2⟩
  change entryPlan (.many (collect calls (control.derivativeScalar.read scalar)
    form.val form.property memo).1) = (RustAntimirovSearch.nextForm (control.derivativeScalar.read scalar) form).val
  rw [gathered.1]
  exact (MatchRelD3.entry_vector_exact (control.derivativeScalar.read scalar) form).1

def bucketTermCalls (hash : MatchRelD3MemoWalk.TermKey → UInt64) :
    TermCalls MatchRelD3MemoWalk.FormMemo where
  Valid := RustResidualCache.Valid hash MatchRelD3MemoWalk.computePlan
  resolve := fun memo key scalar => RustResidualCache.memo hash MatchRelD3MemoWalk.computePlan (key, scalar) memo
  exact := fun memo key scalar valid =>
    RustResidualCache.cache_transparency hash MatchRelD3MemoWalk.computePlan (key, scalar) memo valid

end RegexRel.MatchRelD3MirForm
