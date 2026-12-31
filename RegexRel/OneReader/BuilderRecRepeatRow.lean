import RegexRel.OneReader.BuilderRecRepeatTree

namespace RegexRel.OneReader.BuilderRecRepeat
open BuilderRec BuilderLeaves RustNfaArena RustNfaCompile
open RustAstAdapter (Expr)
open RustNfaBuilderLists (Builder)
open Decimal (bound)
set_option maxHeartbeats 4000000

/-- The pre-existing builder model's exact two-way repetition dispatch. -/
def repeatModel (build : Builder) (r : Resources) (arena : Arena) (body : Expr)
    (lo : Nat) : Option Nat → Option Nfa
  | none => RustNfaBuilderUnboundedRepeat.unboundedRepeat build r arena body lo
  | some hi => (RustNfaBuilderBoundedRepeat.boundedRepeat build r arena body lo hi).map
      RustNfaBuilderBoundedRepeat.RepeatOutput.output

def repeatBudget (lo : Nat) : Option Nat → Nat
  | none => 5*lo+15
  | some hi => 5*lo+8*(hi-lo)+12

/-- Unified 52661 successful certified-route row theorem. The captured body
executes the actual upper-bound discriminant and, for the unbounded case,
the last-required-fragment discriminant. Every recursive child is checked
against the same old builder. -/
theorem repeat_model {img r child build encode eligible arena body lo hi out fuel}
    (cap : repeatGate img = true) (fit : WordFit r) (loFit : lo < bound)
    (hiFit : ∀ m, hi = some m → m < bound)
    (link : ChildLink r child build encode eligible) (bodyOk : eligible body)
    (h : repeatModel build r arena body lo hi = some out)
    (budget : repeatBudget lo hi ≤ fuel) :
    runRepeat img child fuel (builderVal arena) (encode body) lo hi = some (nfaVal out) := by
  cases hi with
  | none => exact unbounded_model cap fit loFit link bodyOk h budget
  | some m =>
    obtain ⟨result,ran,eq⟩ := Option.map_eq_some_iff.mp h
    subst out
    exact bounded_model cap fit loFit (hiFit m rfl) link bodyOk ran budget

/-- The same row with the actual full recursive 52317 child interpreter.
The row has no residual callback or separately supplied child result. -/
theorem repeat_recursive_model {img r B R depth arena body lo hi out fuel}
    (cap : repeatGate img = true) (fit : WordFit r) (loFit : lo < bound)
    (hiFit : ∀ m, hi = some m → m < bound)
    (eligible : FullTree B R body)
    (h : repeatModel (build depth) r arena body lo hi = some out)
    (budget : repeatBudget lo hi ≤ fuel) :
    runRepeat img (runFullTree img B R depth) fuel (builderVal arena) (encodeFull body) lo hi =
      some (nfaVal out) :=
  repeat_model cap fit loFit hiFit (runFullTree_link cap fit depth) eligible h budget

end RegexRel.OneReader.BuilderRecRepeat
