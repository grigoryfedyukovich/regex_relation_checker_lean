module

public import RegexRel.RustCostedBuilderUnboundedRepeat
public import RegexRel.RustCostedPlanner

@[expose] public section

namespace RegexRel.RustCostedBuilderRouting

open RustAstAdapter (Expr)
open RustNfaArena
open RustNfaCompile (BuildEnvelope build)
open RustNfaBuilderLists (Builder)
open RustCostedExecution (Metered)
open RustCostedPlanner (planCost plan_cost_contract)
open RustCostedBuilderAtoms (sourceAtomCost source_atom_cost_contract)
open RustCostedBuilderConcat (MeteredBuilder ChildCostContract concatChildrenCost concat_children_cost_contract)
open RustCostedBuilderAlternation (altChildrenCost alt_children_cost_contract)
open RustCostedBuilderBoundedRepeat (boundedCost bounded_repeat_cost_contract)
open RustCostedBuilderUnboundedRepeat (unboundedCost unbounded_repeat_cost_contract)
open RustNfaBuilderBoundedRepeat (RepeatOutput)

/-- Charge the arena's rows, both edge inspections and the label
interval checks. The reservation also covers invalid arena inputs. -/
def arenaGuardWork (arena : Arena) : Nat :=
  4 + arena.length + 2*edgeCount arena +
    (arena.map fun row => (row.transitions.map fun edge => edge.label.val.length).sum).sum

def preflightCost (resources : Resources) (arena : Arena) (expr : Expr) (fuel : Nat) : Metered Bool :=
  let planned := planCost resources.wordMax expr
  ⟨decide (planned.result.admitted = true ∧ planned.result.depth ≤ fuel ∧
      checkArena resources arena = true ∧ BuildEnvelope resources arena expr),
    planned.work + arenaGuardWork arena⟩

def admittedBuilderCost (child : MeteredBuilder) (resources : Resources) (arena : Arena) :
    Expr → Metered (Option Nfa)
  | .concat children _ => concatChildrenCost child resources arena children
  | .alt children _ => altChildrenCost child resources arena children
  | .repeat body minimum none _ => unboundedCost child resources arena body minimum
  | .repeat body minimum (some maximum) _ =>
    let compiled := boundedCost child resources arena body minimum maximum
    ⟨compiled.result.map RepeatOutput.output,compiled.work⟩
  | expression => sourceAtomCost resources arena expression

def builderStepCost (child : MeteredBuilder) (fuel : Nat) (resources : Resources)
    (arena : Arena) (expr : Expr) : Metered (Option Nfa) :=
  let checked := preflightCost resources arena expr (fuel+1)
  if checked.result then
    let compiled := admittedBuilderCost child resources arena expr
    ⟨compiled.result,checked.work+compiled.work⟩
  else ⟨none,checked.work⟩

theorem builder_preflight_result_exact (resources : Resources) (arena : Arena)
    (expr : Expr) (fuel : Nat) :
    (preflightCost resources arena expr fuel).result = true ↔
      (RustNfaCompile.plan resources.wordMax expr).admitted = true ∧
      (RustNfaCompile.plan resources.wordMax expr).depth ≤ fuel ∧
      checkArena resources arena = true ∧ BuildEnvelope resources arena expr := by
  simp [preflightCost,(plan_cost_contract _ _).1]

/-- The metered step takes the same guarded branch as the native-shaped
compiler. Child work is supplied by the smaller-fuel contract. -/
theorem builder_step_result_exact (child : MeteredBuilder) (fuel : Nat) (resources : Resources)
    (budget : Expr → Nat) (children : ChildCostContract child (build fuel) resources budget)
    (arena : Arena) (expr : Expr) :
    (builderStepCost child fuel resources arena expr).result = build (fuel+1) resources arena expr := by
  let passed := (RustNfaCompile.plan resources.wordMax expr).admitted = true ∧
    (RustNfaCompile.plan resources.wordMax expr).depth ≤ fuel+1 ∧
    checkArena resources arena = true ∧ BuildEnvelope resources arena expr
  by_cases eligible : passed
  · have admitted : (preflightCost resources arena expr (fuel+1)).result = true :=
      (builder_preflight_result_exact _ _ _ _).mpr eligible
    dsimp only [passed] at eligible
    simp only [builderStepCost,admitted,↓reduceIte,build,ite_eq_left eligible]
    cases expr with
    | concat parts span =>
      exact (concat_children_cost_contract child (build fuel) resources budget children arena parts).1
    | alt branches span =>
      exact (alt_children_cost_contract child (build fuel) resources budget children arena branches).1
    | «repeat» body minimum maximum span =>
      cases maximum with
      | none =>
        exact (unbounded_repeat_cost_contract child (build fuel) resources budget children arena body minimum).1
      | some upper =>
        exact congrArg (Option.map RepeatOutput.output)
          (bounded_repeat_cost_contract child (build fuel) resources budget children arena body minimum upper).1
    | empty span | literal value span | charSet set span | anchorStart span | anchorEnd span =>
      exact (source_atom_cost_contract resources arena _).1
  · have refused : (preflightCost resources arena expr (fuel+1)).result = false := by
      cases seen : (preflightCost resources arena expr (fuel+1)).result with
      | false => rfl
      | true => exact (eligible ((builder_preflight_result_exact _ _ _ _).mp seen)).elim
    dsimp only [passed] at eligible
    simp only [builderStepCost,refused,Bool.false_eq_true,↓reduceIte,build,ite_eq_right eligible]

theorem builder_step_refusal_spends_preflight_only (child : MeteredBuilder) (fuel : Nat)
    (resources : Resources) (arena : Arena) (expr : Expr)
    (refused : (preflightCost resources arena expr (fuel+1)).result = false) :
    (builderStepCost child fuel resources arena expr).result = none ∧
      (builderStepCost child fuel resources arena expr).work = (preflightCost resources arena expr (fuel+1)).work := by
  simp [builderStepCost,refused]

end RegexRel.RustCostedBuilderRouting
