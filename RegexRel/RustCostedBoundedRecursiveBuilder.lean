module

public import RegexRel.RustCostedBoundedArenaPreflight

@[expose] public section

namespace RegexRel.RustCostedBoundedRecursiveBuilder

open RustAstAdapter (Expr)
open RustNfaArena
open RustNfaCompile (build build_requirements build_exact)
open RustNfaBuilderLists (total)
open RustCostedExecution (Metered)
open RustCostedPlanner (planCost)
open RustCostedBuilderConcat (MeteredBuilder ChildCostContract concat_children_cost_contract)
open RustCostedBuilderAlternation (alt_children_cost_contract)
open RustCostedBuilderBoundedRepeat (bounded_repeat_cost_contract)
open RustCostedBuilderUnboundedRepeat (unbounded_repeat_cost_contract)
open RustCostedBuilderAtoms (source_atom_cost_contract labelWidth)
open RustNfaBuilderAtoms (kindOf)
open RustCostedBuilderRouting (admittedBuilderCost preflightCost builderStepCost
  builder_preflight_result_exact builder_step_result_exact)
open RustCostedBoundedArenaPreflight (boundedPreflight boundedArenaBudget bounded_preflight_exact_and_uniform)

def admittedWorkBudget (resources : Resources) (budget : Expr → Nat) : Expr → Nat
  | .concat children _ =>
    12+resources.stateSlots+total budget children+(children.length-1)*(3+resources.stateSlots)
  | .alt children _ => 6+total budget children+children.length*(2*(3+resources.stateSlots))
  | .repeat body minimum none _ =>
    15+resources.stateSlots+minimum*(budget body+(3+resources.stateSlots))+
      (if minimum = 0 then budget body+4*(3+resources.stateSlots) else 2*(3+resources.stateSlots))
  | .repeat body minimum (some maximum) _ =>
    13+resources.stateSlots+minimum*(budget body+(3+resources.stateSlots))+
      (maximum-minimum)*(3+budget body+3*(3+resources.stateSlots))
  | expr => 13+resources.stateSlots+((kindOf expr).map labelWidth).getD 0

theorem admitted_builder_work_le (child : MeteredBuilder) (fuel : Nat) (resources : Resources)
    (budget : Expr → Nat) (contract : ChildCostContract child (build fuel) resources budget)
    (arena : Arena) (expr : Expr) (within : arena.length ≤ resources.stateSlots) :
    (admittedBuilderCost child resources arena expr).work ≤ admittedWorkBudget resources budget expr := by
  cases expr with
  | concat children span =>
    have bound := (concat_children_cost_contract child (build fuel) resources budget contract arena children).2
    simp only [admittedBuilderCost,admittedWorkBudget]
    omega
  | alt children span =>
    exact (alt_children_cost_contract child (build fuel) resources budget contract arena children).2
  | «repeat» body minimum maximum span =>
    cases maximum with
    | none =>
      have bound := (unbounded_repeat_cost_contract child (build fuel) resources budget contract arena body minimum).2
      simp only [admittedBuilderCost,admittedWorkBudget]
      omega
    | some upper =>
      have bound := (bounded_repeat_cost_contract child (build fuel) resources budget contract arena body minimum upper).2
      simp only [admittedBuilderCost,admittedWorkBudget]
      omega
  | empty span | literal value span | charSet set span | anchorStart span | anchorEnd span =>
    simp only [admittedBuilderCost,admittedWorkBudget]
    refine Nat.le_trans (source_atom_cost_contract resources arena _).2 ?_
    exact Nat.add_le_add_right (Nat.add_le_add_left within 13) _

def boundedBuilderStep (child : MeteredBuilder) (fuel : Nat) (resources : Resources)
    (arena : Arena) (expr : Expr) : Metered (Option Nfa) :=
  let checked := boundedPreflight resources arena expr (fuel+1)
  if checked.result then
    let compiled := admittedBuilderCost child resources arena expr
    ⟨compiled.result,checked.work+compiled.work⟩
  else ⟨none,checked.work⟩

theorem bounded_builder_step_contract (child : MeteredBuilder) (fuel : Nat) (resources : Resources)
    (budget : Expr → Nat) (contract : ChildCostContract child (build fuel) resources budget)
    (arena : Arena) (expr : Expr) :
    (boundedBuilderStep child fuel resources arena expr).result = build (fuel+1) resources arena expr ∧
    (boundedBuilderStep child fuel resources arena expr).work ≤
      (planCost resources.wordMax expr).work + boundedArenaBudget resources +
      admittedWorkBudget resources budget expr := by
  obtain ⟨samePreflight,guardBudget⟩ := bounded_preflight_exact_and_uniform resources arena expr (fuel+1)
  have exactStep := builder_step_result_exact child fuel resources budget contract arena expr
  cases checked : (boundedPreflight resources arena expr (fuel+1)).result with
  | false =>
    have refused := samePreflight.symm.trans checked
    simp only [boundedBuilderStep,checked,Bool.false_eq_true,↓reduceIte]
    constructor
    · simpa only [builderStepCost,refused,Bool.false_eq_true,↓reduceIte] using exactStep
    · omega
  | true =>
    have accepted := samePreflight.symm.trans checked
    have passed := (builder_preflight_result_exact _ _ _ _).mp accepted
    have within := ((checkArena_iff resources arena).mp passed.2.2.1).stateSlots
    have work := admitted_builder_work_le child fuel resources budget contract arena expr within
    simp only [boundedBuilderStep,checked,↓reduceIte]
    constructor
    · simpa only [builderStepCost,accepted,↓reduceIte] using exactStep
    · omega

def boundedBuilder : Nat → MeteredBuilder
  | 0, _, _, _ => ⟨none,0⟩
  | fuel+1, resources, arena, expr => boundedBuilderStep (boundedBuilder fuel) fuel resources arena expr

def builderWorkBudget (resources : Resources) : Nat → Expr → Nat
  | 0, _ => 0
  | fuel+1, expr =>
    (planCost resources.wordMax expr).work + boundedArenaBudget resources +
      admittedWorkBudget resources (builderWorkBudget resources fuel) expr

theorem bounded_builder_contract (resources : Resources) (fuel : Nat) :
    ChildCostContract (boundedBuilder fuel) (build fuel) resources (builderWorkBudget resources fuel) := by
  induction fuel with
  | zero =>
    intro arena expr
    simp [boundedBuilder,build,builderWorkBudget]
  | succ fuel ih =>
    intro arena expr
    have exactWork := bounded_builder_step_contract (boundedBuilder fuel) fuel resources
      (builderWorkBudget resources fuel) ih arena expr
    refine ⟨exactWork.1,exactWork.2,?_⟩
    intro output result
    obtain ⟨admitted,deep,wf,envelope⟩ := build_requirements result
    obtain ⟨exact,found,shape,_,_⟩ := build_exact (fuel+1) resources arena expr admitted deep wf envelope
    rw [result] at found
    cases found
    exact shape.wf.stateSlots

end RegexRel.RustCostedBoundedRecursiveBuilder
