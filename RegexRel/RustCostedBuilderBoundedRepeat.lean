module

public import RegexRel.RustCostedBuilderOptionalRepeat

@[expose] public section

namespace RegexRel.RustCostedBuilderBoundedRepeat

open RustAstAdapter (Expr)
open RustNfaArena
open RustNfaBuilderLists (Builder)
open RustNfaBuilderBoundedRepeat (RepeatOutput boundedRepeat)
open RustCostedExecution (Metered)
open RustCostedBuilderAtoms (atomCost atom_cost_contract labelWidth)
open RustCostedBuilderConcat (MeteredBuilder ChildCostContract)
open RustCostedBuilderRequiredRepeat (requiredCost required_cost_contract)
open RustCostedBuilderOptionalRepeat (optionalLoopCost optional_loop_cost_contract)

def boundedCost (build : MeteredBuilder) (resources : Resources) (arena : Arena)
    (body : Expr) (minimum maximum : Nat) : Metered (Option RepeatOutput) :=
  if minimum ≤ maximum then
    let initial := atomCost resources arena .epsilon
    match initial.result with
    | none => ⟨none,1+initial.work⟩
    | some start =>
      let mandatory := requiredCost build resources body minimum start none
      match mandatory.result with
      | none => ⟨none,1+initial.work+mandatory.work⟩
      | some mandatoryPrefix =>
        let optional := optionalLoopCost build resources body (maximum-minimum) mandatoryPrefix.output
        ⟨optional.result.map (fun output => ⟨output,mandatoryPrefix.lastRequired⟩),
          1+initial.work+mandatory.work+optional.work⟩
  else ⟨none,1⟩

/-- The result is the exact bounded-repeat build, including its last
mandatory fragment. The upper bound charges every attempted phase. -/
theorem bounded_repeat_cost_contract (measured : MeteredBuilder) (build : Builder)
    (resources : Resources) (budget : Expr → Nat)
    (contract : ChildCostContract measured build resources budget)
    (arena : Arena) (body : Expr) (minimum maximum : Nat) :
    (boundedCost measured resources arena body minimum maximum).result =
      boundedRepeat build resources arena body minimum maximum ∧
    (boundedCost measured resources arena body minimum maximum).work ≤
      13 + arena.length + minimum*(budget body+(3+resources.stateSlots)) +
        (maximum-minimum)*(3+budget body+3*(3+resources.stateSlots)) := by
  by_cases ordered : minimum ≤ maximum
  · have measuredAtom := atom_cost_contract resources arena .epsilon
    have costAtom : (atomCost resources arena .epsilon).work ≤ 12+arena.length := by
      simpa only [labelWidth,Nat.add_zero] using measuredAtom.2
    cases made : (atomCost resources arena .epsilon).result with
    | none =>
      have failed := measuredAtom.1.symm.trans made
      constructor
      · simp [boundedCost,boundedRepeat,ordered,made,failed]
      · simp only [boundedCost,ite_eq_left ordered,made]
        omega
    | some start =>
      have started := measuredAtom.1.symm.trans made
      obtain ⟨exactMandatory,costMandatory⟩ :=
        required_cost_contract measured build resources budget contract body minimum start none
      cases built : (requiredCost measured resources body minimum start none).result with
      | none =>
        have failed := exactMandatory.symm.trans built
        constructor
        · simp [boundedCost,boundedRepeat,ordered,made,started,built,failed]
        · simp only [boundedCost,ite_eq_left ordered,made,built]
          omega
      | some mandatoryPrefix =>
        have computed := exactMandatory.symm.trans built
        obtain ⟨exactOptional,costOptional⟩ :=
          optional_loop_cost_contract measured build resources budget contract body (maximum-minimum) mandatoryPrefix.output
        constructor
        · simp [boundedCost,boundedRepeat,ordered,made,started,built,computed,exactOptional,Option.map_eq_bind]
        · simp only [boundedCost,ite_eq_left ordered,made,built]
          omega
  · simp [boundedCost,boundedRepeat,ordered]
    omega

end RegexRel.RustCostedBuilderBoundedRepeat
