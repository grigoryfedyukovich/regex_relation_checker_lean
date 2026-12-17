module

public import RegexRel.RustCostedBuilderRepeatFinish

@[expose] public section

namespace RegexRel.RustCostedBuilderUnboundedRepeat

open RustAstAdapter (Expr)
open RustNfaArena
open RustNfaBuilderLists (Builder)
open RustNfaBuilderBoundedRepeat (tracked_nonempty)
open RustNfaBuilderUnboundedRepeat (unboundedRepeat)
open RustCostedExecution (Metered)
open RustCostedBuilderAtoms (atomCost atom_cost_contract labelWidth)
open RustCostedBuilderConcat (MeteredBuilder ChildCostContract)
open RustCostedBuilderRequiredRepeat (requiredCost required_cost_contract)
open RustCostedBuilderRepeatFinish (repeatFinishCost repeat_finish_cost_contract)

def unboundedCost (measured : MeteredBuilder) (resources : Resources) (arena : Arena)
    (body : Expr) (minimum : Nat) : Metered (Option Nfa) :=
  let initial := atomCost resources arena .epsilon
  match initial.result with
  | none => ⟨none,initial.work⟩
  | some start =>
    let required := requiredCost measured resources body minimum start none
    match required.result with
    | none => ⟨none,initial.work+required.work⟩
    | some ready =>
      let ended := repeatFinishCost measured resources body ready
      ⟨ended.result,initial.work+required.work+ended.work⟩

/-- Charge the exact required prefix and its star finish. The extra
child build in the finish is charged only at a zero minimum. -/
theorem unbounded_repeat_cost_contract (measured : MeteredBuilder) (build : Builder)
    (resources : Resources) (budget : Expr → Nat)
    (contract : ChildCostContract measured build resources budget)
    (arena : Arena) (body : Expr) (minimum : Nat) :
    (unboundedCost measured resources arena body minimum).result =
      unboundedRepeat build resources arena body minimum ∧
    (unboundedCost measured resources arena body minimum).work ≤
      15 + arena.length + minimum*(budget body+(3+resources.stateSlots)) +
        (if minimum = 0 then budget body+4*(3+resources.stateSlots) else 2*(3+resources.stateSlots)) := by
  have atom := atom_cost_contract resources arena .epsilon
  have costAtom : (atomCost resources arena .epsilon).work ≤ 12 + arena.length := by
    simpa only [labelWidth,Nat.add_zero] using atom.2
  cases init : (atomCost resources arena .epsilon).result with
  | none =>
    have failed := atom.1.symm.trans init
    constructor
    · simp [unboundedCost,unboundedRepeat,init,failed]
    · simp only [unboundedCost,init]
      omega
  | some start =>
    have made := atom.1.symm.trans init
    obtain ⟨samePrefix,costPrefix⟩ := required_cost_contract measured build resources budget contract
      body minimum start none
    cases prefixResult : (requiredCost measured resources body minimum start none).result with
    | none =>
      have failed := samePrefix.symm.trans prefixResult
      constructor
      · simp [unboundedCost,unboundedRepeat,init,made,prefixResult,failed]
      · simp only [unboundedCost,init,prefixResult]
        omega
    | some ready =>
      have mandatory := samePrefix.symm.trans prefixResult
      have seen := (tracked_nonempty build resources body minimum start none ready
        (by intro fragment impossible; cases impossible) mandatory).1
      obtain ⟨sameEnd,costEnd⟩ := repeat_finish_cost_contract measured build resources budget contract body ready
      constructor
      · simp [unboundedCost,unboundedRepeat,init,made,prefixResult,mandatory,sameEnd]
      · simp only [unboundedCost,init,prefixResult]
        cases minimum with
        | zero =>
          have absent : ready.lastRequired.isSome = false := by
            cases flag : ready.lastRequired.isSome
            · rfl
            · have impossible := seen.mp flag
              simp at impossible
          simp only [absent,Bool.false_eq_true,↓reduceIte,Nat.zero_mul,Nat.add_zero] at costEnd ⊢
          omega
        | succ lower =>
          have present : ready.lastRequired.isSome = true := seen.mpr (Or.inl (Nat.zero_lt_succ _))
          simp only [present,↓reduceIte,Nat.succ_ne_zero] at costEnd ⊢
          omega

end RegexRel.RustCostedBuilderUnboundedRepeat
