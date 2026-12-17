module

public import RegexRel.RustCostedBuilderRequiredRepeat

@[expose] public section

namespace RegexRel.RustCostedBuilderOptionalRepeat

open RustAstAdapter (Expr)
open RustNfaArena RustNfaBuilderPrimitives
open RustNfaBuilderLists (Builder)
open RustNfaBuilderBoundedRepeat (optionalStep optionalLoop)
open RustCostedExecution (Metered)
open RustCostedBuilderAtoms (allocateCost epsilonCost)
open RustCostedBuilderConcat (MeteredBuilder ChildCostContract)

def bindCost {α β : Type} (first : Metered (Option α))
    (next : α → Metered (Option β)) : Metered (Option β) :=
  match first.result with
  | none => ⟨none,first.work⟩
  | some value => let result := next value; ⟨result.result,first.work+result.work⟩

private theorem bind_cost_contract {α β : Type} (first : Metered (Option α))
    (next : α → Metered (Option β)) (plain : Option α) (plainNext : α → Option β)
    {before after : Nat} (same : first.result = plain) (spent : first.work ≤ before)
    (follows : ∀ value, plain = some value →
      (next value).result = plainNext value ∧ (next value).work ≤ after) :
    (bindCost first next).result = plain.bind plainNext ∧
      (bindCost first next).work ≤ before+after := by
  cases observed : first.result with
  | none =>
    rw [← same,observed]
    exact ⟨by simp [bindCost,observed],by simp only [bindCost,observed]; omega⟩
  | some value =>
    have returned := same.symm.trans observed
    obtain ⟨exactNext,spentNext⟩ := follows value returned
    rw [returned]
    exact ⟨by simp [bindCost,observed,exactNext],by simp only [bindCost,observed]; omega⟩

def optionalStepCost (measured : MeteredBuilder) (resources : Resources)
    (body : Expr) (prior : Nfa) : Metered (Option Nfa) :=
  bindCost (allocateCost resources prior.states) fun (optionalEnd,fresh) =>
    bindCost (measured resources fresh body) fun child =>
      bindCost (epsilonCost resources child.states prior.accept optionalEnd) fun skipped =>
        bindCost (epsilonCost resources skipped prior.accept child.start) fun entered =>
          bindCost (epsilonCost resources entered child.accept optionalEnd) fun left =>
            ⟨some ⟨left,prior.start,optionalEnd⟩,0⟩

theorem optional_step_cost_contract (measured : MeteredBuilder) (build : Builder) (resources : Resources)
    (budget : Expr → Nat) (contract : ChildCostContract measured build resources budget)
    (body : Expr) (prior : Nfa) :
    (optionalStepCost measured resources body prior).result = optionalStep build resources body prior ∧
    (optionalStepCost measured resources body prior).work ≤
      3 + (budget body + ((3+resources.stateSlots) + ((3+resources.stateSlots) + (3+resources.stateSlots)))) := by
  unfold optionalStepCost optionalStep
  refine bind_cost_contract _ _ _ _ rfl (by rfl) ?_
  rintro ⟨optionalEnd,fresh⟩ _
  obtain ⟨same,spent,fits⟩ := contract fresh body
  refine bind_cost_contract _ _ _ _ same spent ?_
  intro child built
  have room := fits child built
  refine bind_cost_contract _ _ _ _ rfl (by simp [epsilonCost]; omega) ?_
  intro skipped skip
  obtain ⟨_,_,_,_,skipLength,_⟩ := epsilon_effect skip
  refine bind_cost_contract _ _ _ _ rfl (by simp [epsilonCost,skipLength]; omega) ?_
  intro entered enter
  obtain ⟨_,_,_,_,enterLength,_⟩ := epsilon_effect enter
  have last : (epsilonCost resources entered child.accept optionalEnd).work ≤ 3+resources.stateSlots := by
    simp [epsilonCost,enterLength,skipLength]
    omega
  constructor
  · cases appended : appendEpsilon resources entered child.accept optionalEnd <;>
      simp [bindCost,epsilonCost,appended]
  · cases appended : appendEpsilon resources entered child.accept optionalEnd <;>
      simpa [bindCost,epsilonCost,appended] using last

def optionalLoopCost (measured : MeteredBuilder) (resources : Resources) (body : Expr) :
    Nat → Nfa → Metered (Option Nfa)
  | 0, prior => ⟨some prior,0⟩
  | count+1, prior => bindCost (optionalStepCost measured resources body prior)
      (optionalLoopCost measured resources body count)

theorem optional_loop_cost_contract (measured : MeteredBuilder) (build : Builder) (resources : Resources)
    (budget : Expr → Nat) (contract : ChildCostContract measured build resources budget)
    (body : Expr) (count : Nat) (prior : Nfa) :
    (optionalLoopCost measured resources body count prior).result = optionalLoop build resources body count prior ∧
    (optionalLoopCost measured resources body count prior).work ≤
      count * (3 + budget body + 3*(3+resources.stateSlots)) := by
  induction count generalizing prior with
  | zero => simp [optionalLoopCost,optionalLoop]
  | succ count ih =>
    unfold optionalLoopCost optionalLoop
    obtain ⟨same,spent⟩ := optional_step_cost_contract measured build resources budget contract body prior
    have firstBound : (optionalStepCost measured resources body prior).work ≤
        3 + budget body + 3*(3+resources.stateSlots) := by omega
    have combined := bind_cost_contract _ _ _ _ same firstBound (fun value _ => ih value)
    exact ⟨combined.1,by rw [Nat.succ_mul,Nat.add_comm]; exact combined.2⟩

end RegexRel.RustCostedBuilderOptionalRepeat
