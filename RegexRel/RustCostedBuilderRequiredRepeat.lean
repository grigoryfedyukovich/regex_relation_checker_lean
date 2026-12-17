module

public import RegexRel.RustCostedBuilderAlternation
public import RegexRel.RustNfaBuilderBoundedRepeat

@[expose] public section

namespace RegexRel.RustCostedBuilderRequiredRepeat

open RustAstAdapter (Expr)
open RustNfaArena RustNfaBuilderPrimitives
open RustNfaBuilderLists (Builder)
open RustNfaBuilderBoundedRepeat (RepeatOutput requiredTracked)
open RustCostedExecution (Metered)
open RustCostedBuilderAtoms (epsilonCost)
open RustCostedBuilderConcat (MeteredBuilder ChildCostContract)

def requiredCost (build : MeteredBuilder) (resources : Resources) (body : Expr) :
    Nat → Nfa → Option RustNfaBuilderBoundedRepeat.Fragment → Metered (Option RepeatOutput)
  | 0, prior, last => ⟨some ⟨prior,last⟩,0⟩
  | count+1, prior, _ =>
    let copy := build resources prior.states body
    match copy.result with
    | none => ⟨none,copy.work⟩
    | some child =>
      let link := epsilonCost resources child.states prior.accept child.start
      match link.result with
      | none => ⟨none,copy.work+link.work⟩
      | some states =>
        let rest := requiredCost build resources body count ⟨states,prior.start,child.accept⟩
          (some ⟨child.start,child.accept⟩)
        ⟨rest.result,copy.work+link.work+rest.work⟩

/-- Each mandatory copy charges its child and one link. The result
retains exactly the last required fragment, including zero iterations. -/
theorem required_cost_contract (measured : MeteredBuilder) (build : Builder) (resources : Resources)
    (budget : Expr → Nat) (contract : ChildCostContract measured build resources budget)
    (body : Expr) (count : Nat) (prior : Nfa) (last : Option RustNfaBuilderBoundedRepeat.Fragment) :
    (requiredCost measured resources body count prior last).result =
      requiredTracked build resources body count prior last ∧
    (requiredCost measured resources body count prior last).work ≤
      count * (budget body + (3 + resources.stateSlots)) := by
  induction count generalizing prior last with
  | zero => simp [requiredCost,requiredTracked]
  | succ count ih =>
    obtain ⟨exactChild,cost,fits⟩ := contract prior.states body
    cases built : (measured resources prior.states body).result with
    | none =>
      have failed := exactChild.symm.trans built
      constructor
      · simp [requiredCost,requiredTracked,built,failed]
      · simp only [requiredCost,built,Nat.succ_mul]
        omega
    | some child =>
      have computed := exactChild.symm.trans built
      have room := fits child computed
      cases wired : appendEpsilon resources child.states prior.accept child.start with
      | none =>
        constructor
        · simp [requiredCost,requiredTracked,built,computed,epsilonCost,wired]
        · simp only [requiredCost,built,epsilonCost,wired,Nat.succ_mul]
          omega
      | some states =>
        obtain ⟨exactRest,costRest⟩ := ih ⟨states,prior.start,child.accept⟩ (some ⟨child.start,child.accept⟩)
        constructor
        · simp [requiredCost,requiredTracked,built,computed,epsilonCost,wired,exactRest]
        · simp only [requiredCost,built,epsilonCost,wired,Nat.succ_mul]
          omega

end RegexRel.RustCostedBuilderRequiredRepeat
