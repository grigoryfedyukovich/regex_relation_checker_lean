module

public import RegexRel.RustCostedBuilderAtoms

@[expose] public section

namespace RegexRel.RustCostedBuilderConcat

open RustAstAdapter (Expr)
open RustNfaArena (Arena Resources Nfa)
open RustNfaBuilderPrimitives (appendEpsilon)
open RustNfaBuilderLists (Builder concatTail concatChildren total)
open RustCostedExecution (Metered)
open RustCostedBuilderAtoms (atomCost epsilonCost atom_cost_contract labelWidth)

abbrev MeteredBuilder := Resources → Arena → Expr → Metered (Option Nfa)

/-- The next child is built before any link. Failure stops the
concatenation at the same child or epsilon write as the unmetered model. -/
def concatTailCost (build : MeteredBuilder) (resources : Resources) :
    Nfa → List Expr → Metered (Option Nfa)
  | prior, [] => ⟨some prior,0⟩
  | prior, child::rest =>
    let fragment := build resources prior.states child
    match fragment.result with
    | none => ⟨none,fragment.work⟩
    | some output =>
      let linked := epsilonCost resources output.states prior.accept output.start
      match linked.result with
      | none => ⟨none,fragment.work+linked.work⟩
      | some states =>
        let remaining := concatTailCost build resources ⟨states,prior.start,output.accept⟩ rest
        ⟨remaining.result,fragment.work+linked.work+remaining.work⟩

def concatChildrenCost (build : MeteredBuilder) (resources : Resources) (arena : Arena) :
    List Expr → Metered (Option Nfa)
  | [] => atomCost resources arena .epsilon
  | first::rest =>
    let fragment := build resources arena first
    match fragment.result with
    | none => ⟨none,fragment.work⟩
    | some output =>
      let remaining := concatTailCost build resources output rest
      ⟨remaining.result,fragment.work+remaining.work⟩

def ChildCostContract (measured : MeteredBuilder) (build : Builder) (resources : Resources)
    (budget : Expr → Nat) : Prop :=
  ∀ before child, (measured resources before child).result = build resources before child ∧
    (measured resources before child).work ≤ budget child ∧
    ∀ output, build resources before child = some output → output.states.length ≤ resources.stateSlots

theorem concat_tail_cost_contract (measured : MeteredBuilder) (build : Builder) (resources : Resources)
    (budget : Expr → Nat) (contract : ChildCostContract measured build resources budget)
    (prior : Nfa) (children : List Expr) :
    (concatTailCost measured resources prior children).result = concatTail build resources prior children ∧
    (concatTailCost measured resources prior children).work ≤
      total budget children + children.length*(3+resources.stateSlots) := by
  induction children generalizing prior with
  | nil => simp [concatTailCost,concatTail]
  | cons child rest ih =>
    obtain ⟨exactChild,buildCost,fits⟩ := contract prior.states child
    cases made : (measured resources prior.states child).result with
    | none =>
      have refused := exactChild.symm.trans made
      constructor
      · simp [concatTailCost,concatTail,made,refused]
      · simp only [concatTailCost,made,RustNfaBuilderLists.total_cons,List.length_cons]
        rw [Nat.succ_mul]
        omega
    | some output =>
      have built := exactChild.symm.trans made
      have size := fits output built
      cases linked : appendEpsilon resources output.states prior.accept output.start with
      | none =>
        constructor
        · simp [concatTailCost,concatTail,made,built,epsilonCost,linked]
        · simp only [concatTailCost,made,epsilonCost,linked,RustNfaBuilderLists.total_cons,List.length_cons]
          rw [Nat.succ_mul]
          omega
      | some states =>
        obtain ⟨exactRest,restCost⟩ := ih ⟨states,prior.start,output.accept⟩
        constructor
        · simp [concatTailCost,concatTail,made,built,epsilonCost,linked,exactRest]
        · simp only [concatTailCost,made,epsilonCost,linked,RustNfaBuilderLists.total_cons,List.length_cons]
          rw [Nat.succ_mul]
          omega

/-- Compose child budgets and the intervening epsilon writes. The
bound also accounts for the separate empty-concatenation atom. -/
theorem concat_children_cost_contract (measured : MeteredBuilder) (build : Builder) (resources : Resources)
    (budget : Expr → Nat) (contract : ChildCostContract measured build resources budget)
    (arena : Arena) (children : List Expr) :
    (concatChildrenCost measured resources arena children).result = concatChildren build resources arena children ∧
    (concatChildrenCost measured resources arena children).work ≤
      12+arena.length+total budget children+(children.length-1)*(3+resources.stateSlots) := by
  cases children with
  | nil =>
    simpa [concatChildrenCost,concatChildren,labelWidth] using atom_cost_contract resources arena .epsilon
  | cons first rest =>
    obtain ⟨exactFirst,firstCost,_⟩ := contract arena first
    cases made : (measured resources arena first).result with
    | none =>
      have refused := exactFirst.symm.trans made
      constructor
      · simp [concatChildrenCost,concatChildren,made,refused]
      · simp only [concatChildrenCost,made,RustNfaBuilderLists.total_cons]
        omega
    | some output =>
      have built := exactFirst.symm.trans made
      obtain ⟨exactTail,tailCost⟩ := concat_tail_cost_contract measured build resources budget contract output rest
      constructor
      · simp [concatChildrenCost,concatChildren,made,built,exactTail]
      · simp only [concatChildrenCost,made,RustNfaBuilderLists.total_cons,List.length_cons,Nat.add_sub_cancel]
        omega

end RegexRel.RustCostedBuilderConcat
