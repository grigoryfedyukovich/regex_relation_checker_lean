module

public import RegexRel.RustCostedBuilderConcat

@[expose] public section

namespace RegexRel.RustCostedBuilderAlternation

open RustAstAdapter (Expr)
open RustNfaArena (Arena Resources Nfa)
open RustNfaBuilderPrimitives (allocate appendEpsilon epsilon_effect)
open RustNfaBuilderLists (Builder altTail altChildren total)
open RustCostedExecution (Metered)
open RustCostedBuilderAtoms (allocateCost epsilonCost)
open RustCostedBuilderConcat (MeteredBuilder ChildCostContract)

def altTailCost (build : MeteredBuilder) (resources : Resources) :
    Nfa → List Expr → Metered (Option Nfa)
  | shared, [] => ⟨some shared,0⟩
  | shared, child::rest =>
    let branch := build resources shared.states child
    match branch.result with
    | none => ⟨none,branch.work⟩
    | some output =>
      let entry := epsilonCost resources output.states shared.start output.start
      match entry.result with
      | none => ⟨none,branch.work+entry.work⟩
      | some entered =>
        let exit := epsilonCost resources entered output.accept shared.accept
        match exit.result with
        | none => ⟨none,branch.work+entry.work+exit.work⟩
        | some states =>
          let remaining := altTailCost build resources ⟨states,shared.start,shared.accept⟩ rest
          ⟨remaining.result,branch.work+entry.work+exit.work+remaining.work⟩

def altChildrenCost (build : MeteredBuilder) (resources : Resources) (arena : Arena)
    (children : List Expr) : Metered (Option Nfa) :=
  let first := allocateCost resources arena
  match first.result with
  | none => ⟨none,first.work⟩
  | some (entry,a) =>
    let second := allocateCost resources a
    match second.result with
    | none => ⟨none,first.work+second.work⟩
    | some (exit,pair) =>
      let branches := altTailCost build resources ⟨pair,entry,exit⟩ children
      ⟨branches.result,first.work+second.work+branches.work⟩

theorem alt_tail_cost_contract (measured : MeteredBuilder) (build : Builder) (resources : Resources)
    (budget : Expr → Nat) (contract : ChildCostContract measured build resources budget)
    (shared : Nfa) (children : List Expr) :
    (altTailCost measured resources shared children).result = altTail build resources shared children ∧
    (altTailCost measured resources shared children).work ≤
      total budget children + children.length*(2*(3+resources.stateSlots)) := by
  induction children generalizing shared with
  | nil => simp [altTailCost,altTail]
  | cons child rest ih =>
    obtain ⟨exactChild,cost,fits⟩ := contract shared.states child
    have tailNonnegative : 0 ≤ total budget rest + rest.length*(2*(3+resources.stateSlots)) := Nat.zero_le _
    cases computed : (measured resources shared.states child).result with
    | none =>
      have failed := exactChild.symm.trans computed
      constructor
      · simp [altTailCost,altTail,computed,failed]
      · simp only [altTailCost,computed,RustNfaBuilderLists.total_cons,List.length_cons]
        rw [Nat.succ_mul]
        omega
    | some output =>
      have built := exactChild.symm.trans computed
      have room := fits output built
      cases entry : appendEpsilon resources output.states shared.start output.start with
      | none =>
        constructor
        · simp [altTailCost,altTail,computed,built,epsilonCost,entry]
        · simp only [altTailCost,computed,epsilonCost,entry,RustNfaBuilderLists.total_cons,List.length_cons]
          rw [Nat.succ_mul]
          omega
      | some entered =>
        obtain ⟨_,_,_,_,sameLength,_⟩ := epsilon_effect entry
        cases exit : appendEpsilon resources entered output.accept shared.accept with
        | none =>
          constructor
          · simp [altTailCost,altTail,computed,built,epsilonCost,entry,exit]
          · simp only [altTailCost,computed,epsilonCost,entry,exit,RustNfaBuilderLists.total_cons,List.length_cons]
            rw [Nat.succ_mul]
            omega
        | some finished =>
          obtain ⟨exactTail,tailCost⟩ := ih ⟨finished,shared.start,shared.accept⟩
          constructor
          · simp [altTailCost,altTail,computed,built,epsilonCost,entry,exit,exactTail]
          · simp only [altTailCost,computed,epsilonCost,entry,exit,RustNfaBuilderLists.total_cons,List.length_cons]
            rw [Nat.succ_mul]
            omega

/-- Allocate the common endpoints once, then charge at most two
guarded epsilon links per child, including all early refusals. -/
theorem alt_children_cost_contract (measured : MeteredBuilder) (build : Builder) (resources : Resources)
    (budget : Expr → Nat) (contract : ChildCostContract measured build resources budget)
    (arena : Arena) (children : List Expr) :
    (altChildrenCost measured resources arena children).result = altChildren build resources arena children ∧
    (altChildrenCost measured resources arena children).work ≤
      6 + total budget children + children.length*(2*(3+resources.stateSlots)) := by
  cases first : allocate resources arena with
  | none =>
    simp [altChildrenCost,altChildren,allocateCost,first]
    omega
  | some entryPair =>
    obtain ⟨entry,a⟩ := entryPair
    cases second : allocate resources a with
    | none =>
      simp [altChildrenCost,altChildren,allocateCost,first,second]
      omega
    | some exitPair =>
      obtain ⟨exit,pair⟩ := exitPair
      obtain ⟨same,cost⟩ := alt_tail_cost_contract measured build resources budget contract
        ⟨pair,entry,exit⟩ children
      constructor
      · simp [altChildrenCost,altChildren,allocateCost,first,second,same]
      · simp only [altChildrenCost,allocateCost,first,second]
        omega

end RegexRel.RustCostedBuilderAlternation
