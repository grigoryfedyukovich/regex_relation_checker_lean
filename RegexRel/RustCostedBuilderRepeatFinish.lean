module

public import RegexRel.RustCostedBuilderBoundedRepeat
public import RegexRel.RustNfaBuilderUnboundedRepeat

@[expose] public section

namespace RegexRel.RustCostedBuilderRepeatFinish

open RustAstAdapter (Expr)
open RustNfaArena RustNfaBuilderPrimitives
open RustNfaBuilderLists (Builder)
open RustNfaBuilderBoundedRepeat (RepeatOutput)
open RustNfaBuilderUnboundedRepeat (finish)
open RustCostedExecution (Metered)
open RustCostedBuilderAtoms (allocateCost epsilonCost)
open RustCostedBuilderConcat (MeteredBuilder ChildCostContract)
open RustCostedBuilderOptionalRepeat (bindCost)

private theorem costed_bind {α β : Type} (work : Metered (Option α)) (rest : α → Metered (Option β))
    (plain : Option α) (plainRest : α → Option β) {firstCost nextCost : Nat}
    (exactFirst : work.result = plain) (firstBound : work.work ≤ firstCost)
    (exactRest : ∀ value, plain = some value →
      (rest value).result = plainRest value ∧ (rest value).work ≤ nextCost) :
    (bindCost work rest).result = plain.bind plainRest ∧
      (bindCost work rest).work ≤ firstCost + nextCost := by
  cases firstResult : work.result with
  | none =>
    have failed := exactFirst.symm.trans firstResult
    exact ⟨by simp [bindCost,firstResult,failed],by simp only [bindCost,firstResult]; omega⟩
  | some value =>
    have succeeded := exactFirst.symm.trans firstResult
    obtain ⟨same,bound⟩ := exactRest value succeeded
    exact ⟨by simp [bindCost,firstResult,succeeded,same],by simp only [bindCost,firstResult]; omega⟩

/-- One short ordered list of links models either finish branch. Each
link consults the same current arena size, preserved by successful links. -/
def linkSequenceCost (resources : Resources) :
    Arena → List (Nat × Nat) → Metered (Option Arena)
  | arena, [] => ⟨some arena,0⟩
  | arena, (sourceId,targetId)::remaining =>
    bindCost (epsilonCost resources arena sourceId targetId) fun after => linkSequenceCost resources after remaining

def linkSequence (resources : Resources) : Arena → List (Nat × Nat) → Option Arena
  | arena, [] => some arena
  | arena, (sourceId,targetId)::remaining => do
    let after ← appendEpsilon resources arena sourceId targetId
    linkSequence resources after remaining

theorem link_sequence_cost_contract (resources : Resources) (arena : Arena) (pairs : List (Nat × Nat))
    (fits : arena.length ≤ resources.stateSlots) :
    (linkSequenceCost resources arena pairs).result = linkSequence resources arena pairs ∧
    (linkSequenceCost resources arena pairs).work ≤ pairs.length*(3+resources.stateSlots) := by
  induction pairs generalizing arena with
  | nil => simp [linkSequenceCost,linkSequence]
  | cons pair pairs ih =>
    obtain ⟨sourceId,targetId⟩ := pair
    have bound : (epsilonCost resources arena sourceId targetId).work ≤ 3+resources.stateSlots := by
      exact Nat.add_le_add_left fits _
    have result := costed_bind (epsilonCost resources arena sourceId targetId)
      (fun new => linkSequenceCost resources new pairs) (appendEpsilon resources arena sourceId targetId)
      (fun new => linkSequence resources new pairs) rfl bound (fun after accepted => by
        obtain ⟨_,_,_,_,length,_⟩ := epsilon_effect accepted
        exact ih after (by simpa [length] using fits))
    refine ⟨result.1,?_⟩
    simp only [List.length_cons,Nat.succ_mul]
    exact Nat.add_comm _ _ ▸ result.2

def positiveLinks (prior : Nfa) (loopEnd entry exit : Nat) : List (Nat × Nat) :=
  [(prior.accept,loopEnd),(exit,entry)]

def zeroLinks (prior copy : Nfa) (loopEnd : Nat) : List (Nat × Nat) :=
  [(prior.accept,loopEnd),(prior.accept,copy.start),(copy.accept,loopEnd),(copy.accept,copy.start)]

def repeatFinishCost (measured : MeteredBuilder) (resources : Resources) (body : Expr)
    (prior : RepeatOutput) : Metered (Option Nfa) :=
  bindCost (allocateCost resources prior.output.states) fun (loopEnd,fresh) =>
    match prior.lastRequired with
    | some last => bindCost
        (linkSequenceCost resources fresh (positiveLinks prior.output loopEnd last.entry last.exit))
        (fun states => ⟨some ⟨states,prior.output.start,loopEnd⟩,0⟩)
    | none => bindCost (measured resources fresh body) fun copy =>
        bindCost (linkSequenceCost resources copy.states (zeroLinks prior.output copy loopEnd))
          (fun states => ⟨some ⟨states,prior.output.start,loopEnd⟩,0⟩)

private theorem finish_links_cost (resources : Resources) (arena : Arena) (pairs : List (Nat × Nat))
    (start stop : Nat) (fits : arena.length ≤ resources.stateSlots) :
    (bindCost (linkSequenceCost resources arena pairs) (fun states =>
      (⟨some (⟨states,start,stop⟩ : Nfa),0⟩ : Metered (Option Nfa)))).result =
      (linkSequence resources arena pairs).map (fun states => ⟨states,start,stop⟩) ∧
    (bindCost (linkSequenceCost resources arena pairs) (fun states =>
      (⟨some (⟨states,start,stop⟩ : Nfa),0⟩ : Metered (Option Nfa)))).work ≤
       pairs.length*(3+resources.stateSlots) := by
  obtain ⟨same,bound⟩ := link_sequence_cost_contract resources arena pairs fits
  let next (states : Arena) : Metered (Option Nfa) := ⟨some ⟨states,start,stop⟩,0⟩
  let plain (states : Arena) : Option Nfa := some ⟨states,start,stop⟩
  have composed := costed_bind (linkSequenceCost resources arena pairs) next
    (linkSequence resources arena pairs) plain same bound
    (nextCost := 0) (fun _ _ => ⟨rfl,Nat.zero_le 0⟩)
  exact ⟨by simpa [Option.map_eq_bind,next,plain] using composed.1,by simpa [next] using composed.2⟩

theorem repeat_finish_cost_contract (measured : MeteredBuilder) (build : Builder)
    (resources : Resources) (budget : Expr → Nat)
    (contract : ChildCostContract measured build resources budget)
    (body : Expr) (prior : RepeatOutput) :
    (repeatFinishCost measured resources body prior).result = finish build resources body prior ∧
    (repeatFinishCost measured resources body prior).work ≤
      3+ (if prior.lastRequired.isSome then 2*(3+resources.stateSlots)
          else budget body+4*(3+resources.stateSlots)) := by
  unfold repeatFinishCost finish
  refine costed_bind _ _ _ _ rfl (Nat.le_refl 3) ?_
  rintro ⟨loopEnd,fresh⟩ allocated
  cases last : prior.lastRequired with
  | some fragment =>
    have fits : fresh.length ≤ resources.stateSlots := by
      unfold allocate at allocated
      split at allocated
      · rename_i room
        have exactFresh := (Prod.mk.inj (Option.some.inj allocated)).2
        rw [← exactFresh, List.length_append, List.length_singleton]
        omega
      · cases allocated
    have links := finish_links_cost resources fresh (positiveLinks prior.output loopEnd fragment.entry fragment.exit)
      prior.output.start loopEnd fits
    exact ⟨by simpa [last,positiveLinks,linkSequence,Option.map_eq_bind,Option.bind_assoc] using links.1,
      by simpa [last,positiveLinks] using links.2⟩
  | none =>
    obtain ⟨same,spent,fits⟩ := contract fresh body
    let next (copy : Nfa) := bindCost (linkSequenceCost resources copy.states (zeroLinks prior.output copy loopEnd))
      (fun states => (⟨some (⟨states,prior.output.start,loopEnd⟩ : Nfa),0⟩ : Metered (Option Nfa)))
    let plain (copy : Nfa) := (linkSequence resources copy.states (zeroLinks prior.output copy loopEnd)).map
      (fun states => (⟨states,prior.output.start,loopEnd⟩ : Nfa))
    have finishCost := costed_bind (measured resources fresh body) next (build resources fresh body) plain same spent
      (nextCost := 4*(3+resources.stateSlots)) (fun copy accepted => by
        have proof := finish_links_cost resources copy.states (zeroLinks prior.output copy loopEnd)
          prior.output.start loopEnd (fits copy accepted)
        simpa [next,plain,zeroLinks] using proof)
    exact ⟨by simpa [last,zeroLinks,linkSequence,Option.map_eq_bind,Option.bind_assoc,next,plain] using finishCost.1,
      by simpa [last,zeroLinks,next] using finishCost.2⟩

end RegexRel.RustCostedBuilderRepeatFinish
