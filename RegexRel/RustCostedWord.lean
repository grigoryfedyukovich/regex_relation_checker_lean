module

public import RegexRel.RustCostedTransition

@[expose] public section

namespace RegexRel.RustCostedWord

open RustNfaArena (Nfa NfaWF Resources)
open RustNfaSubset (Canonical closureSubset enumerateMarks)
open RustCostedExecution (Metered)
open RustCostedClosure (closureMarksCost closure_marks_cost_contract)
open RustCostedTransition (transitionCost admitted_transition_cost_bound)
open RustNfaStep (startSubset step runFrom runWord)

def startCost (nfa : Nfa) (capacity : Nat) : Metered (Option (List Nat)) :=
  let closed := closureMarksCost nfa capacity [nfa.start]
  match closed.result with
  | none => ⟨none,closed.work⟩
  | some marks => ⟨some (enumerateMarks marks),closed.work+marks.length⟩

theorem admitted_start_cost_bound {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (capacity maxEpsilon : Nat) (space : nfa.states.length ≤ capacity)
    (epsilonLimit : ∀ row ∈ nfa.states, row.epsilon.length ≤ maxEpsilon) :
    (startCost nfa capacity).result = startSubset nfa capacity ∧
    (startCost nfa capacity).work ≤ 2*nfa.states.length+2+nfa.states.length*(2+maxEpsilon) := by
  obtain ⟨marks,observed,length,_⟩ := RustNfaClosure.closure_marks_contract resources nfa wf capacity space
    [nfa.start] (by simpa using wf.startValid)
  obtain ⟨exactMarks,cost⟩ := closure_marks_cost_contract nfa capacity [nfa.start] maxEpsilon epsilonLimit
  have found := exactMarks.trans observed
  constructor
  · simp [startCost,found,startSubset,closureSubset,observed]
  · simp only [startCost,found,length]
    simp only [List.length_singleton] at cost
    omega

def runFromCost (nfa : Nfa) (capacity : Nat) : List Scalar → List Nat → Metered (Option (List Nat))
  | [], subset => ⟨some subset,0⟩
  | letter::rest, subset =>
    let moved := transitionCost nfa capacity subset letter
    match moved.result with
    | none => ⟨none,moved.work⟩
    | some next =>
      let later := runFromCost nfa capacity rest next
      ⟨later.result,moved.work+later.work⟩

def wordCost (nfa : Nfa) (capacity : Nat) (word : List Scalar) : Metered (Option (List Nat)) :=
  let start := startCost nfa capacity
  match start.result with
  | none => ⟨none,start.work⟩
  | some subset =>
    let run := runFromCost nfa capacity word subset
    ⟨run.result,start.work+run.work⟩

def letterBudget (states maxTransitions maxIntervals maxEpsilon : Nat) : Nat :=
  states*(1+maxTransitions*(2*maxIntervals+2)) + (5*states+1+states*(2+maxEpsilon))

theorem admitted_run_cost_bound {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (capacity : Nat) (space : nfa.states.length ≤ capacity) (word : List Scalar) (subset : List Nat)
    (valid : Canonical nfa.states.length subset) (maxTransitions maxIntervals maxEpsilon : Nat)
    (transitionLimits : ∀ row ∈ nfa.states, row.transitions.length ≤ maxTransitions ∧
      ∀ edge ∈ row.transitions, edge.label.val.length ≤ maxIntervals)
    (epsilonLimit : ∀ row ∈ nfa.states, row.epsilon.length ≤ maxEpsilon) :
    (runFromCost nfa capacity word subset).result = runFrom nfa capacity word subset ∧
    (runFromCost nfa capacity word subset).work ≤
      word.length * letterBudget nfa.states.length maxTransitions maxIntervals maxEpsilon := by
  induction word generalizing subset with
  | nil => simp [runFromCost,runFrom]
  | cons letter rest ih =>
    obtain ⟨_,next,moved,canonical,_,_⟩ := RustNfaStep.step_contract wf capacity space subset letter valid
    obtain ⟨exactStep,oneStep⟩ := admitted_transition_cost_bound wf capacity space subset letter valid
      maxTransitions maxIntervals maxEpsilon transitionLimits epsilonLimit
    have found := exactStep.trans moved
    have included : subset ⊆ List.range nfa.states.length :=
      fun id member => List.mem_range.mpr (valid.2 id member)
    have length : subset.length ≤ nfa.states.length := by
      simpa only [List.length_range] using valid.1.nodup.length_le_of_subset included
    have edgeCost := Nat.mul_le_mul_right (1+maxTransitions*(2*maxIntervals+2)) length
    have bounded : (transitionCost nfa capacity subset letter).work ≤
        letterBudget nfa.states.length maxTransitions maxIntervals maxEpsilon := by
      unfold letterBudget
      omega
    obtain ⟨exactRest,restCost⟩ := ih next canonical
    constructor
    · simp [runFromCost,runFrom,found,moved,exactRest]
    · simp only [runFromCost,found,List.length_cons]
      rw [Nat.succ_mul]
      omega

/-- Account for the start closure and every canonical transition in the
input word with a single bound linear in the word length. -/
theorem admitted_word_cost_bound {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (capacity : Nat) (space : nfa.states.length ≤ capacity) (word : List Scalar)
    (maxTransitions maxIntervals maxEpsilon : Nat)
    (transitionLimits : ∀ row ∈ nfa.states, row.transitions.length ≤ maxTransitions ∧
      ∀ edge ∈ row.transitions, edge.label.val.length ≤ maxIntervals)
    (epsilonLimit : ∀ row ∈ nfa.states, row.epsilon.length ≤ maxEpsilon) :
    let states := nfa.states.length
    (wordCost nfa capacity word).result = runWord nfa capacity word ∧
    (wordCost nfa capacity word).work ≤
      (2*states+2+states*(2+maxEpsilon)) + word.length*letterBudget states maxTransitions maxIntervals maxEpsilon := by
  obtain ⟨start,started,canonical,_⟩ := RustNfaStep.startSubset_contract wf capacity space
  obtain ⟨exactStart,setupCost⟩ := admitted_start_cost_bound wf capacity maxEpsilon space epsilonLimit
  obtain ⟨exactRun,runCost⟩ := admitted_run_cost_bound wf capacity space word start canonical
    maxTransitions maxIntervals maxEpsilon transitionLimits epsilonLimit
  have computed := exactStart.trans started
  constructor
  · simp [wordCost,runWord,computed,started,exactRun]
  · simp only [wordCost,computed]
    omega

end RegexRel.RustCostedWord
