module

public import RegexRel.RustCostedWord

@[expose] public section

namespace RegexRel.RustCostedAcceptance

open RustNfaArena (Nfa NfaWF Resources)
open RustNfaSubset (Canonical checkedLoop checkedSearch accepting)
open RustCostedExecution (Metered)
open RustCostedTransition (transitionCost admitted_transition_cost_bound)
open RustCostedWord (startCost admitted_start_cost_bound letterBudget)
open RustNfaStep (startSubset step matchesFrom)

def loopCost (ids : List Nat) (target base size : Nat) : Metered (Option Nat) :=
  if _large : 1 < size then
    match ids[base + size/2]? with
    | none => ⟨none,1⟩
    | some key =>
      let next := if compare key target = .gt then base else base + size/2
      let later := loopCost ids target next (size-size/2)
      ⟨later.result,2+later.work⟩
  else ⟨some base,0⟩
termination_by size
decreasing_by exact RustBinarySearch.remaining_lt _large

/-- Charge the midpoint read and comparison at each iteration. The
bound also covers admission failures in the list-backed model. -/
theorem loop_cost_exact (ids : List Nat) (target base size : Nat) :
    (loopCost ids target base size).result = checkedLoop ids target base size ∧
    (loopCost ids target base size).work ≤ 2*size := by
  induction size using Nat.strong_induction_on generalizing base with
  | ind size ih =>
    by_cases large : 1 < size
    · rw [loopCost,checkedLoop]
      simp only [large,↓reduceDIte]
      cases read : ids[base + size/2]? with
      | none => simp; omega
      | some key =>
        let next := if compare key target = .gt then base else base+size/2
        obtain ⟨exactLater,bounded⟩ := ih _ (RustBinarySearch.remaining_lt large) next
        have shrinks := RustBinarySearch.remaining_lt large
        refine ⟨by simpa [read,next] using exactLater,?_⟩
        change 2 + (loopCost ids target next (size-size/2)).work ≤ 2*size
        omega
    · rw [loopCost,checkedLoop]
      simp [large]

def searchCost (ids : List Nat) (target : Nat) : Metered (Option (Except Nat Nat)) :=
  if ids.isEmpty then ⟨some (.error 0),0⟩ else
    let looked := loopCost ids target 0 ids.length
    match looked.result with
    | none => ⟨none,looked.work⟩
    | some position =>
      match ids[position]? with
      | none => ⟨none,looked.work+1⟩
      | some key =>
        let relation := compare key target
        let answer := if relation = .eq then Except.ok (ε := Nat) position
          else .error (position + if relation = .lt then 1 else 0)
        ⟨some answer,looked.work+2⟩

theorem search_cost_exact (ids : List Nat) (target : Nat) :
    (searchCost ids target).result = checkedSearch ids target ∧
    (searchCost ids target).work ≤ 2*ids.length+2 := by
  obtain ⟨same,cost⟩ := loop_cost_exact ids target 0 ids.length
  unfold searchCost checkedSearch
  split
  · simp
  · rw [← same]
    cases found : (loopCost ids target 0 ids.length).result with
    | none =>
      constructor
      · simp [found]
      · simp only [found]
        omega
    | some position =>
      cases key : ids[position]? with
      | none =>
        constructor
        · simp [found,key]
        · simp only [found,key]
          omega
      | some value =>
        constructor
        · simp [found,key]
          split <;> rfl
        · simp only [found,key]
          omega

def acceptingCost (nfa : Nfa) (subset : List Nat) : Metered (Option Bool) :=
  let searched := searchCost subset nfa.accept
  ⟨searched.result.map (fun answer => match answer with | .ok _ => true | .error _ => false),searched.work⟩

def matchesFromCost (nfa : Nfa) (capacity : Nat) : List Scalar → List Nat → Metered (Option Bool)
  | [], subset => acceptingCost nfa subset
  | letter::rest, subset =>
    let moved := transitionCost nfa capacity subset letter
    match moved.result with
    | none => ⟨none,moved.work⟩
    | some [] => ⟨some false,moved.work⟩
    | some (first::tail) =>
      let later := matchesFromCost nfa capacity rest (first::tail)
      ⟨later.result,moved.work+later.work⟩

def matchesCost (nfa : Nfa) (capacity : Nat) (word : List Scalar) : Metered (Option Bool) :=
  let entered := startCost nfa capacity
  match entered.result with
  | none => ⟨none,entered.work⟩
  | some subset =>
    let decided := matchesFromCost nfa capacity word subset
    ⟨decided.result,entered.work+decided.work⟩

private theorem canonical_length {states : Nat} {subset : List Nat}
    (canonical : Canonical states subset) : subset.length ≤ states := by
  have contained : subset ⊆ List.range states :=
    fun id listed => List.mem_range.mpr (canonical.2 id listed)
  simpa only [List.length_range] using canonical.1.nodup.length_le_of_subset contained

theorem admitted_matching_suffix_cost {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (capacity : Nat) (space : nfa.states.length ≤ capacity) (word : List Scalar) (subset : List Nat)
    (valid : Canonical nfa.states.length subset) (maxTransitions maxIntervals maxEpsilon : Nat)
    (transitionLimits : ∀ row ∈ nfa.states, row.transitions.length ≤ maxTransitions ∧
      ∀ edge ∈ row.transitions, edge.label.val.length ≤ maxIntervals)
    (epsilonLimit : ∀ row ∈ nfa.states, row.epsilon.length ≤ maxEpsilon) :
    (matchesFromCost nfa capacity word subset).result = matchesFrom nfa capacity word subset ∧
    (matchesFromCost nfa capacity word subset).work ≤
      word.length*letterBudget nfa.states.length maxTransitions maxIntervals maxEpsilon + (2*nfa.states.length+2) := by
  induction word generalizing subset with
  | nil =>
    obtain ⟨same,cost⟩ := search_cost_exact subset nfa.accept
    have length := canonical_length valid
    constructor
    · simp only [matchesFromCost,matchesFrom,acceptingCost,accepting,same]
      rfl
    · simp only [matchesFromCost,acceptingCost,List.length_nil,Nat.zero_mul,Nat.zero_add]
      omega
  | cons letter rest ih =>
    obtain ⟨_,next,moved,ordered,_,_⟩ := RustNfaStep.step_contract wf capacity space subset letter valid
    obtain ⟨exactStep,oneStep⟩ := admitted_transition_cost_bound wf capacity space subset letter valid
      maxTransitions maxIntervals maxEpsilon transitionLimits epsilonLimit
    have found := exactStep.trans moved
    have edgeCost := Nat.mul_le_mul_right (1+maxTransitions*(2*maxIntervals+2)) (canonical_length valid)
    have bounded : (transitionCost nfa capacity subset letter).work ≤
        letterBudget nfa.states.length maxTransitions maxIntervals maxEpsilon := by
      unfold letterBudget
      omega
    cases next with
    | nil =>
      constructor
      · simp [matchesFromCost,matchesFrom,found,moved]
      · simp only [matchesFromCost,found,List.length_cons]
        rw [Nat.succ_mul]
        omega
    | cons first tail =>
      obtain ⟨exactRest,restCost⟩ := ih (first::tail) ordered
      constructor
      · simp [matchesFromCost,matchesFrom,found,moved,exactRest]
      · simp only [matchesFromCost,found,List.length_cons]
        rw [Nat.succ_mul]
        omega

theorem admitted_matching_cost {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (capacity : Nat) (space : nfa.states.length ≤ capacity) (word : List Scalar)
    (maxTransitions maxIntervals maxEpsilon : Nat)
    (transitionLimits : ∀ row ∈ nfa.states, row.transitions.length ≤ maxTransitions ∧
      ∀ edge ∈ row.transitions, edge.label.val.length ≤ maxIntervals)
    (epsilonLimit : ∀ row ∈ nfa.states, row.epsilon.length ≤ maxEpsilon) :
    let states := nfa.states.length
    (matchesCost nfa capacity word).result = RustNfaStep.«matches» nfa capacity word ∧
    (matchesCost nfa capacity word).work ≤
      (2*states+2+states*(2+maxEpsilon)) + word.length*letterBudget states maxTransitions maxIntervals maxEpsilon +
        (2*states+2) := by
  obtain ⟨start,started,canonical,_⟩ := RustNfaStep.startSubset_contract wf capacity space
  obtain ⟨exactStart,setupCost⟩ := admitted_start_cost_bound wf capacity maxEpsilon space epsilonLimit
  obtain ⟨exactRun,runCost⟩ := admitted_matching_suffix_cost wf capacity space word start canonical
    maxTransitions maxIntervals maxEpsilon transitionLimits epsilonLimit
  have computed := exactStart.trans started
  constructor
  · simp [matchesCost,RustNfaStep.«matches»,computed,started,exactRun]
  · simp only [matchesCost,computed]
    omega

end RegexRel.RustCostedAcceptance
