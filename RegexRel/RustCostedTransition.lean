module

public import RegexRel.RustCostedClosure
public import RegexRel.RustNfaStep

@[expose] public section

namespace RegexRel.RustCostedTransition

open RustNfaArena (Nfa NfaWF Resources State Transition readState)
open RustNfaClosure (Worklist initial mark)
open RustCostedExecution (Metered)
open RustCostedRepresentatives (containsCost contains_contract)
open RustCostedClosure (closureMarksCost closure_marks_cost_contract)
open RustNfaStep (labelMatches collectRow collectRows targets)
open RustNfaSubset (Canonical enumerateMarks)

/-- Test the exact numeric transition label. Charge one mark attempt only
when the label matches, including a refused mark. -/
def collectRowCost (capacity : Nat) (scalar : Scalar) : List Transition → Worklist → Metered (Option Worklist)
  | [], work => ⟨some work,0⟩
  | edge::rest, work =>
    let tested := containsCost edge.label.val scalar.val
    if tested.result then
      match mark capacity edge.target work with
      | none => ⟨none,tested.work+1⟩
      | some next =>
        let later := collectRowCost capacity scalar rest next
        ⟨later.result,tested.work+1+later.work⟩
    else
      let later := collectRowCost capacity scalar rest work
      ⟨later.result,tested.work+later.work⟩

theorem collect_row_cost_contract (capacity : Nat) (scalar : Scalar) (edges : List Transition)
    (work : Worklist) (maxIntervals : Nat)
    (bounded : ∀ edge ∈ edges, edge.label.val.length ≤ maxIntervals) :
    (collectRowCost capacity scalar edges work).result = collectRow capacity scalar edges work ∧
    (collectRowCost capacity scalar edges work).work ≤ edges.length*(2*maxIntervals+2) := by
  induction edges generalizing work with
  | nil => simp [collectRowCost,collectRow]
  | cons edge rest ih =>
    have exactTest : (containsCost edge.label.val scalar.val).result = labelMatches scalar edge :=
      (contains_contract edge.label.val scalar.val).1
    have testCost := (contains_contract edge.label.val scalar.val).2
    have labelBound := bounded edge List.mem_cons_self
    have later (next : Worklist) := ih next (fun item listed =>
      bounded item (List.mem_cons_of_mem _ listed))
    cases agrees : labelMatches scalar edge with
    | false =>
      obtain ⟨same,tailBound⟩ := later work
      constructor
      · simp [collectRowCost,collectRow,exactTest,agrees,same]
      · simp only [collectRowCost,exactTest,agrees,Bool.false_eq_true,ite_false,List.length_cons]
        rw [Nat.succ_mul]
        omega
    | true =>
      cases passed : mark capacity edge.target work with
      | none =>
        constructor
        · simp [collectRowCost,collectRow,exactTest,agrees,passed]
        · simp only [collectRowCost,exactTest,agrees,ite_true,passed,List.length_cons]
          rw [Nat.succ_mul]
          omega
      | some next =>
        obtain ⟨same,tailBound⟩ := later next
        constructor
        · simp [collectRowCost,collectRow,exactTest,agrees,passed,same]
        · simp only [collectRowCost,exactTest,agrees,ite_true,passed,List.length_cons]
          rw [Nat.succ_mul]
          omega

def collectRowsCost (nfa : Nfa) (capacity : Nat) (scalar : Scalar) :
    List Nat → Worklist → Metered (Option Worklist)
  | [], work => ⟨some work,0⟩
  | origin::rest, work =>
    match readState nfa.states origin with
    | none => ⟨none,1⟩
    | some row =>
      let checked := collectRowCost capacity scalar row.transitions work
      match checked.result with
      | none => ⟨none,1+checked.work⟩
      | some next =>
        let later := collectRowsCost nfa capacity scalar rest next
        ⟨later.result,1+checked.work+later.work⟩

theorem collect_rows_cost_contract (nfa : Nfa) (capacity : Nat) (scalar : Scalar)
    (indices : List Nat) (work : Worklist) (maxTransitions maxIntervals : Nat)
    (bounded : ∀ row ∈ nfa.states, row.transitions.length ≤ maxTransitions ∧
      ∀ edge ∈ row.transitions, edge.label.val.length ≤ maxIntervals) :
    (collectRowsCost nfa capacity scalar indices work).result = collectRows nfa capacity scalar indices work ∧
    (collectRowsCost nfa capacity scalar indices work).work ≤ indices.length*(1+maxTransitions*(2*maxIntervals+2)) := by
  induction indices generalizing work with
  | nil => simp [collectRowsCost,collectRows]
  | cons origin rest ih =>
    cases read : readState nfa.states origin with
    | none =>
      constructor
      · simp [collectRowsCost,collectRows,read]
      · simp only [collectRowsCost,read,List.length_cons]
        rw [Nat.succ_mul]
        omega
    | some row =>
      obtain ⟨size,labels⟩ := bounded row (List.mem_of_getElem? read)
      obtain ⟨computed,cost⟩ := collect_row_cost_contract capacity scalar row.transitions work maxIntervals labels
      have bound := cost.trans (Nat.mul_le_mul_right _ size)
      cases seen : (collectRowCost capacity scalar row.transitions work).result with
      | none =>
        constructor
        · simp [collectRowsCost,collectRows,read,← computed,seen]
        · simp only [collectRowsCost,read,seen,List.length_cons]
          rw [Nat.succ_mul]
          omega
      | some next =>
        obtain ⟨same,tailBound⟩ := ih next
        constructor
        · simp [collectRowsCost,collectRows,read,← computed,seen,same]
        · simp only [collectRowsCost,read,seen,List.length_cons]
          rw [Nat.succ_mul]
          omega

def targetsCost (nfa : Nfa) (capacity : Nat) (scalar : Scalar) (indices : List Nat) : Metered (Option (List Nat)) :=
  let moved := collectRowsCost nfa capacity scalar indices (initial nfa.states.length)
  match moved.result with
  | none => ⟨none,nfa.states.length+moved.work⟩
  | some work =>
    ⟨some work.pending.reverse,nfa.states.length+moved.work+work.pending.length⟩

/-- Meter the complete logical transition, including target reversal and
the enumeration of closure marks. -/
def transitionCost (nfa : Nfa) (capacity : Nat) (indices : List Nat) (scalar : Scalar) : Metered (Option (List Nat)) :=
  let moved := targetsCost nfa capacity scalar indices
  match moved.result with
  | none => ⟨none,moved.work⟩
  | some seeds =>
    let closed := closureMarksCost nfa capacity seeds
    match closed.result with
    | none => ⟨none,moved.work+closed.work⟩
    | some marks => ⟨some (enumerateMarks marks),moved.work+closed.work+marks.length⟩

theorem admitted_transition_cost_bound {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (capacity : Nat) (space : nfa.states.length ≤ capacity) (indices : List Nat) (scalar : Scalar)
    (valid : Canonical nfa.states.length indices) (maxTransitions maxIntervals maxEpsilon : Nat)
    (transitionLimits : ∀ row ∈ nfa.states, row.transitions.length ≤ maxTransitions ∧
      ∀ edge ∈ row.transitions, edge.label.val.length ≤ maxIntervals)
    (epsilonLimit : ∀ row ∈ nfa.states, row.epsilon.length ≤ maxEpsilon) :
    let states := nfa.states.length
    (transitionCost nfa capacity indices scalar).result = RustNfaStep.step nfa capacity indices scalar ∧
    (transitionCost nfa capacity indices scalar).work ≤
      indices.length*(1+maxTransitions*(2*maxIntervals+2)) + (5*states+1+states*(2+maxEpsilon)) := by
  let collected := collectRowsCost nfa capacity scalar indices (initial nfa.states.length)
  obtain ⟨observed,collectBound⟩ :=
    collect_rows_cost_contract nfa capacity scalar indices (initial nfa.states.length) maxTransitions maxIntervals transitionLimits
  obtain ⟨seeds,seedsExact,unique,inRange,_⟩ := RustNfaStep.targets_contract wf capacity space scalar indices valid.2
  have seedBound : seeds.length ≤ nfa.states.length := by
    have subset : seeds ⊆ List.range nfa.states.length := fun id listed => List.mem_range.mpr (inRange id listed)
    simpa only [List.length_range] using unique.length_le_of_subset subset
  obtain ⟨marks,marksExact,markCount,_⟩ :=
    RustNfaClosure.closure_marks_contract resources nfa wf capacity space seeds inRange
  obtain ⟨closureExact,closureBound⟩ :=
    closure_marks_cost_contract nfa capacity seeds maxEpsilon epsilonLimit
  have matched : (closureMarksCost nfa capacity seeds).result = some marks := closureExact.trans marksExact
  have collectExact : collected.result = collectRows nfa capacity scalar indices (initial nfa.states.length) := observed
  have selected : ∃ work, collected.result = some work ∧ work.pending.reverse = seeds := by
    unfold targets at seedsExact
    rw [← collectExact] at seedsExact
    exact Option.map_eq_some_iff.mp seedsExact
  obtain ⟨work,ran,seedList⟩ := selected
  have workCount : work.pending.length = seeds.length := by
    rw [← seedList,List.length_reverse]
  have moved : targetsCost nfa capacity scalar indices =
      ⟨some seeds,nfa.states.length+collected.work+work.pending.length⟩ := by
    unfold targetsCost
    change (match collected.result with
      | none => Metered.mk (none : Option (List Nat)) (nfa.states.length+collected.work)
      | some final => Metered.mk (some final.pending.reverse)
          (nfa.states.length+collected.work+final.pending.length)) = _
    rw [ran]
    change Metered.mk (some work.pending.reverse) _ = _
    rw [seedList]
  change collected.work ≤ _ at collectBound
  constructor
  · simp [transitionCost,moved,matched,RustNfaStep.step,seedsExact,RustNfaSubset.closureSubset,marksExact]
  · simp only [transitionCost,moved,matched,workCount,markCount]
    omega

end RegexRel.RustCostedTransition
