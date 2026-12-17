module

public import RegexRel.RustCostedRepresentatives

@[expose] public section

namespace RegexRel.RustCostedClosure

open RustNfaArena (Nfa State readState)
open RustNfaClosure (Worklist initial mark scan drain closureMarks)
open RustCostedExecution (Metered)

/-- Each seed or epsilon target charges a mark attempt. The mark
lookup, reserve check, and successful update are covered by that unit
in the logical worklist model. Refusal retains all charge so far. -/
def scanCost (capacity : Nat) : List Nat → Worklist → Metered (Option Worklist)
  | [], work => ⟨some work,0⟩
  | id::rest, work =>
    match mark capacity id work with
    | none => ⟨none,1⟩
    | some next =>
      let tail := scanCost capacity rest next
      ⟨tail.result,1+tail.work⟩

theorem scan_cost_exact (capacity : Nat) (items : List Nat) (work : Worklist) :
    (scanCost capacity items work).result = scan capacity items work ∧
    (scanCost capacity items work).work ≤ items.length := by
  induction items generalizing work with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons id rest ih =>
    cases result : mark capacity id work with
    | none => simp [scanCost,scan,result]
    | some next =>
      obtain ⟨same,bound⟩ := ih next
      constructor
      · simp [scanCost,scan,result,same]
      · simp only [scanCost,result,List.length_cons]
        omega

/-- Process the exact pending stack. Charge one for its inspection, one
for the state read when it is nonempty, and one per marked-edge attempt.
The counter includes the final stack inspection on exhaustion or refusal. -/
def drainCost (nfa : Nfa) (capacity : Nat) : Nat → Worklist → Metered (Option Worklist)
  | 0, work => ⟨if work.pending.isEmpty then some work else none,1⟩
  | fuel+1, work =>
    match work.pending with
    | [] => ⟨some work,1⟩
    | id::rest =>
      match readState nfa.states id with
      | none => ⟨none,2⟩
      | some row =>
        let edges := scanCost capacity row.epsilon {work with pending := rest}
        match edges.result with
        | none => ⟨none,2+edges.work⟩
        | some next =>
          let tail := drainCost nfa capacity fuel next
          ⟨tail.result,2+edges.work+tail.work⟩

theorem drain_cost_result (nfa : Nfa) (capacity fuel : Nat) (work : Worklist) :
    (drainCost nfa capacity fuel work).result = drain nfa capacity fuel work := by
  induction fuel generalizing work with
  | zero => rfl
  | succ fuel ih =>
    cases pending : work.pending with
    | nil => simp [drainCost,drain,pending]
    | cons id rest =>
      cases read : readState nfa.states id with
      | none => simp [drainCost,drain,pending,read]
      | some row =>
        have result := (scan_cost_exact capacity row.epsilon {work with pending := rest}).1
        cases marked : (scanCost capacity row.epsilon {work with pending := rest}).result <;>
          simp [drainCost,drain,pending,read,marked,← result,ih]

theorem drain_cost_bound (nfa : Nfa) (capacity fuel : Nat) (work : Worklist) (maxRow : Nat)
    (bounded : ∀ row ∈ nfa.states, row.epsilon.length ≤ maxRow) :
    (drainCost nfa capacity fuel work).work ≤ 1+fuel*(2+maxRow) := by
  induction fuel generalizing work with
  | zero => simp [drainCost]
  | succ fuel ih =>
    cases pending : work.pending with
    | nil => simp [drainCost,pending]
    | cons id rest =>
      cases read : readState nfa.states id with
      | none =>
        simp only [drainCost,pending,read,Nat.succ_mul]
        omega
      | some row =>
        have member : row ∈ nfa.states := List.mem_of_getElem? read
        have edges := (scan_cost_exact capacity row.epsilon {work with pending := rest}).2.trans (bounded row member)
        cases marked : (scanCost capacity row.epsilon {work with pending := rest}).result with
        | none =>
          simp only [drainCost,pending,read,marked,Nat.succ_mul]
          omega
        | some next =>
          have remaining := ih next
          simp only [drainCost,pending,read,marked,Nat.succ_mul]
          omega

/-- Meter the initial mark array, the seed scan, and the closure drain.
Enumeration of the final marks is a separate operation. -/
def closureMarksCost (nfa : Nfa) (capacity : Nat) (seeds : List Nat) : Metered (Option (List Bool)) :=
  let seeded := scanCost capacity seeds (initial nfa.states.length)
  match seeded.result with
  | none => ⟨none,nfa.states.length+seeded.work⟩
  | some work =>
    let closed := drainCost nfa capacity nfa.states.length work
    ⟨closed.result.map Worklist.marks,nfa.states.length+seeded.work+closed.work⟩

theorem closure_marks_cost_contract (nfa : Nfa) (capacity : Nat) (seeds : List Nat) (maxRow : Nat)
    (bounded : ∀ row ∈ nfa.states, row.epsilon.length ≤ maxRow) :
    (closureMarksCost nfa capacity seeds).result = closureMarks nfa capacity seeds ∧
    (closureMarksCost nfa capacity seeds).work ≤
      nfa.states.length+seeds.length+1+nfa.states.length*(2+maxRow) := by
  let seeded := scanCost capacity seeds (initial nfa.states.length)
  obtain ⟨observed,seedBound⟩ := scan_cost_exact capacity seeds (initial nfa.states.length)
  change seeded.result = _ at observed
  change seeded.work ≤ _ at seedBound
  let accounted : Metered (Option (List Bool)) :=
    match seeded.result with
    | none => ⟨none,nfa.states.length+seeded.work⟩
    | some work =>
      let closed := drainCost nfa capacity nfa.states.length work
      ⟨closed.result.map Worklist.marks,nfa.states.length+seeded.work+closed.work⟩
  change accounted.result = closureMarks nfa capacity seeds ∧ accounted.work ≤ _
  unfold closureMarks
  rw [← observed]
  cases formed : seeded.result with
  | none =>
    have actual : accounted = ⟨none,nfa.states.length+seeded.work⟩ := by simp [accounted,formed]
    rw [actual]
    exact ⟨rfl,by change nfa.states.length+seeded.work ≤ _; omega⟩
  | some work =>
    let closed := drainCost nfa capacity nfa.states.length work
    have actual : accounted = ⟨closed.result.map Worklist.marks,nfa.states.length+seeded.work+closed.work⟩ := by
      simp [accounted,formed,closed]
    have drainBound := drain_cost_bound nfa capacity nfa.states.length work maxRow bounded
    rw [actual]
    constructor
    · change (drainCost nfa capacity nfa.states.length work).result.map Worklist.marks =
        (drain nfa capacity nfa.states.length work).bind (fun state => some state.marks)
      rw [drain_cost_result]
      cases drain nfa capacity nfa.states.length work <;> rfl
    · change nfa.states.length+seeded.work+(drainCost nfa capacity nfa.states.length work).work ≤ _
      omega

end RegexRel.RustCostedClosure
