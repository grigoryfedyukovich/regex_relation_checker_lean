module

public import RegexRel.SourceMatch.Trust.Typing

@[expose] public section
namespace RegexRel.SourceMatch.Trust

open RustNfaArena (Nfa)
open MatchRelA4Matches (Block Callee Control Frame Methods Result evalAt evalBlock
  evalAssignments evalTerminator evalOperands evalCall run run_successor continueFrom)

inductive Event where
  | direct (target : Callee)
  | dropVec
  | internal
  deriving DecidableEq, Repr

def Block.event (block : Block) : Event :=
  match block.terminator with
  | .call _ target _ _ => .direct target
  | .drop .. => .dropVec
  | _ => .internal

/-- A step records the completed basic block. There is no successor for a
failed boundary call, invalid operand, invalid PC or the unreachable terminator. -/
inductive Step (program : List Block) (m : Methods) (g : Nfa) (slots : Nat) :
    Nat → Frame → Event → Control → Prop
  | execute {pc frame block state}
      (fetch : program[pc]? = some block) (ran : evalBlock m g slots frame block = some state) :
      Step program m g slots pc frame (Block.event block) state

theorem Step.eval {program m g slots pc frame event state}
    (step : Step program m g slots pc frame event state) :
    evalAt program m g slots pc frame = some state := by
  cases step with
  | execute fetch ran => simp [evalAt, fetch, ran]

theorem Step.deterministic {program m g slots pc frame a b x y}
    (left : Step program m g slots pc frame a x) (right : Step program m g slots pc frame b y) :
    a = b ∧ x = y := by
  have sameState := Option.some.inj (left.eval.symm.trans right.eval)
  cases left with
  | execute leftFetch _ =>
    cases right with
    | execute rightFetch _ =>
      cases Option.some.inj (leftFetch.symm.trans rightFetch)
      exact ⟨rfl, sameState⟩

/-- Every completed call has a uniquely selected typed contract. The
typing theorem also checks the destination and every ordered argument. -/
theorem Step.call_contract {locals contracts program m g slots pc frame target state}
    (checked : checkProgram locals contracts program = true)
    (step : Step program m g slots pc frame (.direct target) state) :
    ∃ out args next contract, contract ∈ contracts ∧ contract.target = target ∧
      args.mapM (checkOperand locals (target == .nextChar)) = some contract.inputs ∧
      locals.lookup out = some contract.output ∧
      (∃ block, program[pc]? = some block ∧
        block.terminator = .call out target args next) := by
  generalize eventEq : Event.direct target = e at step
  cases step with
  | @execute block _ fetched _ =>
    unfold Block.event at eventEq
    split at eventEq
    · rename_i out named args next call
      obtain rfl := Event.direct.inj eventEq
      obtain ⟨c, listed, named, inputs, output⟩ :=
        checkProgram_calls checked (List.mem_of_getElem? fetched) call
      exact ⟨out, args, next, c, listed, named, inputs, output, block, fetched, call⟩
    · contradiction
    · contradiction

/-- A finite successful execution stops at its first returning block. -/
inductive Execution (program : List Block) (m : Methods) (g : Nfa) (slots : Nat) :
    Nat → Frame → List Event → Result → Prop
  | return_ (step : Step program m g slots pc frame event (.done result)) :
      Execution program m g slots pc frame [event] result
  | sequence (step : Step program m g slots pc frame event (.go next updated))
      (rest : Execution program m g slots next updated trace result) :
      Execution program m g slots pc frame (event :: trace) result

theorem Execution.run {program m g slots pc frame trace result}
    (execution : Execution program m g slots pc frame trace result) (spare : Nat) :
    run program m g slots (spare + trace.length) pc frame = some result := by
  induction execution with
  | return_ step =>
    rw [List.length_singleton, run_successor, step.eval]
    rfl
  | sequence step _ ih =>
    rw [List.length_cons, ← Nat.add_assoc, run_successor, step.eval]
    exact ih

theorem execution_of_run {program m g slots fuel pc frame result}
    (ran : run program m g slots fuel pc frame = some result) :
    ∃ trace, trace.length ≤ fuel ∧ Execution program m g slots pc frame trace result := by
  induction fuel generalizing pc frame with
  | zero => simp [run] at ran
  | succ fuel ih =>
    rw [run_successor] at ran
    cases fetch : program[pc]? with
    | none => simp [evalAt, fetch, continueFrom] at ran
    | some block =>
      cases step : evalBlock m g slots frame block with
      | none => simp [evalAt, fetch, step, continueFrom] at ran
      | some state =>
        rw [show evalAt program m g slots pc frame = some state by simp [evalAt, fetch, step]] at ran
        cases state with
        | go next updated =>
          obtain ⟨trace, short, rest⟩ := ih (pc := next) (frame := updated) ran
          exact ⟨Block.event block :: trace, Nat.succ_le_succ short,
            .sequence (.execute fetch step) rest⟩
        | done value =>
          obtain rfl := Option.some.inj ran
          exact ⟨[Block.event block], Nat.succ_le_succ (Nat.zero_le _), .return_ (.execute fetch step)⟩

theorem Execution.deterministic {program m g slots pc frame trace result trace' result'}
    (left : Execution program m g slots pc frame trace result)
    (right : Execution program m g slots pc frame trace' result') :
    trace = trace' ∧ result = result' := by
  induction left generalizing trace' result' with
  | return_ left =>
    cases right with
    | return_ right =>
      obtain ⟨rfl, eq⟩ := left.deterministic right
      exact ⟨rfl, Control.done.inj eq⟩
    | sequence right _ =>
      have impossible := (left.deterministic right).2
      contradiction
  | sequence left _ ih =>
    cases right with
    | return_ right =>
      have impossible := (left.deterministic right).2
      contradiction
    | sequence right rest =>
      obtain ⟨rfl, same⟩ := left.deterministic right
      cases same
      obtain ⟨rfl, rfl⟩ := ih rest
      exact ⟨rfl, rfl⟩

theorem Execution.call_closed {locals contracts program m g slots pc frame trace result}
    (typed : checkProgram locals contracts program = true)
    (execution : Execution program m g slots pc frame trace result) :
    ∀ target, Event.direct target ∈ trace → ∃ contract ∈ contracts, contract.target = target := by
  have atStep pc frame target state
      (step : Step program m g slots pc frame (.direct target) state) :
      ∃ contract ∈ contracts, contract.target = target := by
    obtain ⟨_, _, _, contract, mem, named, _⟩ := Step.call_contract typed step
    exact ⟨contract, mem, named⟩
  induction execution with
  | return_ step =>
    intro target mem
    have same := List.mem_singleton.mp mem
    exact atStep _ _ _ _ (same.symm ▸ step)
  | sequence step _ ih =>
    intro target mem
    rcases List.mem_cons.mp mem with same | tail
    · exact atStep _ _ _ _ (same.symm ▸ step)
    · exact ih _ tail

/-- A replacement contract must agree on the actual evaluated input and
return both the value and the resulting frame. The latter preserves mutation
of the iterator and visit instrumentation. -/
def CallAgreement (m replacement : Methods) (g : Nfa) (slots : Nat)
    (frame : Frame) (block : Block) : Prop :=
  ∀ out target operands next assigned values afterOperands,
    block.terminator = .call out target operands next →
    evalAssignments frame block.assignments = some assigned →
    evalOperands assigned operands = some (values, afterOperands) →
    evalCall m g slots afterOperands target values =
      evalCall replacement g slots afterOperands target values

theorem block_contract_substitution {m replacement g slots frame block}
    (agrees : CallAgreement m replacement g slots frame block) :
    evalBlock m g slots frame block = evalBlock replacement g slots frame block := by
  cases assigns : evalAssignments frame block.assignments with
  | none => simp [evalBlock, assigns]
  | some assigned =>
    simp only [evalBlock, assigns, Option.bind_some]
    cases term : block.terminator <;> simp only [evalTerminator]
    case call out target operands next =>
      cases args : evalOperands assigned operands with
      | none => rfl
      | some pair =>
        rcases pair with ⟨values, afterOperands⟩
        simp only [Option.bind_eq_bind, Option.bind_some]
        rw [agrees out target operands next assigned values afterOperands term assigns args]

theorem Execution.substitute {program m replacement g slots pc frame trace result}
    (execution : Execution program m g slots pc frame trace result)
    (agrees : ∀ (pc : Nat) (frame : Frame) (block : Block), program[pc]? = some block →
      CallAgreement m replacement g slots frame block) :
    Execution program replacement g slots pc frame trace result := by
  have transferred : ∀ pc frame event state, Step program m g slots pc frame event state →
      Step program replacement g slots pc frame event state := by
    intro pc frame event state step
    cases step with
    | execute fetch ran =>
      exact .execute fetch ((block_contract_substitution (agrees pc frame _ fetch)).symm.trans ran)
  induction execution with
  | return_ step => exact .return_ (transferred _ _ _ _ step)
  | sequence step _ ih => exact .sequence (transferred _ _ _ _ step) ih

end RegexRel.SourceMatch.Trust
