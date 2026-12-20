module

public import RegexRel.MatchRelC2BuilderTraceLayouts

/-!
# Builder writes in the order of the captured method calls

The captured program supplies the control flow. Each selected primitive is
executed again on vectors. An ID mismatch or invalid mutable index prevents
a witness of normal execution. There is no Rust return branch for that case.
-/

@[expose] public section

namespace RegexRel.SourceMatch.Build

open RustNfaArena (State Transition Arena Resources readState labelAdmitted)
open RustAstAdapter (CheckedSet)
open RustNfaBuilderPrimitives (allocate appendEpsilon appendTransition blank)
open MatchRelC2Compile.Trace (History)
open MatchRelC1NfaResource (label_layout FitsLayout)
open MatchRelC1ReverseSeed (intervalBytes)

structure Row where
  epsilon : Array Nat
  transitions : Array Transition

def packRow (row : State) : Row := ⟨row.epsilon.toArray, row.transitions.toArray⟩

def unpackRow (row : Row) : State := ⟨row.epsilon.toList, row.transitions.toList⟩

def pack (arena : Arena) := (arena.map packRow).toArray

theorem unpack_pack (arena : Arena) : (pack arena).toList.map unpackRow = arena := by
  have inverse : unpackRow ∘ packRow = id := by
    funext row
    simp [packRow, unpackRow]
  simp [pack, List.map_map, inverse]

def newState (rows : Array Row) : Nat × Array Row :=
  (rows.size, rows.push ⟨#[], #[]⟩)

def insertEpsilon (rows : Array Row) (a b : Nat) : Option (Array Row) := do
  let row ← rows[a]?
  return rows.setIfInBounds a {row with epsilon := row.epsilon.push b}

/-- The by-value label of transition. A label whose vector is empty is
dropped before any mutable indexing of the state vector. -/
def insertTransition (rows : Array Row) (a b : Nat) (label : CheckedSet) :
    Option (Array Row) := do
  if label.val.toArray.isEmpty then return rows
  let row ← rows[a]?
  return rows.setIfInBounds a {row with transitions := row.transitions.push ⟨label, b⟩}

variable {rs : Resources} {before after : Arena} {i a b : Nat} {label : CheckedSet}

theorem state_eq (ran : allocate rs before = some (i, after)) :
    newState (pack before) = (i, pack after) := by
  unfold allocate at ran
  split at ran <;> simp at ran
  obtain ⟨rfl, rfl⟩ := ran
  simp [newState, pack, packRow, blank]

theorem row_read {old : State} (hit : readState before a = some old) :
    (pack before)[a]? = some (packRow old) := by
  unfold readState at hit
  simp [pack, hit]

theorem row_replace (arena : Arena) (index : Nat) (row : State) :
    (pack arena).setIfInBounds index (packRow row) = pack (arena.set index row) := by
  apply Array.toList_inj.mp
  simp [pack, List.map_set]

theorem epsilon_eq (ran : appendEpsilon rs before a b = some after) :
    insertEpsilon (pack before) a b = some (pack after) := by
  obtain ⟨old, read, _, rfl, _⟩ := RustNfaBuilderPrimitives.epsilon_effect ran
  rw [← row_replace]
  simp [insertEpsilon, row_read read, packRow]

theorem transition_eq (ran : appendTransition rs before a b label = some after) :
    insertTransition (pack before) a b label = some (pack after) ∧
      labelAdmitted label = true ∧ FitsLayout intervalBytes label.val.length := by
  unfold appendTransition at ran
  cases read : readState before a with
  | none => simp [read] at ran
  | some old =>
    simp only [read] at ran
    split at ran
    · rename_i valid
      refine ⟨?_, valid.2, label_layout label valid.2⟩
      split at ran
      · rename_i empty
        cases ran
        simp [insertTransition, empty]
      · rename_i live
        split at ran
        · cases ran
          rw [← row_replace]
          simp [insertTransition, live, row_read read, packRow]
        · contradiction
    · contradiction

inductive Write where
  | state (id : Nat)
  | epsilon (source target : Nat)
  | transition (source target : Nat) (label : CheckedSet)

/-- Reverse storage supports constant-time extension of the call history. -/
def writes {before : Arena} (h : History rs before) : List Write :=
  match h with
  | .start => []
  | .state h id _ => .state id :: writes h
  | .epsilon h source target _ => .epsilon source target :: writes h
  | .transition h source target value _ => .transition source target value :: writes h

def applyWrite (rows : Array Row) : Write → Option (Array Row)
  | .state id =>
    let (actual, next) := newState rows
    if actual = id then some next else none
  | .epsilon source target => insertEpsilon rows source target
  | .transition source target value => insertTransition rows source target value

/-- Execute the prior writes before the current one. -/
def replay : List Write → Option (Array Row)
  | [] => some #[]
  | w :: prior => (replay prior).bind (fun rows => applyWrite rows w)

theorem replay_exact (h : History rs before) : replay (writes h) = some (pack before) := by
  induction h with
  | start => rfl
  | state _ _ ran ih => simp [writes, replay, ih, applyWrite, state_eq ran]
  | epsilon _ _ _ ran ih => simpa [writes, replay, ih, applyWrite] using epsilon_eq ran
  | transition _ _ _ _ ran ih =>
    simpa [writes, replay, ih, applyWrite] using (transition_eq ran).1

theorem clone_layout (h : History rs before) (member : Write.transition a b label ∈ writes h) :
    labelAdmitted label = true ∧ FitsLayout intervalBytes label.val.length := by
  induction h with
  | start => simp [writes] at member
  | state _ _ _ ih | epsilon _ _ _ _ ih => exact ih (by simpa [writes] using member)
  | transition _ _ _ _ ran ih =>
    rcases List.mem_cons.mp member with head | prev
    · cases head
      exact (transition_eq ran).2
    · exact ih prev

end RegexRel.SourceMatch.Build
