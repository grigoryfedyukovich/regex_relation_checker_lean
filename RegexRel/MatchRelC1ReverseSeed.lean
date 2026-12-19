module

public import RegexRel.MatchRelA3CharsetSetOpsRefine
public import RegexRel.MatchRelC1MirReverseRefinement
public import RegexRel.MatchArena

@[expose] public section

namespace RegexRel.MatchRelC1ReverseSeed

open RustNfaArena (State Transition Nfa)
open RustAstAdapter (CheckedSet)
open MatchRelC1MirReverse (Control Allocation)
open MatchRelA3Charset (pinnedVectorCalls pinned_empty_clone_and_test)

def cloneLabel (label : CheckedSet) : CheckedSet :=
  ⟨(pinnedVectorCalls.cloneSet label.val).getD [], by
    have cloned := (pinned_empty_clone_and_test label.val).2.1
    simpa only [cloned, Option.getD_some] using label.property⟩

theorem clone_label_exact (label : CheckedSet) : cloneLabel label = label := by
  apply Subtype.ext
  exact congrArg (fun out : Option (List Interval) => out.getD [])
    (pinned_empty_clone_and_test label.val).2.1

/-- Typed constructor selections for the derived State and Transition
clones. Vector clone is modeled by element-wise value preservation. -/
structure CloneProgram where
  copyEpsilon : Bool
  copyTransitions : Bool
  copyLabel : Bool
  copyTarget : Bool

def CloneProgram.transition (p : CloneProgram) (copy : CheckedSet → CheckedSet)
    (edge : Transition) : Transition :=
  ⟨if p.copyLabel then copy edge.label else RustAstAdapter.emptySet,
    if p.copyTarget then edge.target else 0⟩

def CloneProgram.state (p : CloneProgram) (copy : CheckedSet → CheckedSet)
    (row : State) : State :=
  ⟨if p.copyEpsilon then row.epsilon else [],
    if p.copyTransitions then row.transitions.map (p.transition copy) else []⟩

structure SeedProgram where
  epsilon : List Nat

def SeedProgram.state (p : SeedProgram) : State := ⟨p.epsilon, []⟩

structure SeededReverse where
  clone : CloneProgram
  seed : SeedProgram

/-- This is the value contract for a successful from_elem call. The
ordering and number of native clone/move calls are abstracted. -/
def SeededReverse.initial (r : SeededReverse) (count : Nat) : Array State :=
  Array.replicate count (r.clone.state cloneLabel r.seed.state)

def SeededReverse.execute (r : SeededReverse) (control : Control) (graph : Nfa) : Option Nfa :=
  (control.rows cloneLabel 0 graph.states (r.initial (control.allocation.count graph))).map
    (fun states => ⟨states.toList, control.start.pick graph, control.accept.pick graph⟩)

theorem seeded_array_length (r : SeededReverse) (count : Nat) :
    (r.initial count).size = count := by
  simp [SeededReverse.initial]

theorem seeded_rows_independent {a b : Array State} {w : MatchSource.Write}
    (ran : MatchSource.indexed a w = some b)
    (index : Nat) (inside : index < a.size) (other : MatchSource.destination w ≠ index) :
    b[index]'(by simpa only [MatchSource.indexed_size ran] using inside) = a[index] := by
  simpa only [ite_eq_right other] using MatchSource.indexed_row ran index inside

end RegexRel.MatchRelC1ReverseSeed
