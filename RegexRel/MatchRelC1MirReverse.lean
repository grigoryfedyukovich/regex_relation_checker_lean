module

public import RegexRel.MatchRelC1

@[expose] public section
namespace RegexRel.MatchRelC1MirReverse

open RustAstAdapter (CheckedSet)
open RustNfaArena (Nfa NfaWF Resources State Transition)
open MatchSource (Write blankArray executeWrites indexed)

inductive EdgeEnd where
  | source | target
  deriving DecidableEq

def EdgeEnd.pick (field : EdgeEnd) (source target : Nat) : Nat :=
  match field with
  | .source => source
  | .target => target

inductive GraphEnd where
  | start | accept
  deriving DecidableEq

def GraphEnd.pick (field : GraphEnd) (graph : Nfa) : Nat :=
  match field with
  | .start => graph.start
  | .accept => graph.accept

inductive Allocation where
  | stateCount
  | endId (field : GraphEnd)
  deriving DecidableEq

def Allocation.count (allocation : Allocation) (graph : Nfa) : Nat :=
  match allocation with
  | .stateCount => graph.states.length
  | .endId field => field.pick graph

structure Control where
  allocation : Allocation
  epsilonIndex : EdgeEnd
  epsilonValue : EdgeEnd
  labelIndex : EdgeEnd
  labelValue : EdgeEnd
  start : GraphEnd
  accept : GraphEnd
  deriving DecidableEq

def Control.epsilonWrite (control : Control) (source target : Nat) : Write :=
  .epsilon (control.epsilonIndex.pick source target) (control.epsilonValue.pick source target)

def Control.labelWrite (control : Control) (cloneLabel : CheckedSet → CheckedSet)
    (source : Nat) (edge : Transition) : Write :=
  .labeled (control.labelIndex.pick source edge.target) (control.labelValue.pick source edge.target)
    (cloneLabel edge.label)

def Control.epsilonLoop (control : Control) (source : Nat) :
    List Nat → Array State → Option (Array State)
  | [], states => some states
  | target :: rest, states =>
    (indexed states (control.epsilonWrite source target)).bind (control.epsilonLoop source rest)

def Control.labelLoop (control : Control) (cloneLabel : CheckedSet → CheckedSet) (source : Nat) :
    List Transition → Array State → Option (Array State)
  | [], states => some states
  | edge :: rest, states =>
    (indexed states (control.labelWrite cloneLabel source edge)).bind
      (control.labelLoop cloneLabel source rest)

def Control.rows (control : Control) (cloneLabel : CheckedSet → CheckedSet) :
    Nat → List State → Array State → Option (Array State)
  | _, [], states => some states
  | source, row :: rest, states => do
    let afterEpsilon ← control.epsilonLoop source row.epsilon states
    let afterLabels ← control.labelLoop cloneLabel source row.transitions afterEpsilon
    control.rows cloneLabel (source + 1) rest afterLabels

/-- The input traversal uses the source state vector. The separate destination
    array begins with the selected count of blank states. -/
def Control.run (control : Control) (cloneLabel : CheckedSet → CheckedSet) (graph : Nfa) : Option Nfa :=
  (control.rows cloneLabel 0 graph.states (blankArray (control.allocation.count graph))).map
    (fun states => ⟨states.toList, control.start.pick graph, control.accept.pick graph⟩)

theorem epsilon_loop_writes (control : Control) (source : Nat) (targets : List Nat) (states : Array State) :
    control.epsilonLoop source targets states = executeWrites states (targets.map (control.epsilonWrite source)) := by
  induction targets generalizing states with
  | nil => rfl
  | cons target rest ih =>
    simp only [Control.epsilonLoop, List.map_cons, executeWrites]
    cases indexed states (control.epsilonWrite source target) <;> simp [ih]

theorem label_loop_writes (control : Control) (cloneLabel : CheckedSet → CheckedSet) (source : Nat)
    (edges : List Transition) (states : Array State) :
    control.labelLoop cloneLabel source edges states =
      executeWrites states (edges.map (control.labelWrite cloneLabel source)) := by
  induction edges generalizing states with
  | nil => rfl
  | cons edge rest ih =>
    simp only [Control.labelLoop, List.map_cons, executeWrites]
    cases indexed states (control.labelWrite cloneLabel source edge) <;> simp [ih]

/-- The epsilon pushes of a row precede its labeled pushes. Both loops
    preserve occurrence order, with bounds failure propagated at the first
    refused push by the existing indexed-write semantics. -/
theorem row_loops_writes (control : Control) (cloneLabel : CheckedSet → CheckedSet) (source : Nat)
    (row : State) (states : Array State) :
    (control.epsilonLoop source row.epsilon states).bind (control.labelLoop cloneLabel source row.transitions) =
      executeWrites states (row.epsilon.map (control.epsilonWrite source) ++
        row.transitions.map (control.labelWrite cloneLabel source)) := by
  rw [epsilon_loop_writes, MatchSource.execute_append]
  cases executeWrites states (row.epsilon.map (control.epsilonWrite source)) <;>
    simp [label_loop_writes]

end RegexRel.MatchRelC1MirReverse
