module

public import RegexRel.ENFA
public import RegexRel.RustAstAdapter

@[expose] public section

namespace RegexRel.RustNfaArena

open RustAstAdapter (CheckedSet)

/-- The same numeric IDs are used by the two separate edge vectors. -/
structure Transition where
  label : CheckedSet
  target : Nat
  deriving DecidableEq

structure State where
  epsilon : List Nat
  transitions : List Transition
  deriving DecidableEq

abbrev Arena := List State

structure Nfa where
  states : Arena
  start : Nat
  accept : Nat
  deriving DecidableEq

/-- Slot budgets and a maximum representable index/count for the selected
machine profile. These numbers are independent of allocator success. -/
structure Resources where
  stateSlots : Nat
  edgeSlots : Nat
  wordMax : Nat

def readState (arena : Arena) (id : Nat) : Option State := arena[id]?

def readEpsilon (arena : Arena) (id edge : Nat) : Option Nat := do
  let state ← readState arena id
  state.epsilon[edge]?

def readTransition (arena : Arena) (id edge : Nat) : Option Transition := do
  let state ← readState arena id
  state.transitions[edge]?

/-- Labels retain all normalized Unicode code-point intervals. Actual letters
are scalars, so intervals in the surrogate gap contribute no accepted letter. -/
def labelAdmitted (label : CheckedSet) : Bool :=
  label.val.all fun interval => decide (interval.hi ≤ 0x10FFFF)

def edgeCount (arena : Arena) : Nat :=
  (arena.map fun state => state.epsilon.length + state.transitions.length).sum

structure ArenaWF (resources : Resources) (arena : Arena) : Prop where
  stateSlots : arena.length ≤ resources.stateSlots
  wordBound : arena.length ≤ resources.wordMax
  edgeSlots : edgeCount arena ≤ resources.edgeSlots
  epsilonTargets : ∀ state ∈ arena, ∀ target ∈ state.epsilon, target < arena.length
  labeledTargets : ∀ state ∈ arena, ∀ transition ∈ state.transitions, transition.target < arena.length
  labels : ∀ state ∈ arena, ∀ transition ∈ state.transitions, labelAdmitted transition.label = true

structure NfaWF (resources : Resources) (nfa : Nfa) : Prop extends ArenaWF resources nfa.states where
  startValid : nfa.start < nfa.states.length
  acceptValid : nfa.accept < nfa.states.length

def checkArena (resources : Resources) (arena : Arena) : Bool :=
  decide (arena.length ≤ resources.stateSlots ∧ arena.length ≤ resources.wordMax ∧
    edgeCount arena ≤ resources.edgeSlots) &&
  arena.all fun state =>
    (state.epsilon.all fun target => decide (target < arena.length)) &&
    (state.transitions.all fun edge =>
      decide (edge.target < arena.length) && labelAdmitted edge.label)

def checkNfa (resources : Resources) (nfa : Nfa) : Bool :=
  checkArena resources nfa.states && decide (nfa.start < nfa.states.length ∧ nfa.accept < nfa.states.length)

theorem checkArena_iff (resources : Resources) (arena : Arena) :
    checkArena resources arena = true ↔ ArenaWF resources arena := by
  simp only [checkArena, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨states, words, edges⟩, row⟩
    exact ⟨states, words, edges, fun state hs => (row state hs).1,
      fun state hs edge he => ((row state hs).2 edge he).1,
      fun state hs edge he => ((row state hs).2 edge he).2⟩
  · intro wf
    exact ⟨⟨wf.stateSlots, wf.wordBound, wf.edgeSlots⟩, fun state hs =>
      ⟨wf.epsilonTargets state hs, fun edge he =>
        ⟨wf.labeledTargets state hs edge he, wf.labels state hs edge he⟩⟩⟩

theorem checkNfa_iff (resources : Resources) (nfa : Nfa) :
    checkNfa resources nfa = true ↔ NfaWF resources nfa := by
  simp only [checkNfa, Bool.and_eq_true, decide_eq_true_eq, checkArena_iff]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.toArenaWF, h.startValid, h.acceptValid⟩⟩

theorem read_state_admitted (arena : Arena) (id : Nat) (inRange : id < arena.length) :
    readState arena id = some arena[id] := by
  exact List.getElem?_eq_getElem inRange

theorem invalid_read_rejected (arena : Arena) (id : Nat) (outside : arena.length ≤ id) :
    readState arena id = none ∧ (∀ edge, readEpsilon arena id edge = none) ∧
      (∀ edge, readTransition arena id edge = none) := by
  have missing : readState arena id = none := List.getElem?_eq_none (by omega)
  exact ⟨missing, fun _ => by simp [readEpsilon, missing], fun _ => by simp [readTransition, missing]⟩

theorem read_epsilon_target_in_range {resources arena id slot target}
    (wf : ArenaWF resources arena) (read : readEpsilon arena id slot = some target) :
    target < arena.length := by
  cases observed : readState arena id with
  | none => simp [readEpsilon, observed] at read
  | some state =>
    have member : state ∈ arena := List.mem_of_getElem? observed
    exact wf.epsilonTargets state member target (List.mem_of_getElem? (by simpa [readEpsilon, observed] using read))

theorem read_target_in_range {resources arena id slot transition}
    (wf : ArenaWF resources arena) (read : readTransition arena id slot = some transition) :
    transition.target < arena.length := by
  cases observed : readState arena id with
  | none => simp [readTransition, observed] at read
  | some state =>
    have member : state ∈ arena := List.mem_of_getElem? observed
    exact wf.labeledTargets state member transition
      (List.mem_of_getElem? (by simpa [readTransition, observed] using read))

def interpret {resources : Resources} (nfa : Nfa) (wf : NfaWF resources nfa) :
    FinENFA Scalar (Fin nfa.states.length) where
  start := {⟨nfa.start, wf.startValid⟩}
  accept := fun id => decide (id.val = nfa.accept)
  edge := fun source label target =>
    let stored := nfa.states[source.val]
    match label with
    | none => stored.epsilon.contains target.val
    | some scalar => stored.transitions.any fun transition =>
        decide (transition.target = target.val) && RustIntervals.test transition.label.val scalar

/-- Relational interpretation by membership of actual stored edges and
closed numeric intervals. -/
def StoredEdge (nfa : Nfa) (source : Fin nfa.states.length) (label : Option Scalar)
    (target : Fin nfa.states.length) : Prop :=
  match label with
  | none => target.val ∈ nfa.states[source.val].epsilon
  | some scalar => ∃ transition ∈ nfa.states[source.val].transitions,
      transition.target = target.val ∧ ∃ interval ∈ transition.label.val,
        interval.lo ≤ scalar.val ∧ scalar.val ≤ interval.hi

theorem interpret_edge_iff {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (source target : Fin nfa.states.length) (label : Option Scalar) :
    (interpret nfa wf).edge source label target = true ↔ StoredEdge nfa source label target := by
  cases label with
  | none => simp [interpret, StoredEdge]
  | some scalar =>
    simp only [interpret, StoredEdge, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    apply exists_congr
    intro transition
    rw [RustIntervals.test_iff _ _ transition.label.property.1 transition.label.property.2]
    simp only [Interval.contains_iff]

namespace Controls

def limits : Resources := ⟨1, 2, 2 ^ 64 - 1⟩

def crossingLabel : CheckedSet := ⟨[⟨0xD7FF, 0xE000⟩], by
  simp [RustIntervals.WellFormed, RustIntervals.Separated]⟩

def outOfRangeLabel : CheckedSet := ⟨[⟨0x10FFFF, 0x110000⟩], by
  simp [RustIntervals.WellFormed, RustIntervals.Separated]⟩

def oneState : Nfa := ⟨[⟨[0], [⟨crossingLabel, 0⟩]⟩], 0, 0⟩

theorem empty_builder : checkArena limits [] = true := by decide +kernel
theorem one_state_admitted : checkNfa limits oneState = true := by decide +kernel
theorem invalid_roots :
    checkNfa limits {oneState with start := 1} = false ∧
    checkNfa limits {oneState with accept := 1} = false := by decide +kernel
theorem dangling_target : checkNfa limits ⟨[⟨[1], []⟩], 0, 0⟩ = false := by decide +kernel
theorem endpoint_out_of_range : labelAdmitted outOfRangeLabel = false := by decide +kernel

end Controls
end RegexRel.RustNfaArena
