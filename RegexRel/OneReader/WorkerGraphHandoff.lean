import RegexRel.OneReader.BuilderEntryLeaf
import RegexRel.OneReader.ValueEquality
import RegexRel.RustDebugRestore

/-! Exact value-memory handoff from the actual builder's Nfa result to the
typed worker graph. No model graph or successful search result is supplied.
The decoder preserves both vectors, their order and duplicates, every label
interval, and the exact start and accept indices. -/
namespace RegexRel.OneReader.TimedWorker
open RustNfaArena
open RustAstAdapter (CheckedSet)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def graphNat : Val → Option Nat
  | .nat n => some n
  | _ => none

def graphInterval : Val → Option Interval
  | .node "Interval" [.nat lo,.nat hi] => some ⟨lo,hi⟩
  | _ => none

def graphLabel : Val → Option CheckedSet
  | .node "CharSet" [.node "slice" intervals] => do
    let all ← intervals.mapM graphInterval
    RustDebugRestore.set? all
  | _ => none

def graphEdge : Val → Option Transition
  | .node "Transition" [label,.nat target] => do
    let set ← graphLabel label
    return ⟨set,target⟩
  | _ => none

def graphState : Val → Option RustNfaArena.State
  | .node "State" [.node "slice" epsilon,.node "slice" edges] => do
    let eps ← epsilon.mapM graphNat
    let targets ← edges.mapM graphEdge
    return ⟨eps,targets⟩
  | _ => none

def decodeBuilderGraph : Val → Option Nfa
  | .node "Nfa" [.node "slice" rows,.nat start,.nat accept] => do
    let states ← rows.mapM graphState
    return ⟨states,start,accept⟩
  | _ => none

private theorem graphNats_exact (xs : List Nat) :
    (xs.map Val.nat).mapM graphNat = some xs := by
  induction xs with
  | nil => rfl
  | cons n rest ih => simp [List.mapM_cons,graphNat,ih]

private theorem graphIntervals_exact (xs : List Interval) :
    (xs.map CharSets.interval).mapM graphInterval = some xs := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    cases i
    simp [List.mapM_cons,CharSets.interval,graphInterval,ih]

theorem graphLabel_exact (label : CheckedSet) :
    graphLabel (CharSets.charset label.val) = some label := by
  simp only [graphLabel,CharSets.charset,CharSets.vector,graphIntervals_exact,bind,Option.bind,RustDebugRestore.set?_value]

theorem graphEdge_exact (edge : Transition) :
    graphEdge (BuilderLeaves.edgeVal edge) = some edge := by
  cases edge
  simp [BuilderLeaves.edgeVal,graphEdge,graphLabel_exact]

private theorem graphEdges_exact (xs : List Transition) :
    (xs.map BuilderLeaves.edgeVal).mapM graphEdge = some xs := by
  induction xs with
  | nil => rfl
  | cons e rest ih => simp [List.mapM_cons,graphEdge_exact,ih]

theorem graphState_exact (row : RustNfaArena.State) :
    graphState (BuilderLeaves.stateVal row) = some row := by
  cases row
  simp only [BuilderLeaves.stateVal,BuilderLeaves.vec,graphState,graphNats_exact,graphEdges_exact,bind,Option.bind,pure]

private theorem graphStates_exact (xs : List RustNfaArena.State) :
    (xs.map BuilderLeaves.stateVal).mapM graphState = some xs := by
  induction xs with
  | nil => rfl
  | cons s rest ih => simp [List.mapM_cons,graphState_exact,ih]

theorem decodeBuilderGraph_exact (g : Nfa) :
    decodeBuilderGraph (BuilderEntry.encodeNfa g) = some g := by
  cases g
  simp only [decodeBuilderGraph,BuilderEntry.encodeNfa,BuilderEntry.nfa,BuilderEntry.vec,graphStates_exact,bind,Option.bind,pure]

/-- Exact packet equality is checked before handing the graph to the
typed worker. The model's arena and machine-width resource gate and the
actual scratch-slot condition are likewise executable checks. This is
the value-memory representation boundary, not a replacement allocator. -/
def checkedBuilderGraph (r : Resources) (slots : Nat) (raw : Val) : Option Nfa :=
  match decodeBuilderGraph raw with
  | none => none
  | some g =>
    if checkNfa r g && decide (g.states.length ≤ slots) &&
        ValueEquality.same raw (BuilderEntry.encodeNfa g) then some g else none

theorem checkedBuilderGraph_sound (r : Resources) (slots : Nat) (raw : Val) (g : Nfa)
    (accepted : checkedBuilderGraph r slots raw = some g) :
    raw = BuilderEntry.encodeNfa g ∧ NfaWF r g ∧ g.states.length ≤ slots ∧
      decodeBuilderGraph raw = some g := by
  unfold checkedBuilderGraph at accepted
  split at accepted
  · contradiction
  next decoded read =>
    split at accepted
    next gate =>
      have same := (Option.some.inj accepted)
      subst decoded
      simp only [Bool.and_eq_true,decide_eq_true_eq,ValueEquality.same_iff] at gate
      exact ⟨gate.2,(checkNfa_iff r g).mp gate.1.1,gate.1.2,read⟩
    · contradiction

theorem checkedBuilderGraph_exact (r : Resources) (slots : Nat) (g : Nfa)
    (wf : NfaWF r g) (room : g.states.length ≤ slots) :
    checkedBuilderGraph r slots (BuilderEntry.encodeNfa g) = some g := by
  simp [checkedBuilderGraph,decodeBuilderGraph_exact,(checkNfa_iff r g).mpr wf,room]

theorem checkedBuilderGraph_injective (r : Resources) (slots : Nat) (a b : Val) (g : Nfa)
    (one : checkedBuilderGraph r slots a = some g)
    (two : checkedBuilderGraph r slots b = some g) : a = b :=
  (checkedBuilderGraph_sound r slots a g one).1.trans
    (checkedBuilderGraph_sound r slots b g two).1.symm

theorem encodeNfa_injective {a b : Nfa} (equal : BuilderEntry.encodeNfa a = BuilderEntry.encodeNfa b) :
    a = b := by
  have e := congrArg decodeBuilderGraph equal
  rw [decodeBuilderGraph_exact,decodeBuilderGraph_exact] at e
  exact Option.some.inj e

end RegexRel.OneReader.TimedWorker
