module

public import RegexRel.SourceMatch.EpsilonScan

/-!
# Both instantiations of the pinned NFA epsilon closure

The Rust slice projection is modeled by an immutable array view of the graph.
The work stack is an array in push order. The worklist fuel proof uses graph
size only, allowing repeated seeds, repeated edges, self loops and cycles.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Epsilon

open RustNfaArena (Nfa NfaWF Resources)
open MatchRelA4ClosureStorage (arrayPop arrays)
open MatchRelA4Closure (capturedClosure)

/-- Block 13 pops the *last* ID. A failed pop finishes successfully. The
fuel check at zero can never fail on a well-formed call with enough slots. -/
def drain (g : Nfa) (slots : Nat) : Nat → Frame → Run 13 24 Frame
  | 0, w =>
    if w.pending.size = 0 then .ok ⟨[14,24], rfl⟩ w
    else .stop 13 ⟨[], rfl⟩ .popBudget
  | fuel + 1, w =>
    match arrayPop w.pending with
    | none => .ok ⟨[14,24], rfl⟩ w
    | some (id, rest) =>
      match g.states.toArray[id]? with
      | none => .stop 15 ⟨[14,15], rfl⟩ (.row id)
      | some row =>
        let current : Frame := ⟨w.flags, rest⟩
        let inner := scan .target slots row.epsilon current
        (inner.andThen (drain g slots fuel)).prepend ⟨[14,15,16,17,18], rfl⟩

theorem drain_eq (g : Nfa) (slots fuel : Nat) (w : Frame) :
    (drain g slots fuel w).result =
      MatchRelA4ClosureStorage.drain arrays capturedClosure g slots fuel w := by
  induction fuel generalizing w with
  | zero =>
    rw [drain, MatchRelA4ClosureStorage.drain]
    by_cases empty : w.pending.size = 0 <;> simp [arrays, empty, Run.result]
  | succ fuel ih =>
    rw [drain, MatchRelA4ClosureStorage.drain]
    simp only [List.getElem?_toArray, RustNfaArena.readState, show arrays.pop = arrayPop from rfl]
    cases arrayPop w.pending with
    | none => rfl
    | some pair =>
      obtain ⟨id, rest⟩ := pair
      dsimp only
      cases g.states[id]? with
      | none => rfl
      | some row =>
        dsimp only
        erw [Run.prepend_result, Run.bind_result, scan_eq]
        simp only [ih]
        rfl

/-- MIR closure#0, including tuple projections and bool::then_some. -/
def keep (pair : Nat × Bool) : Option Nat :=
  let state := pair.1
  let included := pair.2
  if included then some state else none

def enumerate (fromIndex : Nat) (flags : List Bool) : List Nat :=
  (flags.zipIdx fromIndex).filterMap fun pair => keep (pair.2, pair.1)

theorem enumerate_eq (fromIndex : Nat) (flags : List Bool) :
    enumerate fromIndex flags = MatchRelA4Closure.collect true fromIndex flags := by
  induction flags generalizing fromIndex with
  | nil => rfl
  | cons bit more ih =>
    cases bit <;> simp [enumerate, List.zipIdx_cons, keep, MatchRelA4Closure.collect,
      ← ih]

def finish (w : Frame) : Run 24 29 (List Nat) :=
  .ok ⟨[25,26,27,28,29], rfl⟩ (enumerate 0 w.flags.toList)

theorem finish_eq (w : Frame) :
    (finish w).result = some (arrays.indices true w.flags) := by
  change some (enumerate 0 w.flags.toList) = some (MatchRelA4ClosureStorage.arrayIndices true w.flags)
  rw [enumerate_eq, MatchRelA4ClosureStorage.array_indices_exact]

/-- The two call sites use distinct IntoIterator implementations. -/
inductive Initial where
  | singleton (start : Nat)
  | owned (targets : Array Nat)

def Initial.iter : Initial → List Nat
  | .singleton id => #[id].toList
  | .owned targets => targets.toList

def execute (g : Nfa) (slots : Nat) (seeds : List Nat) : Run 0 29 (List Nat) :=
  let n := g.states.toArray.size
  let fresh : Frame := ⟨Array.replicate n false, #[]⟩
  let seeded := scan .seed slots seeds fresh
  ((seeded.andThen (drain g slots n)).andThen finish).prepend ⟨[1,2,3,4,5], rfl⟩

def call (g : Nfa) (slots : Nat) (initial : Initial) : Run 0 29 (List Nat) :=
  execute g slots initial.iter

def close (g : Nfa) (slots : Nat) (seeds : List Nat) : Option (List Nat) :=
  (call g slots (.owned seeds.toArray)).result

def start (g : Nfa) (slots : Nat) : Option (List Nat) :=
  (call g slots (.singleton g.start)).result

theorem execute_eq (g : Nfa) (slots : Nat) (seeds : List Nat) :
    (execute g slots seeds).result = RustNfaSubset.closureSubset g slots seeds := by
  rw [← MatchRelA4ClosureStorage.captured_arrays_exact]
  unfold execute
  simp only [List.size_toArray]
  erw [Run.prepend_result, Run.bind_result, Run.bind_result, scan_eq]
  simp only [drain_eq, finish_eq, Option.bind_assoc]
  rfl

theorem close_eq (g : Nfa) (slots : Nat) (seeds : List Nat) :
    close g slots seeds = RustNfaSubset.closureSubset g slots seeds := by
  simp only [close, call, Initial.iter, execute_eq]

theorem start_eq (g : Nfa) (slots : Nat) :
    start g slots = RustNfaStep.startSubset g slots :=
  execute_eq g slots [g.start]

end RegexRel.SourceMatch.Epsilon
