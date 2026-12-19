module

public import RegexRel.RustNfaStep

@[expose] public section
namespace RegexRel.MatchRelA4NfaBoundary

open RustNfaArena (Nfa)
open RustNfaSubset (Canonical accepting checkedSearch closureSubset)

inductive Endpoint where
  | start | accept
  deriving DecidableEq

def Endpoint.read (endpoint : Endpoint) (graph : Nfa) : Nat :=
  match endpoint with
  | .start => graph.start
  | .accept => graph.accept

structure StartControl where
  seed : Endpoint
  deriving DecidableEq

def StartControl.run (control : StartControl) (closure : Nfa → List Nat → Option (List Nat))
    (graph : Nfa) : Option (List Nat) :=
  closure graph [control.seed.read graph]

inductive Order where
  | lt | le
  deriving DecidableEq

/-- The closure's bounds assertions precede each slice read. -/
def Order.windowTest (order : Order) (window : List Nat) : Option Bool := do
  let left ← window[0]?
  let right ← window[1]?
  return match order with
    | .lt => decide (left < right)
    | .le => decide (left ≤ right)

structure AcceptControl where
  key : Endpoint
  order : Order
  searchWhen : Bool
  deriving DecidableEq

/-- The two standard-library call sites are explicit. A bounds or
    sortedness assertion failure produces no Boolean result. -/
def AcceptControl.run (control : AcceptControl)
    (windowsAll : (List Nat → Option Bool) → List Nat → Option Bool)
    (binarySearch : List Nat → Nat → Option (Except Nat Nat))
    (graph : Nfa) (ids : List Nat) : Option Bool := do
  let sorted ← windowsAll control.order.windowTest ids
  if sorted = control.searchWhen then
    (binarySearch ids (control.key.read graph)).map
      (fun result => match result with | .ok _ => true | .error _ => false)
  else
    none

/-- Executable model of windows of width two followed by Iterator::all. -/
def adjacentAll (test : List Nat → Option Bool) : List Nat → Option Bool
  | first :: second :: rest => do
      let pass ← test [first, second]
      if pass then adjacentAll test (second :: rest) else some false
  | _ => some true

theorem adjacent_sorted {ids : List Nat} (sorted : ids.Pairwise (· < ·)) :
    adjacentAll Order.lt.windowTest ids = some true := by
  induction ids with
  | nil => rfl
  | cons first rest ih =>
    cases rest with
    | nil => rfl
    | cons second tail =>
      have firstLess := (List.pairwise_cons.mp sorted).1 second (by simp)
      have tailSorted := (List.pairwise_cons.mp sorted).2
      simp [adjacentAll, Order.windowTest, firstLess, ih tailSorted]

end RegexRel.MatchRelA4NfaBoundary
