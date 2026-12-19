module

public import RegexRel.MatchRelA4NfaBoundaryCaptured

@[expose] public section
namespace RegexRel.MatchRelA4NfaBoundary

open RustNfaArena (Nfa)
open RustNfaSubset (Canonical accepting checkedSearch closureSubset)
open RustNfaStep (startSubset)
open MatchRelA4NfaBoundaryCaptured (start accept startChanged keyChanged orderChanged branchChanged)

theorem captured_start_exact (graph : Nfa) (capacity : Nat) :
    start.run (fun nfa seeds => closureSubset nfa capacity seeds) graph =
      startSubset graph capacity := rfl

/-- On a canonical input, the executable windows model discharges the
    guard and the captured method uses the modeled search at the accept ID. -/
theorem captured_accept_exact (graph : Nfa) (ids : List Nat)
    (canonical : Canonical graph.states.length ids) :
    accept.run adjacentAll checkedSearch graph ids = accepting graph ids := by
  change (do
    let sorted ← adjacentAll Order.lt.windowTest ids
    if sorted = true then accepting graph ids else none) = accepting graph ids
  simp [adjacent_sorted canonical.1]

theorem captured_accept_correct (graph : Nfa) (ids : List Nat)
    (canonical : Canonical graph.states.length ids) :
    accept.run adjacentAll checkedSearch graph ids = some (decide (graph.accept ∈ ids)) :=
  (captured_accept_exact graph ids canonical).trans (RustNfaSubset.isAccepting_correct graph ids canonical)

/-- Seed and search-field edits change results on the same graph. A
    non-strict comparator admits duplicates, while an inverted branch
    rejects a strictly sorted input. -/
theorem captured_boundary_mutations :
    let graph := RustNfaStep.Controls.graph
    let closure := fun nfa seeds => closureSubset nfa 3 seeds
    start.run closure graph = some [0] ∧
    startChanged.run closure graph = some [2] ∧
    accept.run adjacentAll checkedSearch graph [0] = some false ∧
    keyChanged.run adjacentAll checkedSearch graph [0] = some true ∧
    accept.run adjacentAll checkedSearch graph [2, 2] = none ∧
    orderChanged.run adjacentAll checkedSearch graph [2, 2] = some true ∧
    accept.run adjacentAll checkedSearch graph [2] = some true ∧
    branchChanged.run adjacentAll checkedSearch graph [2] = none := by
  decide +kernel

end RegexRel.MatchRelA4NfaBoundary
