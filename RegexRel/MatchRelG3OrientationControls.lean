module

public import RegexRel.MatchRelG3OrientationRefine

@[expose] public section
namespace RegexRel.MatchRelG3Orientation

open MatchReport (RawResult)
open RustAstAdapter (Expr)

def probeInput (mode : MatchOrient.Mode) : Invocation Nat Nat Nat Nat :=
  ⟨mode, 11, some 9, .anchorStart ⟨0, 1⟩, 7, "a雪", 13⟩

def anchorProbe : Expr → Nat
  | .anchorStart _ => 2
  | .anchorEnd _ => 4
  | _ => 6

def probeCalls : Calls Nat Nat Nat where
  canBorrowSelection := true
  reverseGraph graph := some (graph + 1)
  borrowString := some
  dispatch backend expr graph text config :=
    some ⟨.found, some text, some "example", graph, anchorProbe expr, backend, config⟩

def reversedCleanup : List Cleanup := [.subject, .graph, .expression]

theorem orientation_route_controls :
    captured.run probeCalls (probeInput .forward) =
      some (some 9, ⟨.found, some "a雪", some "example", 7, 2, 11, 13⟩, []) ∧
    captured.run probeCalls (probeInput .auto) =
      some (none, ⟨.found, some "a雪", some "example", 7, 2, 11, 13⟩, []) ∧
    captured.run probeCalls (probeInput .reversed) =
      some (some 9, ⟨.found, some "a雪", some "example", 8, 4, 11, 13⟩, reversedCleanup) ∧
    captured.run {probeCalls with canBorrowSelection := false} (probeInput .auto) = none ∧
    captured.run {probeCalls with reverseGraph := fun _ => none} (probeInput .reversed) = none := by
  decide +kernel

theorem orientation_mutation_controls :
    resetForward.run probeCalls (probeInput .auto) =
      some (some 9, ⟨.found, some "a雪", some "example", 7, 2, 11, 13⟩, []) ∧
    automaticReversal.run probeCalls (probeInput .auto) =
      some (none, ⟨.found, some "a雪", some "example", 8, 4, 11, 13⟩, reversedCleanup) ∧
    delegateOriginalSubject.run probeCalls (probeInput .reversed) =
      some (some 9, ⟨.found, some "雪a", some "example", 8, 4, 11, 13⟩, reversedCleanup) ∧
    delegateOriginalGraph.run probeCalls (probeInput .reversed) =
      some (some 9, ⟨.found, some "a雪", some "example", 7, 4, 11, 13⟩, reversedCleanup) ∧
    preserveWitness.run probeCalls (probeInput .reversed) =
      some (some 9, ⟨.found, some "雪a", some "example", 8, 4, 11, 13⟩, reversedCleanup) ∧
    preserveStartAnchor.run probeCalls (probeInput .reversed) =
      some (some 9, ⟨.found, some "a雪", some "example", 8, 2, 11, 13⟩, reversedCleanup) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end RegexRel.MatchRelG3Orientation
