module

public import RegexRel.SourceMatch.Timed
public import RegexRel.SourceMatch.Seen
public import RegexRel.SourceMatch.Edges
public import RegexRel.MatchRelC3TimedControls

@[expose] public section
namespace RegexRel.SourceMatch.Timed.Controls

open MatchRelC3Timed (Invocation BackendResult)
open MatchRelC3Timed.Controls (lateSamples zeroSamples)
open RustNfaMatch.Controls (one)
open RustDebugChar (ofChar)

/-- All vector hashes collide. The execution uses real byte reads, graph
operations, the binary lookup service and the growing table. -/
def check (x : Invocation) : Option (BackendResult × Nat × List Action) :=
  (run (Seen.calls (fun _ => 0)) (Edges.methods binary (Edges.packed false)) x).toOption.map
    (fun out => (out.live.report, out.offset, out.trace))

/-- The cap is full and even zero on the second call. A capacity test
before the first transition would refuse both successful revisits. -/
theorem full_revisit :
    let yes : Option (BackendResult × Nat × List Action) := some (⟨.found, some "雪", some "in_language", 1, 1, 4, 0⟩,
      3, [Action.pass (ofChar '雪') [0] false 0, .done 4000000 true])
    check ⟨one, 1, 1, 1, "雪", lateSamples⟩ = yes ∧
    check ⟨one, 1, 0, 1, "雪", lateSamples⟩ = yes := by
  decide +kernel

/-- The timed worker continues after the dead key. It performs two
transitions, sees a collision on the first and revisits on the second. -/
theorem dead_continue :
    check ⟨one, 1, 2, 100, "a雪", lateSamples⟩ =
      some (⟨.exhausted, none, none, 2, 2, 8, 0⟩, 4,
        [.pass (ofChar 'a') [] true 0, .pass (ofChar '雪') [] false 4000000, .done 8000000 false]) ∧
    check ⟨one, 1, 1, 100, "a雪", lateSamples⟩ =
      some (⟨.stateLimit, none, none, 1, 1, 4, 0⟩, 1, [.limit (ofChar 'a') [] 0 4000000]) := by
  decide +kernel

/-- Timeout consumes the current scalar, without stepping. The terminal
measurement at eight milliseconds cannot move the failure to a later poll. -/
theorem tie_and_empty :
    check ⟨one, 1, 1, 4, "雪雪a", lateSamples⟩ =
      some (⟨.timeout, none, none, 1, 1, 8, 0⟩, 6,
        [.pass (ofChar '雪') [0] false 0, .timeout (ofChar '雪') 4000000 8000000]) ∧
    check ⟨one, 1, 1, 0, "雪", zeroSamples⟩ =
      some (⟨.timeout, none, none, 1, 0, 0, 0⟩, 3, [.timeout (ofChar '雪') 0 0]) ∧
    check ⟨one, 1, 1, 0, "", zeroSamples⟩ =
      some (⟨.found, some "", some "in_language", 1, 0, 0, 0⟩, 0, [.done 0 true]) := by
  decide +kernel

end RegexRel.SourceMatch.Timed.Controls
