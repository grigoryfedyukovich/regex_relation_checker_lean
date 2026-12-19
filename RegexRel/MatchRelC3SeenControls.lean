module

public import RegexRel.MatchRelC3SeenWorker
public import RegexRel.MatchRelC3TimedControls

@[expose] public section
namespace RegexRel.MatchRelC3Seen.Controls

open RustNfaMatch (Key Stop)
open MatchRelC3Timed (Invocation Program pinnedWorker pinnedDefault)
open MatchRelC3Timed.Controls (lateSamples)

def collisions : Calls Bucket := bucketCalls (fun _ => 0)

structure Observation where
  stop : Stop
  current : Key
  stored : List Key
  visited : Nat
  generated : Nat
  elapsed : Nat
  elapsedReads : Nat
  deriving DecidableEq

def observe (code : Program) (calls : Calls Bucket) (inputs : Invocation) : Option Observation :=
  (execute calls pinnedDefault code MatchRelA4Linked.methods inputs).toOption.map fun out =>
    ⟨out.stop, out.state.subset, out.state.seen.map RustResidualCache.Entry.key,
      out.report.visitedStates, out.report.generatedTransitions, out.report.analysisMs, out.elapsedReads⟩

/-- Zero capacity and a full singleton both admit a previously seen key.
    Treating every successor as fresh changes the state-limit result. -/
theorem hits_at_zero_and_full_capacity :
    let zero : Invocation := ⟨RustNfaMatch.Controls.one, 1, 0, 100, "雪", lateSamples⟩
    let full : Invocation := ⟨RustNfaMatch.Controls.one, 1, 1, 100, "雪", lateSamples⟩
    let skipContains := {collisions with contains := fun _ _ => false}
    observe pinnedWorker collisions zero = some ⟨.decided true, [0], [[0]], 1, 1, 4, 2⟩ ∧
    observe pinnedWorker collisions full = some ⟨.decided true, [0], [[0]], 1, 1, 4, 2⟩ ∧
    observe pinnedWorker skipContains zero = some ⟨.stateLimit [0], [0], [[0]], 1, 1, 4, 2⟩ := by
  dsimp only
  decide +kernel

/-- The empty dead vector has a distinct physical key despite colliding
    with the start vector. The second character revisits it at full capacity. -/
theorem dead_vector_collision_control :
    let admitted : Invocation := ⟨RustNfaMatch.Controls.one, 1, 2, 100, "xδ", lateSamples⟩
    let refused : Invocation := ⟨RustNfaMatch.Controls.one, 1, 1, 100, "xδ", lateSamples⟩
    let hashOnly := {collisions with contains := fun rows _ => rows.any fun row => row.bucket == 0}
    observe pinnedWorker collisions admitted = some ⟨.decided false, [], [[], [0]], 2, 2, 8, 3⟩ ∧
    observe pinnedWorker collisions refused = some ⟨.stateLimit [], [0], [[0]], 1, 1, 4, 2⟩ ∧
    observe pinnedWorker hashOnly refused = some ⟨.decided false, [], [[0]], 1, 2, 8, 3⟩ := by
  dsimp only
  decide +kernel

end RegexRel.MatchRelC3Seen.Controls
