module

public import RegexRel.SourceMatch.OrientBuiltin
public import RegexRel.SourceMatch.OrientPin
public import RegexRel.MatchRelG3OrientationControls

@[expose] public section

namespace RegexRel.SourceMatch.Orient.Controls

open RustNfaArena (Nfa)
open MatchCLI (Request)
open MatchReport (RawResult)
open MatchRelG3Dispatch (WorkerCalls capturedMethods)
open MatchRelG3Orientation (captured preserveWitness probeCalls probeInput)
open RegexConfig (Selection)

def broken : Nfa := ⟨[⟨[1],[]⟩],0,0⟩

def answer : RawResult := ⟨.found,some "xy",some "in_language",2,1,7,0⟩

def ignoresGraph : WorkerCalls Request :=
  ⟨fun _ _ _ => none, fun _ _ _ => some answer, fun _ _ _ => some answer⟩

/-- A malformed transpose cannot be skipped on a route whose method
never examines the graph. The corresponding forward method succeeds. -/
theorem missing_reverse (q : Request) (tree : RustParserRecursive.Parsed) :
    dispatch ignoresGraph ⟨.derivatives,.automata,.forward⟩ tree broken "xy" q = some answer ∧
    dispatch ignoresGraph ⟨.derivatives,.automata,.reversed⟩ tree broken "xy" q = none ∧
    dispatch ignoresGraph ⟨.antimirov,.automata,.reversed⟩ tree broken "xy" q = none := by
  refine ⟨rfl,?_,?_⟩ <;>
    rw [dispatch,prepare_then_invoke] <;>
    simp only [prepare, MatchRelG3Dispatch.captured_match_fields,
      MatchRelC1ReverseSeed.reverse_with_captured_seed,Option.bind_eq_bind,Option.bind_some] <;>
    rfl

theorem abstraction_does_not_delegate (q : Request) (tree : RustParserRecursive.Parsed) :
    dispatch ignoresGraph ⟨.abstraction,.antimirov,.auto⟩ tree broken "xy" q = none ∧
    dispatch ignoresGraph ⟨.antimirov,.antimirov,.auto⟩ tree broken "xy" q = some answer ∧
    (runtime ⟨.abstraction,.antimirov,.auto⟩ q).version = "0.1.2" ∧
    (runtime ⟨.antimirov,.antimirov,.auto⟩ q).version = "1" :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- Looking at the orientation string alone merges distinct reports. -/
theorem auto_collision (q : Request) :
    let f := runtime ⟨.reversal,.automata,.forward⟩ q
    let a := runtime ⟨.reversal,.automata,.auto⟩ q
    f.orientation = a.orientation ∧ f.name = a.name ∧ f.witnessOrder ≠ a.witnessOrder := by
  refine ⟨rfl,rfl,?_⟩
  change MatchOrient.standard ≠ MatchOrient.specific
  decide

theorem borrow_conflict (q : Request) (tree : RustParserRecursive.Parsed) (g : Nfa) :
    let calls := MatchRelG3Orientation.forwardCalls MatchRelC1ReverseSeed.cloneLabel
      (capturedMethods.dispatch ignoresGraph)
    captured.run {calls with canBorrowSelection := false}
      ⟨.auto, .native .derivative, some 3, tree.expr, g, "xy", q⟩ = none ∧
    captured.run calls ⟨.auto, .native .derivative, some 3, tree.expr, g, "xy", q⟩ =
      some (none, answer, []) ∧
    captured.run calls ⟨.forward, .native .derivative, some 3, tree.expr, g, "xy", q⟩ =
      some (some 3, answer, []) :=
  ⟨rfl,rfl,rfl⟩

theorem omitted_restore :
    (captured.run probeCalls (probeInput .reversed)).map (·.2.1.witness) = some (some "a雪") ∧
    (preserveWitness.run probeCalls (probeInput .reversed)).map (·.2.1.witness) =
      some (some "雪a") ∧
    (captured.run probeCalls (probeInput .reversed)) ≠
      preserveWitness.run probeCalls (probeInput .reversed) := by
  rw [MatchRelG3Orientation.orientation_route_controls.2.2.1,
    MatchRelG3Orientation.orientation_mutation_controls.2.2.2.2.1]
  exact ⟨rfl,rfl,by decide⟩

theorem swapped_residual_args :
    (Pin.methodBody (.native .derivative)).body.blocks ≠
      Pin.forwardCall "match_brzozowski(copy _3, copy _4, copy _5)" := by
  intro bad
  have first := congrArg (fun blocks : List PublicPin.Block =>
    (blocks.head?.map (·.terminator))) bad
  change some "_0 = match_brzozowski(copy _2, copy _4, copy _5) -> [return: bb1, unwind unreachable];" =
    some "_0 = match_brzozowski(copy _3, copy _4, copy _5) -> [return: bb1, unwind unreachable];" at first
  contradiction

end RegexRel.SourceMatch.Orient.Controls
