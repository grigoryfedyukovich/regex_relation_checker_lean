module

public import RegexRel.MatchRelC1ReverseSeedRefine

@[expose] public section

namespace RegexRel.MatchRelC1ReverseSeed

open RustNfaArena (Nfa State)
open RustPublicParsedMatch (sourceWord)

namespace Controls

def a := RustDebugChar.ofChar 'a'
def snow := RustDebugChar.ofChar '雪'

def nativeGraph : Nfa :=
  ⟨[⟨[], [⟨RustNfaBuilderAtoms.literalLabel a, 1⟩]⟩, ⟨[], []⟩], 0, 1⟩

def inspect (seed : SeededReverse) : Option (List (List Nat) × Bool × Bool) := do
  let graph ← seed.execute MatchRelC1MirReverseCaptured.reversed nativeGraph
  let empty ← MatchRelA4Linked.replay graph 2 []
  let one ← MatchRelA4Linked.replay graph 2 [a]
  return (graph.states.map State.epsilon, empty.value, one.value)

theorem live_seed_control :
    inspect pinnedInitial = some ([[], []], false, true) ∧
      inspect changedInitial = some ([[0], [0]], true, true) := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

def literalPair : RustAstAdapter.Expr :=
  let span := RustNfaCompile.Controls.span
  .concat [.literal a span, .literal snow span] span

def replayRouted (mode : MatchOrient.Mode) (input : String) : Option Bool := do
  let rs := RustNfaCompile.Controls.reserves
  let (_, graph) ← compileRoute rs mode literalPair
  MatchRelA4Linked.bit rs.stateSlots graph (MatchOrient.send mode input)

theorem compile_and_route_non_ascii :
    replayRouted .forward "a雪" = some true ∧ replayRouted .reversed "a雪" = some true ∧
      replayRouted .reversed "雪a" = some false ∧ replayRouted .auto "a雪" = some true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Controls


end RegexRel.MatchRelC1ReverseSeed
