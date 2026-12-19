module

public import RegexRel.MatchRelC2BuilderRefine

@[expose] public section

namespace RegexRel.MatchRelC2Compile

open RustAstAdapter (Expr)
open MatchRelA4Linked (replay)
open RustNfaArena (edgeCount)

namespace BuilderControls

def limits := RustNfaCompile.Controls.reserves
def span := RustNfaCompile.Controls.span
def a := RustDebugChar.ofChar 'a'
def b := RustDebugChar.ofChar 'b'
def atomA : Expr := .literal a span
def atomB : Expr := .literal b span
def joined : Expr := .concat [atomA, atomB] span
def either : Expr := .alt [atomA, atomB] span
def bounded : Expr := .repeat atomA 2 (some 3) span
def star : Expr := .repeat atomA 0 none span
def plus : Expr := .repeat atomA 1 none span

def observe (builder : BuilderProgram) (expr : Expr) (word : List Scalar) :
    Option (Nat × Nat × Nat × Nat × Bool) := do
  let graph ← pinnedRoot.execute builder.buildFrom limits expr
  let bit ← replay graph limits.stateSlots word
  return (graph.states.length, graph.start, graph.accept, edgeCount graph.states, bit.value)

/-- Compare the linked modeled capture on the same stored shapes and
inputs used in the native source control. -/
theorem pristine_graph_shapes :
    observe pinnedBuilder joined [a, b] = some (4, 0, 3, 3, true) ∧
    observe pinnedBuilder either [b] = some (6, 0, 1, 6, true) ∧
    observe pinnedBuilder bounded [a, a] = some (9, 0, 6, 9, true) ∧
    observe pinnedBuilder star [] = some (5, 0, 2, 6, true) ∧
    observe pinnedBuilder plus [a, a, a] = some (5, 0, 4, 5, true) ∧
    observe pinnedBuilder (.alt [] span) [] = some (2, 0, 1, 0, false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The compiler captured the changed concat link and changed positive
repetition back-edge. Both changes preserve graph sizes and alter verdicts. -/
theorem changed_graph_shapes :
    observe changedBuilder joined [a, b] = some (4, 0, 3, 3, false) ∧
    observe changedBuilder joined [a] = some (4, 0, 3, 3, true) ∧
    observe changedBuilder plus [a, a, a] = some (5, 0, 4, 5, false) ∧
    observe changedBuilder plus [a] = some (5, 0, 4, 5, true) ∧
    observe changedBuilder either [b] = observe pinnedBuilder either [b] ∧
    observe changedBuilder star [] = observe pinnedBuilder star [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end BuilderControls


end RegexRel.MatchRelC2Compile
