module

public import RegexRel.MatchRelC2CompileRootImage
public import RegexRel.MatchRelA4Linked

@[expose] public section

namespace RegexRel.MatchRelC2Compile

open RustNfaArena (Arena Nfa Resources NfaWF interpret edgeCount)
open RustNfaBuilderLists (Builder)
open RustAstAdapter (Expr)

theorem pinned_pack_exact (graph : Nfa) : pinnedRoot.pack graph = graph := by
  cases graph
  rfl

theorem pinned_root_call (build : Builder) (resources : Resources) (expr : Expr) :
    pinnedRoot.execute build resources expr = build resources [] expr := by
  rw [root_exact_call pinned_root_closed]
  cases built : build resources [] expr with
  | none => rfl
  | some graph => simp [pinned_pack_exact]

/-- The admitted resource model supplies the call for the recursive Builder.
The decoded root forwards its resulting array and the selected endpoints. -/
theorem pinned_root_refines (resources : Resources) (expr : Expr) :
    pinnedRoot.execute RustNfaCompile.buildFrom resources expr = RustNfaCompile.fromExpr resources expr :=
  pinned_root_call RustNfaCompile.buildFrom resources expr

theorem compiled_representation (build : Builder) (resources : Resources) (expr : Expr)
    (recursiveCall : build resources [] expr = RustNfaCompile.buildFrom resources [] expr)
    (admitted : RustNfaCompile.SourceAdmissible resources.wordMax expr)
    (envelope : RustNfaCompile.BuildEnvelope resources [] expr) :
    ∃ graph, pinnedRoot.execute build resources expr = some graph ∧
      ∃ wf : NfaWF resources graph,
        graph.states.length = RustNfaCompile.stateCost resources.wordMax expr ∧
        edgeCount graph.states = RustNfaCompile.edgeCost resources.wordMax expr ∧
        ∀ word, (interpret graph wf).Accepts word ↔ word ∈ expr.denote := by
  rw [pinned_root_call, recursiveCall]
  exact RustNfaCompile.from_expr_contract resources expr admitted envelope

def graphControl (root : RootProgram) (expr : Expr) (word : List Scalar) :
    Option (Nat × Nat × Nat × Nat × Bool) := do
  let limits := RustNfaCompile.Controls.reserves
  let graph ← root.execute RustNfaCompile.buildFrom limits expr
  let out ← MatchRelA4Linked.replay graph limits.stateSlots word
  return (graph.states.length, graph.start, graph.accept, edgeCount graph.states, out.value)

theorem root_graph_controls :
    let atom := RustNfaCompile.Controls.literalA
    let a := RustNfaBuilderAtoms.Controls.letter
    graphControl pinnedRoot atom [] = some (2, 0, 1, 1, false) ∧
    graphControl pinnedRoot atom [a] = some (2, 0, 1, 1, true) ∧
    graphControl changedAcceptRoot atom [] = some (2, 0, 0, 1, true) ∧
    graphControl changedAcceptRoot atom [a] = some (2, 0, 0, 1, false) ∧
    graphControl pinnedRoot RustNfaCompile.Controls.nested [a, a] = some (13, 0, 12, 14, true) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel


end RegexRel.MatchRelC2Compile
