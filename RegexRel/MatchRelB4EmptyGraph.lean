module

public import RegexRel.RustNfaCompile

@[expose] public section
namespace RegexRel.MatchRelB4

open RustAstAdapter (Expr Span)
open RustNfaArena (ArenaWF Nfa NfaWF Resources checkArena edgeCount interpret)
open RustNfaCompile (BuildEnvelope SourceAdmissible build buildFrom edgeCost fromExpr plan plans stateCost)
open RustNfaBuilderPrimitives (allocate blank)
open RustNfaBuilderAtoms (entryState)
open RustNfaBuilderLists (altChildren altTail concatChildren)

def emptyConcatGraph : Nfa := ⟨[entryState .epsilon 1, blank], 0, 1⟩

def emptyAltGraph : Nfa := ⟨[blank, blank], 0, 1⟩

private theorem no_states (resources : Resources) : checkArena resources [] = true :=
  (RustNfaArena.checkArena_iff ..).mpr
    ⟨by simp, by simp, by simp [edgeCount], by simp, by simp, by simp⟩

/-- Empty concatenation needs one epsilon edge. Zero-child alternation
    uses the same two endpoints with no edge budget. -/
theorem empty_concat_compile (resources : Resources) (span : Span)
    (slots : 2 ≤ resources.stateSlots) (width : 2 ≤ resources.wordMax) :
    fromExpr resources (.concat [] span) =
      if 1 ≤ resources.edgeSlots then some emptyConcatGraph else none := by
  by_cases edge : 1 ≤ resources.edgeSlots
  · have wf := (RustNfaArena.checkArena_iff resources []).mp (no_states resources)
    have built := (RustNfaBuilderAtoms.build_contract resources [] .epsilon wf
      (by simpa using slots) (by simpa using width) (fun _ => by simp [edgeCount]; omega) rfl).1
    simpa [fromExpr, buildFrom, plan, build, stateCost, edgeCost, BuildEnvelope,
      concatChildren, no_states, edgeCount, slots, width, edge, emptyConcatGraph] using built
  · simp [fromExpr, buildFrom, plan, build, stateCost, edgeCost, BuildEnvelope,
      no_states, edgeCount, slots, width, edge]

theorem empty_alt_compile (resources : Resources) (span : Span)
    (slots : 2 ≤ resources.stateSlots) (width : 2 ≤ resources.wordMax) :
    fromExpr resources (.alt [] span) = some emptyAltGraph := by
  have slotsOne : 1 < resources.stateSlots := slots
  have widthOne : 1 < resources.wordMax := width
  have slotZero := Nat.zero_lt_of_lt slotsOne
  have widthZero := Nat.zero_lt_of_lt widthOne
  simp [fromExpr, buildFrom, plan, plans, build, stateCost, edgeCost, BuildEnvelope,
    no_states, edgeCount, slots, width, altChildren, altTail, allocate, slotZero, widthZero,
    slotsOne, widthOne, emptyAltGraph]

/-- The stored graphs realize epsilon and the empty language respectively. -/
theorem empty_graph_languages (resources : Resources) (span : Span)
    (slots : 2 ≤ resources.stateSlots) (width : 2 ≤ resources.wordMax)
    (edge : 1 ≤ resources.edgeSlots) :
    ∃ (concatWF : NfaWF resources emptyConcatGraph) (altWF : NfaWF resources emptyAltGraph),
      (∀ word, (interpret emptyConcatGraph concatWF).Accepts word ↔ word = []) ∧
      (∀ word, ¬ (interpret emptyAltGraph altWF).Accepts word) := by
  have concatRoom : BuildEnvelope resources [] (.concat [] span) := by
    simp [BuildEnvelope, stateCost, edgeCost, plan, edgeCount, slots, width, edge]
  have altRoom : BuildEnvelope resources [] (.alt [] span) := by
    simp [BuildEnvelope, stateCost, edgeCost, plan, plans, edgeCount, slots, width]
  obtain ⟨concatGraph, concatRan, concatWF, _, _, concatAccepts⟩ :=
    RustNfaCompile.from_expr_contract resources (.concat [] span) (by simp [SourceAdmissible, plan]) concatRoom
  obtain ⟨altGraph, altRan, altWF, _, _, altAccepts⟩ :=
    RustNfaCompile.from_expr_contract resources (.alt [] span) (by simp [SourceAdmissible, plan, plans]) altRoom
  rw [empty_concat_compile resources span slots width, ite_eq_left edge] at concatRan
  rw [empty_alt_compile resources span slots width] at altRan
  obtain rfl := Option.some.inj concatRan
  obtain rfl := Option.some.inj altRan
  exact ⟨concatWF, altWF,
    fun word => by simpa [Expr.denote, PublicAst.concatLanguages] using concatAccepts word,
    fun word => by simpa [Expr.denote, PublicAst.unionLanguages] using altAccepts word⟩

end RegexRel.MatchRelB4
