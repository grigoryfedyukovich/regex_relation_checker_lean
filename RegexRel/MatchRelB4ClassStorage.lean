module

public import RegexRel.MatchRelB2Class
public import RegexRel.MatchArena

@[expose] public section
namespace RegexRel.MatchRelB4

open RegexSourceLanguage (Policy ClassItem)
open RustParserRecursive (Parsed classNode)
open RustParserClass (Trace startsNegated spelledSet)
open RustAstAdapter (CheckedSet Expr)
open RustNfaArena (Resources Nfa NfaWF ArenaWF edgeCount labelAdmitted checkArena)
open RustNfaBuilderPrimitives (blank)
open RustNfaCompile (fromExpr BuildEnvelope SourceAdmissible stateCost edgeCost plan)
open RustNfaBuilderAtoms (entryState needsEdge checkLabel buildAtom)
open MatchArena (Room)

/-- A complete class node contributes the exact normalized vector to the
    compiled labeled transition. An empty vector gives two disconnected
    states. In both cases lookup agrees with the parsed class under the
    selected alphabet. -/
theorem class_node_compiles_exact_label (policy : Policy) (pattern : String) (start : Nat)
    (tree : Parsed) (resources : Resources)
    (parsed : classNode policy pattern start = .ok tree) (room : Room resources tree.expr) :
    let negated := startsNegated pattern start
    let body := start + (if negated then 2 else 1)
    ∃ (entries : List (ClassItem × CharClass)) (label : CheckedSet) (graph : Nfa),
      Trace policy pattern false body entries tree.next ∧
      tree.expr = .charSet label (RustParserStream.sourceSpan pattern start tree.next) ∧
      RustIntervals.Normalized label.val ∧
      fromExpr resources tree.expr = some graph ∧ NfaWF resources graph ∧
      graph.states = [entryState (.label label) 1, blank] ∧ graph.start = 0 ∧ graph.accept = 1 ∧
      (entryState (.label label) 1).transitions =
        (if label.val.isEmpty then [] else [⟨label, 1⟩]) ∧
      ∀ scalar, RustIntervals.test label.val scalar =
        (if negated then (spelledSet entries).complement else spelledSet entries).test policy.alphabet scalar := by
  obtain ⟨entries, label, trace, _, _, shape, member⟩ :=
    MatchRelB2.class_node_exact policy pattern start tree parsed
  have admitted := RustParserSound.parsed_class_label_admitted policy pattern start tree parsed resources.wordMax
  have labelNormal : RustIntervals.Normalized label.val := by
    unfold classNode at parsed
    split at parsed
    · contradiction
    next ranges stop actual =>
      obtain rfl := (Except.ok.inj parsed).symm
      obtain ⟨_, _, _, _, normalized, _⟩ :=
        RustParserClass.parsed_class_uses_the_initial_caret policy pattern start ranges stop actual
      have same := congrArg (fun value : CheckedSet => value.val) (Expr.charSet.inj shape).1
      exact same ▸ normalized
  have exactRoom : BuildEnvelope resources [] tree.expr :=
    ((MatchArena.preflight ..).mp ⟨admitted, room⟩).2
  have empty : ArenaWF resources [] :=
    ⟨by simp, by simp, by simp [edgeCount], by simp, by simp, by simp⟩
  have slots : 2 ≤ resources.stateSlots := by simpa [shape, stateCost, plan] using room.1
  have width : 2 ≤ resources.wordMax := by simpa [shape, stateCost, plan] using room.2.1
  have edges : needsEdge (.label label) = true → edgeCount [] < resources.edgeSlots := by
    intro nonempty
    have used := room.2.2
    rw [shape, edgeCost, plan] at used
    have filled : label.val.isEmpty = false := by simpa [needsEdge] using nonempty
    simp [filled] at used
    change 0 < resources.edgeSlots
    exact Nat.lt_of_lt_of_le (by decide : 0 < 1) used
  have labelGood : labelAdmitted label = true := by
    simpa [shape, SourceAdmissible, plan] using admitted
  have built := RustNfaBuilderAtoms.build_contract resources [] (.label label) empty
    slots width edges (show checkLabel (.label label) = true from labelGood)
  let graph : Nfa := ⟨[entryState (.label label) 1, blank], 0, 1⟩
  have wf : NfaWF resources graph := built.2.1
  have stored : fromExpr resources tree.expr = some graph := by
    have stable : checkArena resources [] = true := (RustNfaArena.checkArena_iff ..).mpr empty
    have program : fromExpr resources tree.expr = buildAtom resources [] tree.expr := by
      rw [shape] at exactRoom ⊢
      simp [fromExpr, RustNfaCompile.buildFrom, plan, RustNfaCompile.build, labelGood, stable, exactRoom]
    rw [program, shape, buildAtom]
    exact built.1
  refine ⟨entries, label, graph, trace, shape, labelNormal,
    stored, wf, rfl, rfl, rfl, ?_, ?_⟩
  · cases isEmpty : label.val.isEmpty <;> simp [entryState, isEmpty, blank]
  · intro scalar
    apply Bool.eq_iff_iff.mpr
    have exact := member scalar
    rw [shape, MatchRelB2.class_singleton_mem] at exact
    exact exact

end RegexRel.MatchRelB4
