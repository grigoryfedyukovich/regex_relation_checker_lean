module

public import RegexRel.MatchRelB2MirSyntaxBudget
public import RegexRel.MatchRelC2TreePatternSlots

@[expose] public section

namespace RegexRel.MatchRelC2InputPatternSlots

open RustAstAdapter (Expr)
open RustNfaCompile (stateCost edgeCost)
open MatchRelC2TreePatternSlots (treeSize forestSize stateBound cost_bounds parsed_tree_room)

mutual
  theorem tree_measure_agrees : (expr : Expr) →
      (treeSize expr).nodes = (MatchRelB2MirSyntaxBudget.treeSize expr).nodes ∧
      (treeSize expr).repeatDepth = (MatchRelB2MirSyntaxBudget.treeSize expr).repeatDepth
    | .empty _ | .literal _ _ | .charSet _ _ | .anchorStart _ | .anchorEnd _ => by
      simp [treeSize, MatchRelB2MirSyntaxBudget.treeSize]
    | .concat parts _ | .alt parts _ => by
      have ⟨nodes, depth⟩ := forest_measure_agrees parts
      simp only [treeSize, MatchRelB2MirSyntaxBudget.treeSize, nodes, depth, and_self]
    | .repeat body _ _ _ => by
      have ⟨nodes, depth⟩ := tree_measure_agrees body
      simp only [treeSize, MatchRelB2MirSyntaxBudget.treeSize, nodes, depth, and_self]
  termination_by expr => sizeOf expr
  decreasing_by all_goals (simp_wf; omega)

  theorem forest_measure_agrees : (forest : List Expr) →
      (forestSize forest).nodes = (MatchRelB2MirSyntaxBudget.forestSize forest).nodes ∧
      (forestSize forest).repeatDepth = (MatchRelB2MirSyntaxBudget.forestSize forest).repeatDepth
    | [] => by simp [forestSize, MatchRelB2MirSyntaxBudget.forestSize]
    | first :: tail => by
      have ⟨headNodes, headDepth⟩ := tree_measure_agrees first
      have ⟨tailNodes, tailDepth⟩ := forest_measure_agrees tail
      simp only [forestSize, MatchRelB2MirSyntaxBudget.forestSize,
        headNodes, headDepth, tailNodes, tailDepth, and_self]
  termination_by forest => sizeOf forest
  decreasing_by
    all_goals simp_wf
    omega
end

/-- A sufficient state budget from the pattern's Unicode scalar count and
the configured repeat cap. The edge budget is twice this quantity. -/
def inputStateBound (scalarCount cap : Nat) : Nat :=
  stateBound (scalarCount + 2) ((scalarCount + 1) / 3) cap

theorem parsed_tree_measures {policy : RegexSourceLanguage.Policy} {pattern : String}
    {parsed : RustParserRecursive.Parsed}
    (success : ParserSites.parse policy pattern = .ok parsed) :
    (treeSize parsed.expr).nodes ≤ pattern.toList.length + 2 ∧
      (treeSize parsed.expr).repeatDepth ≤ (pattern.toList.length + 1) / 3 := by
  obtain ⟨nodes, depth⟩ := MatchRelB2MirSyntaxBudget.parsed_budget policy pattern parsed
    ((ParserSites.parse_ok policy pattern parsed).mp success)
  have ⟨sameNodes, sameDepth⟩ := tree_measure_agrees parsed.expr
  rw [sameNodes, sameDepth]
  exact ⟨nodes, by omega⟩

theorem input_cost_bounds {policy : RegexSourceLanguage.Policy} {pattern : String}
    {parsed : RustParserRecursive.Parsed} {word : Nat}
    (success : ParserSites.parse policy pattern = .ok parsed)
    (positive : 1 ≤ policy.maxRepeat) :
    stateCost word parsed.expr ≤ inputStateBound pattern.toList.length policy.maxRepeat ∧
      edgeCost word parsed.expr ≤ 2 * inputStateBound pattern.toList.length policy.maxRepeat := by
  have accepted := RustParserSound.whole_admitted policy pattern policy.maxRepeat
    positive (Nat.le_refl _) parsed ((ParserSites.parse_ok policy pattern parsed).mp success)
  have ⟨nodes, depth⟩ := parsed_tree_measures success
  exact cost_bounds accepted nodes depth

theorem captured_input_cost_bounds {policy : RegexSourceLanguage.Policy} {pattern : String}
    {parsed : RustParserRecursive.Parsed} {word : Nat}
    (address : MatchRelB2MirEndpoint.Address)
    (success : MatchRelB2MirEndpoint.inner policy pattern address = .ok parsed)
    (positive : 1 ≤ policy.maxRepeat) :
    stateCost word parsed.expr ≤ inputStateBound pattern.toList.length policy.maxRepeat ∧
      edgeCost word parsed.expr ≤ 2 * inputStateBound pattern.toList.length policy.maxRepeat := by
  rw [MatchRelB2MirEndpoint.inner_exact, MatchRelB2MirClassRefine.class_alt_exact,
    MatchRelB2MirEscapeRefine.escape_alt_exact, MatchRelB2MirCountRefine.combined_alt_exact,
    MatchRelB2MirParseRefine.captured_inner] at success
  exact input_cost_bounds success positive

theorem parsed_input_room {j : MatchConfig.Job} {c : MatchConfig.Checked}
    {parsed : RustParserRecursive.Parsed}
    (success : ParserSites.parse (MatchConfig.request j c).policy j.pattern = .ok parsed)
    (states : inputStateBound j.pattern.toList.length c.val.maxRepeat ≤ j.rs.stateSlots)
    (word : inputStateBound j.pattern.toList.length c.val.maxRepeat ≤ j.rs.wordMax)
    (edges : 2 * inputStateBound j.pattern.toList.length c.val.maxRepeat ≤ j.rs.edgeSlots) :
    MatchArena.Room j.rs parsed.expr := by
  have ⟨nodes, depth⟩ := parsed_tree_measures success
  exact parsed_tree_room success nodes depth states word edges

end RegexRel.MatchRelC2InputPatternSlots
