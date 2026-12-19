module

public import RegexRel.MatchRelC2FlatPatternSlots

@[expose] public section

namespace RegexRel.MatchRelC2TreePatternSlots

open RustAstAdapter (Expr)
open RustNfaCompile (plan plans stateCost edgeCost SourceAdmissible)
open MatchRelC1NfaResource (ArenaLayouts state_plan_suffices)

structure SyntaxSize where
  nodes : Nat
  repeatDepth : Nat

mutual
  /-- Branching operators increase node count. Only a repeat increases
  the repeat nesting along its child path. -/
  def treeSize : Expr → SyntaxSize
    | .empty _ | .literal _ _ | .charSet _ _ | .anchorStart _ | .anchorEnd _ => ⟨1, 0⟩
    | .concat parts _ | .alt parts _ =>
      let children := forestSize parts
      ⟨children.nodes + 1, children.repeatDepth⟩
    | .repeat body _ _ _ =>
      let child := treeSize body
      ⟨child.nodes + 1, child.repeatDepth + 1⟩
  termination_by expr => sizeOf expr
  decreasing_by all_goals (simp_wf; omega)

  def forestSize : List Expr → SyntaxSize
    | [] => ⟨0, 0⟩
    | first :: tail =>
      let head := treeSize first
      let rest := forestSize tail
      ⟨head.nodes + rest.nodes, max head.repeatDepth rest.repeatDepth⟩
  termination_by forest => sizeOf forest
  decreasing_by
    all_goals simp_wf
    omega
end

def stateBound (nodes repeatDepth repeatLimit : Nat) : Nat :=
  3 * nodes * (max 1 repeatLimit)^repeatDepth

theorem state_bound_mono {nodes larger depth deeper cap : Nat}
    (count : nodes ≤ larger) (nesting : depth ≤ deeper) :
    stateBound nodes depth cap ≤ stateBound larger deeper cap := by
  unfold stateBound
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 3 count)
    (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left 1 cap)) nesting)

private theorem repeat_step_bound (word cap : Nat) (body : Expr)
    (low : Nat) (high : Option Nat) (span : RustAstAdapter.Span)
    (admitted : SourceAdmissible cap (.repeat body low high span)) :
    (plan word (.repeat body low high span)).states ≤ max 1 cap * ((plan word body).states + 3) := by
  change (plan cap (.repeat body low high span)).admitted = true at admitted
  have positive : 1 ≤ max 1 cap := Nat.le_max_left _ _
  cases high with
  | none =>
    simp only [plan, Bool.and_eq_true, decide_eq_true_eq] at admitted
    have scaled := Nat.mul_le_mul_right (plan word body).states
      (max_le_max (Nat.le_refl 1) admitted.2)
    have additive := Nat.mul_le_mul_right 3 positive
    simp only [plan, Nat.mul_add] at *
    omega
  | some high =>
    simp only [plan, Bool.and_eq_true, decide_eq_true_eq] at admitted
    have highCap := admitted.2.2.trans (Nat.le_max_right 1 cap)
    have count : low + (high - low) = high := Nat.add_sub_of_le admitted.2.1
    have scaled := Nat.mul_le_mul_right (plan word body).states highCap
    have regroup :
        low * (plan word body).states + (high - low) * (plan word body).states =
          high * (plan word body).states := by
      rw [← Nat.add_mul, count]
    have additive : 2 + (high - low) ≤ max 1 cap * 3 := by omega
    simp only [plan, Nat.mul_add, Nat.mul_one]
    omega

private theorem power_pos (cap depth : Nat) : 1 ≤ (max 1 cap)^depth :=
  Nat.succ_le_of_lt (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left _ _)))

mutual
  theorem tree_states (word cap : Nat) :
      (expr : Expr) → SourceAdmissible cap expr →
        stateCost word expr ≤ stateBound (treeSize expr).nodes (treeSize expr).repeatDepth cap
    | .empty span, _ | .literal _ span, _ | .charSet _ span, _
    | .anchorStart span, _ | .anchorEnd span, _ => by
      simp [stateCost, plan, treeSize, stateBound]
    | .concat [] span, _ => by simp [stateCost, plan, treeSize, forestSize, stateBound]
    | .concat (first :: tail) span, admitted => by
      have children : (plans cap (first :: tail)).admitted = true := by
        simpa only [SourceAdmissible, plan] using admitted
      have bound := forest_states word cap (first :: tail) children
      simpa only [stateCost, plan, treeSize] using
        bound.trans (state_bound_mono (Nat.le_succ _) (Nat.le_refl _))
    | .alt branches span, admitted => by
      have children : (plans cap branches).admitted = true := by
        simpa only [SourceAdmissible, plan] using admitted
      have bound := forest_states word cap branches children
      have overhead : 2 ≤ 3 * (max 1 cap)^(forestSize branches).repeatDepth := by
        have power := power_pos cap (forestSize branches).repeatDepth
        omega
      simp only [stateCost, plan, treeSize, stateBound, Nat.mul_add, Nat.mul_one, Nat.add_mul] at *
      omega
    | .repeat body lower upper span, admitted => by
      have childAdmitted : SourceAdmissible cap body := by
        cases upper <;> simp only [SourceAdmissible, plan, Bool.and_eq_true] at admitted <;>
          exact admitted.1
      have bound := tree_states word cap body childAdmitted
      let c := max 1 cap
      let depth := (treeSize body).repeatDepth
      let nodes := (treeSize body).nodes
      have overhead : 3 ≤ 3 * c^depth := by
        have pos := power_pos cap depth
        change 1 ≤ c^depth at pos
        omega
      have inside : (plan word body).states + 3 ≤ 3 * (nodes + 1) * c^depth := by
        change (plan word body).states ≤ 3 * nodes * c^depth at bound
        simp only [Nat.mul_add, Nat.mul_one, Nat.add_mul]
        omega
      have last := (repeat_step_bound word cap body lower upper span admitted).trans
        (Nat.mul_le_mul_left c inside)
      simp only [stateCost, stateBound, treeSize]
      change (plan word (.repeat body lower upper span)).states ≤ 3 * (nodes + 1) * c^(depth + 1)
      simpa only [pow_succ', ← Nat.mul_assoc, Nat.mul_left_comm c] using last
  termination_by expr _ => sizeOf expr
  decreasing_by all_goals (simp_wf; omega)

  theorem forest_states (word cap : Nat) :
      (forest : List Expr) → (plans cap forest).admitted = true →
        (plans word forest).states ≤ stateBound (forestSize forest).nodes (forestSize forest).repeatDepth cap
    | [], _ => by simp [plans, forestSize, stateBound]
    | first :: tail, admitted => by
      have split : SourceAdmissible cap first ∧ (plans cap tail).admitted = true := by
        simpa only [SourceAdmissible, plans, Bool.and_eq_true] using admitted
      let depth := (treeSize first).repeatDepth
      let restDepth := (forestSize tail).repeatDepth
      have headBound := (tree_states word cap first split.1).trans
        (state_bound_mono (Nat.le_refl _) (Nat.le_max_left depth restDepth))
      have tailBound := (forest_states word cap tail split.2).trans
        (state_bound_mono (Nat.le_refl _) (Nat.le_max_right depth restDepth))
      simpa only [stateCost, plans, forestSize, stateBound, Nat.mul_add, Nat.add_mul] using
        Nat.add_le_add headBound tailBound
  termination_by forest _ => sizeOf forest
  decreasing_by
    all_goals simp_wf
    omega
end

theorem cost_bounds {expr : Expr} {word cap nodes depth : Nat}
    (accepted : SourceAdmissible cap expr)
    (count : (treeSize expr).nodes ≤ nodes)
    (nesting : (treeSize expr).repeatDepth ≤ depth) :
    stateCost word expr ≤ stateBound nodes depth cap ∧
      edgeCost word expr ≤ 2 * stateBound nodes depth cap := by
  have states := (tree_states word cap expr accepted).trans (state_bound_mono count nesting)
  exact ⟨states, (RustNfaCompile.uniform_edge_bound word expr).trans
    (Nat.mul_le_mul_left 2 states)⟩

theorem room_of_tree {expr : Expr} {cap nodes depth : Nat} {rs : RustNfaArena.Resources}
    (accepted : SourceAdmissible cap expr)
    (count : (treeSize expr).nodes ≤ nodes)
    (nesting : (treeSize expr).repeatDepth ≤ depth)
    (states : stateBound nodes depth cap ≤ rs.stateSlots)
    (word : stateBound nodes depth cap ≤ rs.wordMax)
    (edges : 2 * stateBound nodes depth cap ≤ rs.edgeSlots) :
    MatchArena.Room rs expr := by
  obtain ⟨stateBound, edgeBound⟩ := cost_bounds (word := rs.wordMax) accepted count nesting
  exact ⟨stateBound.trans states, stateBound.trans word, edgeBound.trans edges⟩

theorem tree_builds {expr : Expr} {cap nodes depth : Nat} {rs : RustNfaArena.Resources}
    (accepted : SourceAdmissible cap expr)
    (machine : SourceAdmissible rs.wordMax expr)
    (count : (treeSize expr).nodes ≤ nodes)
    (nesting : (treeSize expr).repeatDepth ≤ depth)
    (states : stateBound nodes depth cap ≤ rs.stateSlots)
    (word : stateBound nodes depth cap ≤ rs.wordMax)
    (edges : 2 * stateBound nodes depth cap ≤ rs.edgeSlots) :
    ∃ graph : RustNfaArena.Nfa,
      MatchRelC2Compile.pinnedRoot.execute MatchRelC2Compile.pinnedBuilder.buildFrom
        rs expr = some graph ∧
      graph.states.length ≤ stateBound nodes depth cap ∧
      RustNfaArena.edgeCount graph.states ≤ 2 * stateBound nodes depth cap := by
  have room := room_of_tree accepted count nesting states word edges
  have fits : MatchArena.FitsPlan rs expr := ⟨machine, room⟩
  obtain ⟨source, envelope⟩ := (MatchArena.preflight rs expr).mp fits
  obtain ⟨graph, built, _, exactStates, exactEdges, _⟩ :=
    MatchRelC2Compile.linked_compile_represents rs expr source envelope
  refine ⟨graph, built, ?_⟩
  rw [exactStates, exactEdges]
  exact cost_bounds accepted count nesting

private theorem parsed_admissible {j : MatchConfig.Job} {c : MatchConfig.Checked}
    {z : RustParserRecursive.Parsed}
    (parsed : ParserSites.parse (MatchConfig.request j c).policy j.pattern = .ok z) :
    SourceAdmissible c.val.maxRepeat z.expr := by
  let policy := (MatchConfig.request j c).policy
  have accepted := (ParserSites.parse_ok policy j.pattern z).mp parsed
  exact RustParserSound.whole_admitted policy j.pattern c.val.maxRepeat
    c.property.2.2.1 (Nat.le_refl _) z accepted

theorem parsed_tree_room {j : MatchConfig.Job} {c : MatchConfig.Checked}
    {z : RustParserRecursive.Parsed} {nodes depth : Nat}
    (parsed : ParserSites.parse (MatchConfig.request j c).policy j.pattern = .ok z)
    (count : (treeSize z.expr).nodes ≤ nodes)
    (nesting : (treeSize z.expr).repeatDepth ≤ depth)
    (states : stateBound nodes depth c.val.maxRepeat ≤ j.rs.stateSlots)
    (word : stateBound nodes depth c.val.maxRepeat ≤ j.rs.wordMax)
    (edges : 2 * stateBound nodes depth c.val.maxRepeat ≤ j.rs.edgeSlots) :
    MatchArena.Room j.rs z.expr :=
  room_of_tree (parsed_admissible parsed) count nesting states word edges

theorem parsed_tree_layouts {j : MatchConfig.Job} {c : MatchConfig.Checked}
    (size : MatchConfig.Sized j.rs.wordMax c.val) {z : RustParserRecursive.Parsed}
    {nodes depth : Nat}
    (parsed : ParserSites.parse (MatchConfig.request j c).policy j.pattern = .ok z)
    (count : (treeSize z.expr).nodes ≤ nodes)
    (nesting : (treeSize z.expr).repeatDepth ≤ depth)
    (states : stateBound nodes depth c.val.maxRepeat ≤ j.rs.stateSlots)
    (word : stateBound nodes depth c.val.maxRepeat ≤ j.rs.wordMax)
    (edges : 2 * stateBound nodes depth c.val.maxRepeat ≤ j.rs.edgeSlots)
    (layout : stateBound nodes depth c.val.maxRepeat ≤ 2^56) :
    ∃ (graph : RustNfaArena.Nfa)
      (finished : MatchRelC2Compile.Trace.Fragment j.rs),
      MatchRelC2Compile.pinnedRoot.execute MatchRelC2Compile.pinnedBuilder.buildFrom
        j.rs (RustParserAnchors.eraseAnchors z.expr) = some graph ∧
      MatchRelC2Compile.Trace.buildFrom MatchRelC2Compile.pinnedBuilder j.rs (.initial j.rs)
        (RustParserAnchors.eraseAnchors z.expr) = some finished ∧
      finished.graph = graph ∧
      ∀ snapshot ∈ finished.storage.history.snapshots, ArenaLayouts snapshot := by
  have room := parsed_tree_room parsed count nesting states word edges
  have bound := (cost_bounds (word := j.rs.wordMax) (parsed_admissible parsed) count nesting).1
  exact MatchRelC2Compile.Trace.configured_build_layouts size parsed room
    (state_plan_suffices (bound.trans layout))

end RegexRel.MatchRelC2TreePatternSlots
