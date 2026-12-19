module

public import RegexRel.MatchRelC2InputPatternSlots

@[expose] public section

namespace RegexRel.MatchRelC2WeightedPatternSlots

open RustAstAdapter (Expr Span)
open RustNfaCompile (plan plans stateCost edgeCost)
open RustSourceCandidates (subexprs mem_subexprs_concat mem_subexprs_alt mem_subexprs_repeat)
open MatchRelC2TreePatternSlots (treeSize forestSize)

/-- The number of constructed body fragments. For an ordered bounded
repeat, the mandatory and optional counts add to the upper endpoint. -/
def repeatCopies (lower : Nat) : Option Nat → Nat
  | none => max 1 lower
  | some upper => lower + (upper - lower)

/-- One unit for a repeat wrapper, or one per optional fragment when
that number is larger. Each unit permits three state slots. -/
def repeatWeight (lower : Nat) : Option Nat → Nat
  | none => 1
  | some upper => max 1 (upper - lower)

mutual
  /-- A weighted sum of the source nodes. A node's unit contribution is
  multiplied by the actual body-copy counts of its enclosing repeats. -/
  def weightedNodes : Expr → Nat
    | .empty _ | .literal _ _ | .charSet _ _ | .anchorStart _ | .anchorEnd _ => 1
    | .concat parts _ | .alt parts _ => 1 + weightedForest parts
    | .repeat body lower upper _ =>
      repeatWeight lower upper + repeatCopies lower upper * weightedNodes body
  termination_by expr => sizeOf expr
  decreasing_by all_goals (simp_wf; omega)

  def weightedForest : List Expr → Nat
    | [] => 0
    | first :: rest => weightedNodes first + weightedForest rest
  termination_by forest => sizeOf forest
  decreasing_by
    all_goals simp_wf
    omega
end

def weightedStateBound (expr : Expr) : Nat := 3 * weightedNodes expr

private theorem repeat_state_bound (word : Nat) (body : Expr)
    (lower : Nat) (upper : Option Nat) (span : Span) :
    stateCost word (.repeat body lower upper span) ≤
      3 * repeatWeight lower upper + repeatCopies lower upper * stateCost word body := by
  cases upper with
  | none => simp [stateCost, plan, repeatWeight, repeatCopies]
  | some high =>
    have overhead : 2 + (high - lower) ≤ 3 * max 1 (high - lower) := by omega
    simp only [stateCost, plan, repeatWeight, repeatCopies, Nat.add_mul,
      Nat.mul_add, Nat.mul_one]
    omega

mutual
  theorem weighted_states (word : Nat) : (expr : Expr) →
      stateCost word expr ≤ weightedStateBound expr
    | .empty _ | .literal _ _ | .charSet _ _ | .anchorStart _ | .anchorEnd _ => by
      simp [stateCost, plan, weightedStateBound, weightedNodes]
    | .concat [] _ => by simp [stateCost, plan, weightedStateBound, weightedNodes, weightedForest]
    | .concat (first :: tail) _ => by
      have children := weighted_forest_states word (first :: tail)
      simp only [stateCost, plan, weightedStateBound, weightedNodes, Nat.mul_add]
      omega
    | .alt branches _ => by
      have children := weighted_forest_states word branches
      simp only [stateCost, plan, weightedStateBound, weightedNodes, Nat.mul_add]
      omega
    | .repeat body lower upper span => by
      have bodyBound := weighted_states word body
      have repeated := repeat_state_bound word body lower upper span
      have scaled := Nat.mul_le_mul_left (repeatCopies lower upper) bodyBound
      unfold weightedStateBound at scaled ⊢
      rw [weightedNodes, Nat.mul_add, Nat.mul_left_comm 3]
      exact repeated.trans (Nat.add_le_add_left scaled _)
  termination_by expr => sizeOf expr
  decreasing_by all_goals (simp_wf; omega)

  theorem weighted_forest_states (word : Nat) : (forest : List Expr) →
      (plans word forest).states ≤ 3 * weightedForest forest
    | [] => by simp [plans, weightedForest]
    | first :: tail => by
      simpa only [stateCost, plans, weightedStateBound, weightedForest, Nat.mul_add] using
        Nat.add_le_add (weighted_states word first) (weighted_forest_states word tail)
  termination_by forest => sizeOf forest
  decreasing_by
    all_goals simp_wf
    omega
end

theorem weighted_cost_bounds (word : Nat) (expr : Expr) :
    stateCost word expr ≤ weightedStateBound expr ∧
      edgeCost word expr ≤ 2 * weightedStateBound expr :=
  ⟨weighted_states word expr, (RustNfaCompile.uniform_edge_bound word expr).trans
    (Nat.mul_le_mul_left 2 (weighted_states word expr))⟩

theorem weighted_room {expr : Expr} {rs : RustNfaArena.Resources}
    (states : weightedStateBound expr ≤ rs.stateSlots)
    (word : weightedStateBound expr ≤ rs.wordMax)
    (edges : 2 * weightedStateBound expr ≤ rs.edgeSlots) :
    MatchArena.Room rs expr := by
  have ⟨stateBound, edgeBound⟩ := weighted_cost_bounds rs.wordMax expr
  exact ⟨stateBound.trans states, stateBound.trans word, edgeBound.trans edges⟩

/-- Every repeat builds at most one instance of its body. This includes
star (0, none), plus (1, none), optional (0, some 1), and exact zero. -/
def SingleCopy (expr : Expr) : Prop :=
  ∀ body lower upper span, .repeat body lower upper span ∈ subexprs expr →
    repeatCopies lower upper ≤ 1

private theorem single_copy_weight {lower : Nat} {upper : Option Nat}
    (one : repeatCopies lower upper ≤ 1) :
    repeatWeight lower upper = 1 := by
  cases upper with
  | none => rfl
  | some high =>
    simp only [repeatCopies] at one
    simp only [repeatWeight]
    omega

mutual
  theorem single_copy_nodes : (expr : Expr) → SingleCopy expr →
      weightedNodes expr ≤ (treeSize expr).nodes
    | .empty _, _ | .literal _ _, _ | .charSet _ _, _
    | .anchorStart _, _ | .anchorEnd _, _ => by simp [weightedNodes, treeSize]
    | .concat parts span, one => by
      have children : ∀ child ∈ parts, SingleCopy child :=
        fun child member body lower upper s occurs =>
          one body lower upper s ((mem_subexprs_concat _ parts span).mpr
            (.inr ⟨child, member, occurs⟩))
      have bound := single_copy_forest parts children
      simp only [weightedNodes, treeSize]
      omega
    | .alt branches span, one => by
      have children : ∀ child ∈ branches, SingleCopy child :=
        fun child member body lower upper s occurs =>
          one body lower upper s ((mem_subexprs_alt _ branches span).mpr
            (.inr ⟨child, member, occurs⟩))
      have bound := single_copy_forest branches children
      simp only [weightedNodes, treeSize]
      omega
    | .repeat body lower upper span, one => by
      have child : SingleCopy body :=
        fun child lo hi s occurs =>
          one child lo hi s ((mem_subexprs_repeat _ body lower upper span).mpr (.inr occurs))
      have copies := one body lower upper span (RustSourceCandidates.root_mem_subexprs _)
      have scaled := Nat.mul_le_mul_right (weightedNodes body) copies
      have bound := single_copy_nodes body child
      simp only [weightedNodes, treeSize, single_copy_weight copies]
      simp only [Nat.one_mul] at scaled
      omega
  termination_by expr _ => sizeOf expr
  decreasing_by all_goals (simp_wf; omega)

  theorem single_copy_forest : (forest : List Expr) →
      (∀ child ∈ forest, SingleCopy child) → weightedForest forest ≤ (forestSize forest).nodes
    | [], _ => by simp [weightedForest, forestSize]
    | first :: tail, one => by
      have headBound := single_copy_nodes first (one first List.mem_cons_self)
      have tailBound := single_copy_forest tail
        (fun child member => one child (List.mem_cons_of_mem _ member))
      simpa only [weightedForest, forestSize] using Nat.add_le_add headBound tailBound
  termination_by forest _ => sizeOf forest
  decreasing_by
    all_goals simp_wf
    omega
end

theorem single_copy_input_costs {policy : RegexSourceLanguage.Policy} {pattern : String}
    {parsed : RustParserRecursive.Parsed} (word : Nat)
    (success : ParserSites.parse policy pattern = .ok parsed)
    (one : SingleCopy parsed.expr) :
    stateCost word parsed.expr ≤ 3 * (pattern.toList.length + 2) ∧
      edgeCost word parsed.expr ≤ 6 * (pattern.toList.length + 2) := by
  have nodes := (single_copy_nodes parsed.expr one).trans
    (MatchRelC2InputPatternSlots.parsed_tree_measures success).1
  have ⟨states, edges⟩ := weighted_cost_bounds word parsed.expr
  have bound := Nat.mul_le_mul_left 3 nodes
  exact ⟨states.trans bound, by
    simpa only [← Nat.mul_assoc] using edges.trans (Nat.mul_le_mul_left 2 bound)⟩

end RegexRel.MatchRelC2WeightedPatternSlots
