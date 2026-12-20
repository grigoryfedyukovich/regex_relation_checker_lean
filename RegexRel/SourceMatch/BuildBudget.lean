module

public import RegexRel.MatchRelG3RawApiCompletion
public import RegexRel.MatchRelC2InputPatternSlots

/-!
# Builder preflight independent of any observed graph

A parsed tree provides the precise structural costs. An alternative
sufficient bound requires just the input and the raw repeat policy,
including a zero limit. The stack bound counts concurrent recursive
build calls. A repeated child is called sequentially.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Build

open RustNfaArena (Resources)
open RustAstAdapter (Expr)
open RustParserRecursive (Parsed)
open RustNfaCompile (plan plans stateCost edgeCost SourceAdmissible plans_child)
open MatchRelC1NfaResource (PlanLayouts layout_mono request_ceiling_mono word_increment FitsWord)
open MatchRelC2InputPatternSlots (inputStateBound parsed_tree_measures)
open MatchRelC2TreePatternSlots (cost_bounds treeSize forestSize)
open MatchRelG3RawNfa (NativeConfig)

def Space (rs : Resources) (tree : Parsed) : Prop :=
  MatchArena.Room rs tree.expr ∧
    PlanLayouts (stateCost rs.wordMax tree.expr) (edgeCost rs.wordMax tree.expr)

def bound (cfg : NativeConfig) (pattern : String) : Nat :=
  inputStateBound pattern.toList.length (max 1 cfg.policy.maxRepeat)

def InputSpace (rs : Resources) (cfg : NativeConfig) (pattern : String) : Prop :=
  bound cfg pattern ≤ rs.stateSlots ∧ bound cfg pattern ≤ rs.wordMax ∧
    2 * bound cfg pattern ≤ rs.edgeSlots ∧ PlanLayouts (bound cfg pattern) (2 * bound cfg pattern)

variable {rs : Resources} {cfg : NativeConfig} {pattern : String} {tree : Parsed}

theorem input_costs (success : ParserSites.parse cfg.policy pattern = .ok tree) (word : Nat) :
    stateCost word tree.expr ≤ bound cfg pattern ∧
      edgeCost word tree.expr ≤ 2 * bound cfg pattern := by
  have syntactic := RustParserSound.whole_admitted cfg.policy pattern (max 1 cfg.policy.maxRepeat)
    (Nat.le_max_left ..) (Nat.le_max_right ..) tree ((ParserSites.parse_ok ..).mp success)
  obtain ⟨nodes, depth⟩ := parsed_tree_measures success
  exact cost_bounds syntactic nodes depth

theorem InputSpace.space (enough : InputSpace rs cfg pattern)
    (success : ParserSites.parse cfg.policy pattern = .ok tree) : Space rs tree := by
  obtain ⟨slots, word, edges, layouts⟩ := enough
  obtain ⟨numStates, numEdges⟩ := input_costs (cfg := cfg) success rs.wordMax
  exact ⟨⟨numStates.trans slots, numStates.trans word, numEdges.trans edges⟩,
    ⟨layout_mono (request_ceiling_mono numStates) layouts.stateGrowth,
     layout_mono (request_ceiling_mono numEdges) layouts.transitionGrowth⟩⟩

mutual
  theorem depth_nodes (word : Nat) : ∀ expr,
      (plan word expr).depth ≤ (treeSize expr).nodes
    | .empty _ | .literal _ _ | .charSet _ _ | .anchorStart _ | .anchorEnd _ =>
      by simp [plan, treeSize]
    | .concat [] _ => by simp [plan, treeSize, forestSize]
    | .concat (x :: xs) _ => by
      simpa only [plan, treeSize, Nat.add_le_add_iff_right] using forest_depth_nodes word (x :: xs)
    | .alt xs _ => by
      simpa only [plan, treeSize, Nat.add_le_add_iff_right] using forest_depth_nodes word xs
    | .repeat body _ upper _ => by
      cases upper <;> simpa only [plan, treeSize, Nat.add_le_add_iff_right] using depth_nodes word body
  termination_by expr => sizeOf expr
  decreasing_by all_goals (simp_wf; omega)

  theorem forest_depth_nodes (word : Nat) : ∀ xs,
      (plans word xs).depth ≤ (forestSize xs).nodes
    | [] => by simp [plans, forestSize]
    | x :: xs => by
      have head := depth_nodes word x
      have tail := forest_depth_nodes word xs
      simp only [plans, forestSize]
      omega
  termination_by xs => sizeOf xs
  decreasing_by all_goals simp_wf
                omega
end

/-- The current child path, counted from a live root frame. This
overapproximates zero-copy repeats by allowing descent into the body. -/
inductive Active (root : Expr) : Expr → Nat → Prop where
  | entry : Active root root 1
  | concat {parts span depth child} : Active root (.concat parts span) depth →
      child ∈ parts → Active root child (depth + 1)
  | alt {parts span depth child} : Active root (.alt parts span) depth →
      child ∈ parts → Active root child (depth + 1)
  | repeat {body lower upper span depth} : Active root (.repeat body lower upper span) depth →
      Active root body (depth + 1)

theorem depth_pos (word : Nat) (expr : Expr) : 0 < (plan word expr).depth := by
  cases expr with
  | concat parts => cases parts <;> simp [plan]
  | «repeat» _ _ upper => cases upper <;> simp [plan]
  | _ => simp [plan]

theorem Active.bounds {word : Nat} {root child : Expr} {frames : Nat}
    (called : Active root child frames) (accepted : SourceAdmissible word root) :
    SourceAdmissible word child ∧
      frames + (plan word child).depth ≤ (plan word root).depth + 1 := by
  induction called with
  | entry => exact ⟨accepted, by omega⟩
  | @concat parts span depth child _ present ih =>
    cases parts with
    | nil => cases present
    | cons x xs =>
      simp only [SourceAdmissible, plan] at ih
      obtain ⟨valid, smaller⟩ := plans_child word _ _ present ih.1
      exact ⟨valid, by omega⟩
  | alt _ present ih =>
    simp only [SourceAdmissible, plan] at ih
    obtain ⟨valid, smaller⟩ := plans_child word _ _ present ih.1
    exact ⟨valid, by omega⟩
  | @«repeat» body lower upper span depth _ ih =>
    cases upper <;> simp only [SourceAdmissible, plan, Bool.and_eq_true] at ih <;>
      exact ⟨ih.1.1, by omega⟩

theorem stack_bound {policy : RegexSourceLanguage.Policy} {word frames : Nat} {child : Expr}
    (success : ParserSites.parse policy pattern = .ok tree)
    (accepted : SourceAdmissible word tree.expr) (called : Active tree.expr child frames) :
    frames ≤ pattern.toList.length + 2 := by
  have depth := (called.bounds accepted).2
  have pos := depth_pos word child
  have syntactic := (depth_nodes word tree.expr).trans (parsed_tree_measures success).1
  omega

/-- Every live half-open iteration has a machine-representable successor,
even when the endpoint equals usize::MAX. -/
def RangeSafe (lo hi : Nat) : Prop :=
  lo ≤ hi ∧ FitsWord hi ∧ ∀ i, lo ≤ i → i < hi →
    (BitVec.ofNat 64 i + 1).toNat = i + 1

theorem range_safe {lo hi : Nat} (ordered : lo ≤ hi) (fit : hi ≤ MatchRelG3CliEndpoint.wordMax) :
    RangeSafe lo hi := by
  have capacity : FitsWord hi := fit.trans_lt (by decide)
  exact ⟨ordered, capacity, fun _ _ step => word_increment step capacity⟩

theorem repeat_ranges {root body : Expr} {lo span frames} {upper : Option Nat}
    (accepted : SourceAdmissible MatchRelG3CliEndpoint.wordMax root)
    (called : Active root (.repeat body lo upper span) frames) :
    RangeSafe 0 lo ∧ ∀ hi, upper = some hi → RangeSafe lo hi := by
  have admitted := (called.bounds accepted).1
  cases upper with
  | none =>
    simp only [SourceAdmissible, plan, Bool.and_eq_true, decide_eq_true_eq] at admitted
    exact ⟨range_safe (Nat.zero_le _) admitted.2, by simp⟩
  | some hi =>
    simp only [SourceAdmissible, plan, Bool.and_eq_true, decide_eq_true_eq] at admitted
    obtain ⟨_, order, fits⟩ := admitted
    refine ⟨range_safe (Nat.zero_le _) (order.trans fits), ?_⟩
    rintro finish eq
    cases eq
    exact range_safe order fits

end RegexRel.SourceMatch.Build
