module

public import RegexRel.MatchRelC2WeightedPatternSlots

@[expose] public section

namespace RegexRel.MatchRelC2WeightedPatternControls

open RustAstAdapter (Expr zeroSpan)
open RustNfaCompile (plan stateCost)
open MatchRelC2TreePatternSlots (treeSize)
open MatchRelC2WeightedPatternSlots (weightedNodes weightedStateBound repeatCopies repeatWeight)

def policy : RegexSourceLanguage.Policy := ⟨.ascii, false, 8, 255⟩

def resources : RustNfaArena.Resources := ⟨64, 128, 255⟩

def observedSlots (pattern : String) : Option (Nat × Nat × Nat × Nat) := do
  let parsed ← (ParserSites.parse policy pattern).toOption
  let graph ← MatchRelC2Compile.pinnedRoot.execute MatchRelC2Compile.pinnedBuilder.buildFrom
    resources (RustParserAnchors.eraseAnchors parsed.expr)
  pure ((treeSize parsed.expr).nodes, weightedNodes parsed.expr,
    graph.states.length, RustNfaArena.edgeCount graph.states)

theorem nested_ordinary_quantifiers :
    observedSlots "((a*)+)?" = some (4, 4, 11, 14) := by cbv

theorem nested_bounded_quantifiers :
    observedSlots "(a{3}){3}" = some (3, 13, 26, 25) := by cbv

theorem skipped_bounded_body :
    observedSlots "(a{8}){0}" = some (3, 1, 2, 1) := by cbv

def starTower : Nat → Expr
  | 0 => .empty zeroSpan
  | height + 1 => .repeat (starTower height) 0 none zeroSpan

/-- For every nesting height, a single extra state would attain the
weighted bound on this family. -/
theorem star_tower_sharp (word height : Nat) :
    stateCost word (starTower height) + 1 = weightedStateBound (starTower height) ∧
      weightedStateBound (starTower height) = 3 * (height + 1) := by
  induction height with
  | zero =>
    simp [starTower, stateCost, plan, weightedStateBound, weightedNodes]
  | succ height ih =>
    simp only [starTower, weightedStateBound, weightedNodes, repeatWeight, repeatCopies,
      Nat.max_eq_left (Nat.zero_le 1), Nat.one_mul, stateCost, plan] at *
    omega

def squareRepeat (copies : Nat) : Expr :=
  .repeat (.repeat (.empty zeroSpan) copies (some copies) zeroSpan) copies (some copies) zeroSpan

/-- Exact nested repeats yield quadratic compiled state growth on a
three-node source tree. -/
theorem square_repeat_sharp (word copies : Nat) :
    stateCost word (squareRepeat copies) = 2 * (copies^2 + copies + 1) ∧
      weightedStateBound (squareRepeat copies) = 3 * (copies^2 + copies + 1) := by
  simp only [squareRepeat, stateCost, plan, weightedStateBound, weightedNodes, repeatWeight,
    repeatCopies, Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.max_eq_left (Nat.zero_le 1)]
  constructor
  · rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2, pow_two, Nat.add_mul,
      Nat.add_mul, Nat.one_mul]
    omega
  · congr 1
    simp only [Nat.mul_one, Nat.mul_add, pow_two]
    omega

end RegexRel.MatchRelC2WeightedPatternControls
