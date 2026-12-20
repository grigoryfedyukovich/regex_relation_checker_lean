module

public import RegexRel.RustNfaCompile

/-! The number of build invocations through the recursive AST dispatcher.
Numeric repeat helper loops are charged by the number of body invocations.
The peak number of active build invocations is accounted separately. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource

open RustAstAdapter (Expr)
open RustNfaCompile (plan plans stateCost)

mutual
  def buildCalls : Expr → Nat
    | .empty _ | .literal _ _ | .charSet _ _ | .anchorStart _ | .anchorEnd _ => 1
    | .concat parts _ | .alt parts _ => 1 + forestCalls parts
    | .repeat body lower upper _ =>
      1 + (upper.getD (max 1 lower)) * buildCalls body
  termination_by expr => sizeOf expr
  decreasing_by all_goals (simp_wf <;> omega)

  def forestCalls : List Expr → Nat
    | [] => 0
    | part :: rest => buildCalls part + forestCalls rest
  termination_by parts => sizeOf parts
  decreasing_by all_goals (simp_wf <;> omega)
end

private theorem branch_work {calls states depth : Nat}
    (h : calls ≤ depth * states) (positive : 1 ≤ states) :
    1 + calls ≤ (depth + 1) * states := by
  rw [Nat.add_mul]
  omega

private theorem copy_work {calls states depth copies : Nat}
    (h : calls ≤ depth * states) :
    copies * calls ≤ depth * (copies * states) := by
  rw [← Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ h

mutual
  theorem build_calls_le (word : Nat) : ∀ expr,
      buildCalls expr ≤ (plan word expr).depth * (plan word expr).states
    | .empty _ | .literal _ _ | .charSet _ _ | .anchorStart _ | .anchorEnd _ =>
      by simp [buildCalls, plan]
    | .concat [] _ => by simp [buildCalls, forestCalls, plan]
    | .concat (part :: rest) _ => by
      have positive := (RustNfaCompile.plan_positive word (.concat (part :: rest) ⟨0,0⟩)).2
      simp only [stateCost, plan] at positive
      simpa only [buildCalls, plan] using
        branch_work (forest_calls_le word (part :: rest)) positive
    | .alt parts _ => by
      have storage : (plans word parts).states ≤ 2 + (plans word parts).states := by omega
      simpa only [buildCalls, plan] using
        branch_work ((forest_calls_le word parts).trans (Nat.mul_le_mul_left _ storage)) (by omega)
    | .repeat body lower none _ => by
      have recursive := copy_work (copies := max 1 lower) (build_calls_le word body)
      have storage : max 1 lower * (plan word body).states ≤
          3 + max 1 lower * (plan word body).states := by omega
      simpa only [buildCalls, Option.getD_none, plan] using
        branch_work (recursive.trans (Nat.mul_le_mul_left _ storage)) (by omega)
    | .repeat body lower (some upper) _ => by
      have recursive := copy_work (copies := upper) (build_calls_le word body)
      let states := (plan word body).states
      have enough : upper ≤ lower + (upper - lower) := by omega
      have storage : upper * states ≤ 2 + lower * states + (upper - lower) * (1 + states) := by
        apply (Nat.mul_le_mul_right states enough).trans
        rw [Nat.add_mul, Nat.mul_add]
        omega
      simpa only [buildCalls, Option.getD_some, plan] using
        branch_work (recursive.trans (Nat.mul_le_mul_left _ storage)) (by omega)
  termination_by expr => sizeOf expr
  decreasing_by all_goals (simp_wf <;> omega)

  theorem forest_calls_le (word : Nat) : ∀ parts,
      forestCalls parts ≤ (plans word parts).depth * (plans word parts).states
    | [] => by simp [forestCalls, plans]
    | part :: rest => by
      have head := (build_calls_le word part).trans
        (Nat.mul_le_mul_right _ (Nat.le_max_left (plan word part).depth (plans word rest).depth))
      have tail := (forest_calls_le word rest).trans
        (Nat.mul_le_mul_right _ (Nat.le_max_right (plan word part).depth (plans word rest).depth))
      rw [forestCalls, plans, Nat.mul_add]
      exact Nat.add_le_add head tail
  termination_by parts => sizeOf parts
  decreasing_by all_goals (simp_wf <;> omega)
end

end RegexRel.SourceMatch.Resource
