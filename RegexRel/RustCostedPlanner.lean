module

public import RegexRel.RustCostedCompiledMatching

@[expose] public section

namespace RegexRel.RustCostedPlanner

open RustAstAdapter (Expr)
open RustNfaArena (labelAdmitted)
open RustNfaCompile (Plan plan plans)
open RustSourceCandidates (subexprs)
open RustCostedExecution (Metered)

/-- Charge one unit per source node, one per child-list item, and a
conservative full label scan at a character set. Numeric operations
on plan counters are included in the abstract node unit. -/
def nodeWork : Expr → Nat
  | .concat parts _ | .alt parts _ => 1 + parts.length
  | .charSet set _ => 1 + set.val.length
  | _ => 1

mutual
  def planCost (limit : Nat) : Expr → Metered Plan
    | .empty _ | .literal _ _ | .anchorStart _ | .anchorEnd _ => ⟨⟨2,1,1,true⟩,1⟩
    | .charSet set _ => ⟨⟨2,if set.val.isEmpty then 0 else 1,1,labelAdmitted set⟩,1+set.val.length⟩
    | .concat [] _ => ⟨⟨2,1,1,true⟩,1⟩
    | .concat (first::rest) _ =>
      let children := plansCost limit (first::rest)
      let p := children.result
      ⟨⟨p.states,p.edges+rest.length,p.depth+1,p.admitted⟩,1+children.work⟩
    | .alt children _ =>
      let measured := plansCost limit children
      let p := measured.result
      ⟨⟨2+p.states,p.edges+2*children.length,p.depth+1,p.admitted⟩,1+measured.work⟩
    | .repeat body minimum maximum _ =>
      let measured := planCost limit body
      let child := measured.result
      let p := match maximum with
        | none =>
          ⟨3 + max 1 minimum * child.states,
            if minimum = 0 then 5 + child.edges else 3 + minimum * child.edges + minimum,
            child.depth + 1, child.admitted && decide (minimum ≤ limit)⟩
        | some upper =>
          ⟨2 + minimum * child.states + (upper - minimum) * (1 + child.states),
            1 + (minimum * child.edges + minimum) + (upper - minimum) * (child.edges + 3),
            child.depth + 1, child.admitted && decide (minimum ≤ upper ∧ upper ≤ limit)⟩
      ⟨p,1+measured.work⟩
  termination_by expression => sizeOf expression
  decreasing_by all_goals simp_wf; all_goals omega

  def plansCost (limit : Nat) : List Expr → Metered Plan
    | [] => ⟨⟨0,0,0,true⟩,0⟩
    | first::rest =>
      let a := planCost limit first
      let b := plansCost limit rest
      ⟨⟨a.result.states+b.result.states,a.result.edges+b.result.edges,max a.result.depth b.result.depth,
        a.result.admitted && b.result.admitted⟩,1+a.work+b.work⟩
  termination_by expressions => sizeOf expressions
  decreasing_by all_goals simp_wf; all_goals omega
end

/-- The costed planner preserves the compiler's complete preflight plan.
The node charge uses source preorder and covers both child-list
traversal and label-interval inspections. -/
theorem plan_cost_contract (limit : Nat) (source : Expr) :
    (planCost limit source).result = plan limit source ∧
      (planCost limit source).work = ((subexprs source).map nodeWork).sum := by
  induction source using Expr.rec
    (motive_2 := fun items => (plansCost limit items).result = plans limit items ∧
      (plansCost limit items).work = items.length + ((items.flatMap subexprs).map nodeWork).sum) with
  | empty span | literal value span | charSet value span | anchorStart span | anchorEnd span =>
    simp [planCost,plan,subexprs,nodeWork]
  | concat parts span ih =>
    cases parts with
    | nil => simp [planCost,plan,subexprs,nodeWork]
    | cons first rest =>
      obtain ⟨same,work⟩ := ih
      constructor
      · simp [planCost,plan,same]
      · simp only [planCost,subexprs,List.map_cons,List.sum_cons,nodeWork,work]
        omega
  | alt branches span ih =>
    obtain ⟨same,work⟩ := ih
    constructor
    · simp [planCost,plan,same]
    · simp only [planCost,subexprs,List.map_cons,List.sum_cons,nodeWork,work]
      omega
  | «repeat» body minimum maximum span ih =>
    obtain ⟨same,work⟩ := ih
    cases maximum <;> simp [planCost,plan,subexprs,nodeWork,same,work]
  | nil => simp [plansCost,plans]
  | cons first rest ihFirst ihRest =>
    obtain ⟨exactFirst,workFirst⟩ := ihFirst
    obtain ⟨exactRest,workRest⟩ := ihRest
    constructor
    · simp [plansCost,plans,exactFirst,exactRest]
    · simp only [plansCost,workFirst,workRest,List.length_cons,List.flatMap_cons,List.map_append,List.sum_append]
      omega

end RegexRel.RustCostedPlanner
