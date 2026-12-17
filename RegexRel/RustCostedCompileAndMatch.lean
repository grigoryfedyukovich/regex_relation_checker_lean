module

public import RegexRel.RustCostedBoundedRecursiveBuilder

@[expose] public section

namespace RegexRel.RustCostedCompileAndMatch

open RustAstAdapter (Expr)
open RustNfaArena (Resources Nfa)
open RustNfaCompile (BuildEnvelope SourceAdmissible fromExpr buildFrom stateCost edgeCost)
open RustCostedExecution (Metered)
open RustCostedCompiledMatching (compiledMatch matchingBudget admitted_compiled_match_contract)
open RustNfaLabelBudget (Covers)
open RustCostedAcceptance (matchesCost)
open RustCostedPlanner (planCost plan_cost_contract)
open RustCostedBoundedRecursiveBuilder (boundedBuilder builderWorkBudget bounded_builder_contract)

/-- The outer depth plan is charged once, in addition to every preflight
and branch already counted inside the recursive builder. -/
def compileCost (resources : Resources) (source : Expr) : Metered (Option Nfa) :=
  let plan := planCost resources.wordMax source
  let built := boundedBuilder plan.result.depth resources [] source
  ⟨built.result,plan.work+built.work⟩

def compileBudget (resources : Resources) (source : Expr) : Nat :=
  (planCost resources.wordMax source).work +
    builderWorkBudget resources (RustNfaCompile.plan resources.wordMax source).depth source

theorem compile_cost_contract (resources : Resources) (source : Expr) :
    (compileCost resources source).result = fromExpr resources source ∧
    (compileCost resources source).work ≤ compileBudget resources source := by
  have planned := (plan_cost_contract resources.wordMax source).1
  have contract := bounded_builder_contract resources (RustNfaCompile.plan resources.wordMax source).depth
  have result := contract [] source
  unfold compileCost compileBudget
  simp only [planned]
  exact ⟨result.1,Nat.add_le_add_left result.2.1 _⟩

def compileAndMatchCost (resources : Resources) (source : Expr) (word : List Scalar) :
    Metered (Option Bool) :=
  let compiled := compileCost resources source
  match compiled.result with
  | none => ⟨none,compiled.work⟩
  | some graph =>
    let checked := matchesCost graph resources.stateSlots word
    ⟨checked.result,compiled.work+checked.work⟩

theorem compile_and_match_result_exact (resources : Resources) (source : Expr) (word : List Scalar) :
    (compileAndMatchCost resources source word).result =
      (compiledMatch resources source word).bind (fun result => result.result) := by
  have exact := (compile_cost_contract resources source).1
  dsimp only [compileAndMatchCost,compiledMatch]
  rw [exact]
  cases fromExpr resources source <;> rfl

theorem rejected_compile_and_match_cost (resources : Resources) (source : Expr)
    (word : List Scalar) (rejected : fromExpr resources source = none) :
    (compileAndMatchCost resources source word).result = none ∧
      (compileAndMatchCost resources source word).work ≤ compileBudget resources source := by
  obtain ⟨exact,work⟩ := compile_cost_contract resources source
  simp only [compileAndMatchCost,exact,rejected]
  exact ⟨trivial,work⟩

theorem admitted_compile_and_match_work (resources : Resources) (source : Expr)
    (admitted : SourceAdmissible resources.wordMax source) (envelope : BuildEnvelope resources [] source)
    (width : Nat) (labels : Covers width source) (word : List Scalar) :
    ∃ answer, (compileAndMatchCost resources source word).result = some answer ∧
      (answer = true ↔ word ∈ source.denote) ∧
      (compileAndMatchCost resources source word).work ≤ compileBudget resources source +
        matchingBudget (stateCost resources.wordMax source) (edgeCost resources.wordMax source) width word.length := by
  obtain ⟨matched,answer,computed,result,meaning,work⟩ :=
    admitted_compiled_match_contract resources source admitted envelope width labels word
  have compileWork := (compile_cost_contract resources source).2
  refine ⟨answer,?_,meaning,?_⟩
  · rw [compile_and_match_result_exact,computed]
    exact result
  · unfold compiledMatch at computed
    cases built : fromExpr resources source with
    | none => simp [built] at computed
    | some graph =>
      rw [built,Option.map_some,Option.some.injEq] at computed
      subst matched
      simp only [compileAndMatchCost,(compile_cost_contract resources source).1,built]
      exact Nat.add_le_add compileWork work

end RegexRel.RustCostedCompileAndMatch
