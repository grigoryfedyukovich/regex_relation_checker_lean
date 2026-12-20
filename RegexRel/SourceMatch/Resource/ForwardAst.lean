module

public import RegexRel.SourceMatch.Resource.ForwardParser

/-! Retained AST heap after successful parsing. Subtree ownership moves into
the parent expression vector or a repeat box. A vector cell covers the
child's inline expression, while the child's own allocations are charged
recursively. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource

open RustAstAdapter (Expr)
open MatchRelB2MirSyntaxBudget (treeSize forestSize)
open MatchRelC1NfaResource (requestCeiling)

def retainedLabelBytes : Nat := 8 * requestCeiling 4 0x110000

def retainedNodeAllowance : Nat := 288 + retainedLabelBytes

mutual
  def retainedAstBytes : Expr → Nat
    | .empty _ | .literal _ _ | .anchorStart _ | .anchorEnd _ => 0
    | .charSet _ _ => retainedLabelBytes
    | .concat parts _ | .alt parts _ =>
      48 * requestCeiling 4 parts.length + retainedForestBytes parts
    | .repeat child _ _ _ => 48 + retainedAstBytes child
  termination_by expr => sizeOf expr
  decreasing_by all_goals (simp_wf; omega)

  def retainedForestBytes : List Expr → Nat
    | [] => 0
    | first :: rest => retainedAstBytes first + retainedForestBytes rest
  termination_by parts => sizeOf parts
  decreasing_by all_goals (simp_wf <;> omega)
end

private theorem retained_vector {parts : List Expr}
    (h : retainedForestBytes parts + 96 * parts.length ≤
      retainedNodeAllowance * (forestSize parts).nodes) :
    48 * requestCeiling 4 parts.length + retainedForestBytes parts + 96 ≤
      retainedNodeAllowance * ((forestSize parts).nodes + 1) := by
  have vectorBytes : 48 * requestCeiling 4 parts.length ≤ 192 + 96 * parts.length := by
    unfold requestCeiling
    omega
  rw [Nat.mul_add, Nat.mul_one]
  unfold retainedNodeAllowance at *
  omega

mutual
  theorem retained_ast_bytes_le : ∀ expr,
      retainedAstBytes expr + 96 ≤ retainedNodeAllowance * (treeSize expr).nodes
    | .empty _ | .literal _ _ | .anchorStart _ | .anchorEnd _ | .charSet _ _ => by
      simp only [retainedAstBytes, treeSize, Nat.mul_one, retainedNodeAllowance]
      omega
    | .concat parts _ | .alt parts _ => by
      simpa only [retainedAstBytes, treeSize] using retained_vector (retained_forest_bytes_le parts)
    | .repeat child _ _ _ => by
      have childBudget := retained_ast_bytes_le child
      simp only [retainedAstBytes, treeSize, Nat.mul_add, Nat.mul_one]
      unfold retainedNodeAllowance at *
      omega
  termination_by expr => sizeOf expr
  decreasing_by all_goals (simp_wf; omega)

  theorem retained_forest_bytes_le : ∀ parts,
      retainedForestBytes parts + 96 * parts.length ≤ retainedNodeAllowance * (forestSize parts).nodes
    | [] => by simp [retainedForestBytes, forestSize]
    | part :: rest => by
      have first := retained_ast_bytes_le part
      have tail := retained_forest_bytes_le rest
      simp only [retainedForestBytes, List.length_cons, forestSize, Nat.mul_add, Nat.mul_one]
      omega
  termination_by parts => sizeOf parts
  decreasing_by all_goals (simp_wf <;> omega)
end

def retainedPatternBytes (pattern : String) : Nat := retainedNodeAllowance * (scalarSlots pattern + 2)

theorem retained_ast_from_prepare {cfg : MatchRelG3RawNfa.NativeConfig} {pattern subject : String}
    {tree : RustParserRecursive.Parsed} (prepared : prepare cfg pattern subject = .ok tree) :
    retainedAstBytes tree.expr ≤ retainedPatternBytes pattern := by
  have nodes := (parser_exact_syntax_bounds prepared).2.1
  have reduced := Nat.le_add_right (retainedAstBytes tree.expr) 96
  exact (reduced.trans (retained_ast_bytes_le _)).trans (Nat.mul_le_mul_left _ nodes)

end RegexRel.SourceMatch.Resource
