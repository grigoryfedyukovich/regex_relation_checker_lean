module

public import RegexRel.AlgorithmAgreement
public import RegexRel.RelationModel.Semantics

@[expose] public section

namespace RegexRel.RelationModel

open RegexScalarCodec (Operand QueryInput)
open RustAstAdapter (Atom)

@[instance_reducible] noncomputable def scalarFintype : Fintype Scalar :=
  Fintype.ofInjective (fun c : Scalar => (⟨c.val, Nat.lt_succ_of_le c.property.1⟩ : Fin 0x110000))
    (fun _ _ same => Subtype.ext (congrArg Fin.val same))

attribute [local instance] scalarFintype

/-- Core regular expression obtained by erasing source spans and lowering
the input operand. -/
def lower (operand : Operand) : Regex Atom :=
  PublicAst.normalize (RustAstAdapter.Expr.erase operand.ast)

theorem lower_denote (operand : Operand) :
    (lower operand).denote Atom.test = operand.ast.denote := by
  rw [lower, PublicAst.normalize_correct, RustAstAdapter.Expr.erase_test_denote]

/-- Reference semantics by complete finite-alphabet Antimirov search. -/
noncomputable def derivativeVerdict : QueryInput → Bool
  | .single operand => RegexDecision.empty Atom.test (lower operand)
  | .paired .inclusion l r => RegexDecision.included Atom.test (lower l) (lower r)
  | .paired .overlap l r => RegexDecision.overlap Atom.test (lower l) (lower r)
  | .paired .equivalence l r => RegexDecision.equivalent Atom.test (lower l) (lower r)

theorem derivative_verdict_correct (request : QueryInput) :
    derivativeVerdict request = true ↔ Positive request := by
  cases request with
  | single operand =>
    rw [derivativeVerdict, RegexDecision.empty_correct, lower_denote]; rfl
  | paired kind lhs rhs =>
    cases kind with
    | inclusion =>
      rw [derivativeVerdict, RegexDecision.included_correct, lower_denote, lower_denote]; rfl
    | overlap =>
      rw [derivativeVerdict, RegexDecision.overlap_correct, lower_denote, lower_denote]; rfl
    | equivalence =>
      rw [derivativeVerdict, RegexDecision.equivalent_correct, lower_denote, lower_denote]; rfl

/-- Independent Thompson reference over the same finite scalar alphabet. -/
noncomputable def thompsonVerdict : QueryInput → Bool
  | .single operand => Search.decideEmpty (thompsonMachine Atom.test (lower operand))
  | .paired .inclusion l r => Search.decideIncluded
      (thompsonMachine Atom.test (lower l)) (thompsonMachine Atom.test (lower r))
  | .paired .overlap l r => !(Search.decideDisjoint
      (thompsonMachine Atom.test (lower l)) (thompsonMachine Atom.test (lower r)))
  | .paired .equivalence l r => Search.decideEquivalent
      (thompsonMachine Atom.test (lower l)) (thompsonMachine Atom.test (lower r))

theorem reference_verdict_agreement (request : QueryInput) :
    thompsonVerdict request = derivativeVerdict request := by
  cases request with
  | single operand => exact thompson_empty_eq_partial Atom.test (lower operand)
  | paired kind lhs rhs =>
    cases kind with
    | inclusion => exact thompson_included_eq_partial Atom.test (lower lhs) (lower rhs)
    | overlap => exact thompson_overlap_eq_partial Atom.test (lower lhs) (lower rhs)
    | equivalence => exact thompson_equivalent_eq_partial Atom.test (lower lhs) (lower rhs)

end RegexRel.RelationModel
