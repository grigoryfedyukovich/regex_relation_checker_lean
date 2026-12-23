module

public import RegexRel.SourceMatch.Size
public import RegexRel.SourceRelation.Checked.FrontendStorage

@[expose] public section

namespace RegexRel.SourceMatch.Size

open RegexScalarCodec (QueryInput)
open SourceRelation.Checked.FrontendStorage (layouts reserve static tree widths reserve_minimal)

theorem query_layouts {q : QueryInput} {cap : Nat} (small : cap ≤ 2 ^ 20)
    (fits : ∀ a ∈ q.operands, ∃ n, required a.ast cap = .ok n) :
    layouts (arena cap) q = true := by
  have each := fun a mem => (fits a mem).elim fun n h =>
    (Trust.ArenaPlan.space_iff (arena cap) (tree a)).mpr ⟨rfl, space h small⟩
  cases q with
  | single a => exact each a (by simp [QueryInput.operands])
  | paired kind a b =>
    exact Bool.and_eq_true _ _ |>.mpr
      ⟨each a (by simp [QueryInput.operands]), each b (by simp [QueryInput.operands])⟩

theorem query_reserved_layouts {q : QueryInput} {cap : Nat} (small : cap ≤ 2 ^ 20)
    (fits : ∀ a ∈ q.operands, ∃ n, required a.ast cap = .ok n) :
    layouts (reserve q) q = true :=
  (reserve_minimal (query_layouts small fits)).1

theorem static_of_size {x : RelationModel.Request} {q : QueryInput} {cap : Nat}
    (small : cap ≤ 2 ^ 20) (width : widths x = true)
    (fits : ∀ a ∈ q.operands, ∃ n, required a.ast cap = .ok n) :
    static (reserve q) x q = true := by
  simp only [static, width, query_reserved_layouts small fits, Bool.true_and]

end RegexRel.SourceMatch.Size
