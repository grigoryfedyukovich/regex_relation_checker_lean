module

public import RegexRel.SourceMatch.SizeCount
public import RegexRel.SourceMatch.BuildBudget

@[expose] public section

namespace RegexRel.SourceMatch.Size

open RustAstAdapter (Expr)
open RustParserRecursive (Parsed)
open RustNfaCompile (plan plans stateCost edgeCost)
open RustNfaArena (Resources)
open MatchRelG3CliEndpoint (wordMax)
open MatchRelC1NfaResource (FitsLayout PlanLayouts requestCeiling request_ceiling_mono layout_mono)
open MatchRelC1ReverseSeed (stateBytes transitionBytes)

mutual
private theorem edges (w : Nat) : ∀ e : Expr, (plan w e).edges + 2 ≤ 2 * (plan w e).states
  | .empty _ | .literal _ _ | .anchorStart _ | .anchorEnd _ => by simp [plan]
  | .charSet s _ => by simp only [plan]; split <;> omega
  | .concat [] _ => by simp [plan]
  | .concat (a :: as) _ => by
      have h := list_edges w (a :: as)
      simp only [plan, List.length_cons] at h ⊢
      omega
  | .alt xs _ => by
      have h := list_edges w xs
      simp only [plan]
      omega
  | .repeat b m u _ => by
      have h := edges w b
      cases u with
      | none =>
        simp only [plan]
        split
        · subst m; simp; omega
        · rename_i ne
          have : max 1 m = m := by omega
          rw [this]
          have k := Nat.mul_le_mul_left m h
          rw [Nat.mul_add, Nat.mul_left_comm] at k
          omega
      | some u =>
        simp only [plan]
        have k := Nat.mul_le_mul_left m h
        have l := Nat.mul_le_mul_left (u - m) h
        rw [Nat.mul_add, Nat.mul_left_comm] at k l
        rw [Nat.mul_add (u - m), Nat.mul_add (u - m)]
        omega
  termination_by e => sizeOf e
  decreasing_by all_goals (simp_wf; try omega)
private theorem list_edges (w : Nat) : ∀ xs : List Expr, (plans w xs).edges + 2 * xs.length ≤ 2 * (plans w xs).states
  | [] => by simp [plans]
  | a :: as => by
      have h := edges w a
      have t := list_edges w as
      simp only [plans, List.length_cons]
      omega
  termination_by xs => sizeOf xs
  decreasing_by all_goals (simp_wf; try omega)
end
/-- The Rust guard bounds both arena counts by the configured cap. -/
theorem edge_le (w : Nat) (e : Expr) {cap : Nat} (h : stateCost w e ≤ cap) : edgeCost w e ≤ 2 * cap := by
  have := edges w e
  unfold stateCost at h; unfold edgeCost
  omega

def arena (cap : Nat) : Resources := ⟨cap, 2 * cap, wordMax⟩

theorem space_of_state_le {tree : Parsed} {cap : Nat} (fit : stateCost wordMax tree.expr ≤ cap)
    (small : cap ≤ 2 ^ 20) : Build.Space (arena cap) tree := by
  have links := edge_le wordMax tree.expr fit
  have word : cap ≤ wordMax := Nat.le_trans small (by decide)
  refine ⟨⟨fit, Nat.le_trans fit word, links⟩, ⟨?_,?_⟩⟩
  · exact layout_mono (request_ceiling_mono (Nat.le_trans fit small))
      (show FitsLayout stateBytes (requestCeiling 4 (2 ^ 20)) by unfold FitsLayout; decide)
  · exact layout_mono (request_ceiling_mono (Nat.le_trans links (Nat.mul_le_mul_left 2 small)))
      (show FitsLayout transitionBytes (requestCeiling 4 (2 * 2 ^ 20)) by unfold FitsLayout; decide)

theorem space {tree : Parsed} {cap n : Nat} (h : required tree.expr cap = .ok n)
    (small : cap ≤ 2 ^ 20) : Build.Space (arena cap) tree := by
  obtain ⟨rfl, fit⟩ := required_sound h
  exact space_of_state_le fit small

end RegexRel.SourceMatch.Size
