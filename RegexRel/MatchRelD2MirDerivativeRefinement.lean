module

public import RegexRel.MatchRelD2MirDerivativeCaptured

@[expose] public section
namespace RegexRel.MatchRelD2MirDerivative

open RustResidualAlgebra (Reg)
open RustResidualFrontier (derive)
open MatchRelD2Steps (Memo MemoKey compute)
open MatchRelD2MemoWalk (PrivateMemo brzozowskiMemo)
open MatchRelD2MirDerivativeCaptured (captured captured_control atomBranchChanged cacheHitBypassed)

/-- At a well-formed residual input the decoded derivative frame returns
    the exact structural successor. The lower recursive calls retain the
    cache invariant, including when a nullable-head suffix is computed. -/
theorem captured_derivative_exact (hash : MemoKey → UInt64)
    (calls : PrivateMemo RustResidualMatch.brzozowski Memo)
    (cacheMeaning : ∀ memo, calls.Valid memo ↔ RustResidualCache.Valid hash compute memo)
    (memo : Memo) (key : Reg) (scalar : Scalar) (normal : key.Normal) (valid : calls.Valid memo) :
    let out := captured.run hash calls memo key scalar
    out.1 = derive scalar key ∧ out.1.Normal ∧ RustResidualCache.Valid hash compute out.2 := by
  rw [captured_control]
  obtain ⟨same, nextMemo⟩ := pinned_memo_exact hash calls cacheMeaning memo key scalar normal valid
  exact ⟨same, same ▸ RustResidualFrontier.derive_normal _ _ normal, nextMemo⟩

/-- The model callback discharges the decoded frame on every normal
    residual, including the expression-derived start and its successors. -/
theorem captured_model_callback_exact (hash : MemoKey → UInt64) (memo : Memo)
    (key : Reg) (scalar : Scalar) (normal : key.Normal)
    (valid : RustResidualCache.Valid hash compute memo) :
    let out := captured.run hash (brzozowskiMemo hash) memo key scalar
    out.1 = RustResidualMatch.brzozowski.step key scalar ∧ out.1.Normal ∧
      (brzozowskiMemo hash).Valid out.2 :=
  captured_derivative_exact hash _ (fun _ => Iff.rfl) memo key scalar normal valid

/-- Skipping the memo hit repeats insertion, while flipping the atom
    branch changes the exact returned key. -/
theorem captured_derivative_mutations :
    let hash : MemoKey → UInt64 := fun _ => 0
    let calls := brzozowskiMemo hash
    let key : Reg := .atom [⟨97, 97⟩]
    let scalar := RustDebugChar.ofChar 'a'
    let memo : Memo := [⟨0, (key, scalar), .eps⟩]
    (captured.run hash calls memo key scalar).2.length = 1 ∧
      (cacheHitBypassed.run hash calls memo key scalar).2.length = 2 ∧
      (captured.run hash calls [] key scalar).1 = .eps ∧
      (atomBranchChanged.run hash calls [] key scalar).1 = .null := by
  decide +kernel

end RegexRel.MatchRelD2MirDerivative
