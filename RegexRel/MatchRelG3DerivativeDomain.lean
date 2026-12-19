module

public import RegexRel.MatchRelD2MirDerivativeMemo
public import RegexRel.MatchRelD2MirBackend

@[expose] public section
namespace RegexRel.MatchRelG3DerivativeDomain

open RustResidualAlgebra (Reg)
open RustResidualMatch
open RustAstAdapter (Expr)
open MatchRelD2Steps (Memo MemoKey)
open MatchRelD2MirBackend (derivativeStorage derivative_storage_exact)
open MatchRelD2MirWorker (executeAdvance move_exact)
open MatchRelD2MirDerivative (capturedMemo capturedMemo_normal normalCheck normalCheck_iff)
open MatchRelD2MemoWalk (brzozowskiMemo advance_with_exact)

/-- A superset of live derivative cursor states. Even if we allow another
call after a dead key, every charged transition is still in the normal
domain of the captured top frame. Neither cap nor scalar is constrained. -/
inductive Cursor (hash : MemoKey → UInt64) : State Reg → Memo → Prop where
  | initial (e : Expr) : Cursor hash (seed (Reg.fromExpr e)) []
  | installed {s next : State Reg} {memo memoNext : Memo} (cap : Nat) (c : Scalar)
      (prior : Cursor hash s memo)
      (moved : executeAdvance (capturedMemo hash) derivativeStorage cap
        {s with generated := s.generated + 1} c memo = some (some next,memoNext)) :
      Cursor hash next memoNext

variable {hash : MemoKey → UInt64} {s : State Reg} {memo : Memo}

theorem cursor_invariant (h : Cursor hash s memo) :
    Good brzozowski s ∧ (capturedMemo hash).Valid memo ∧
    ∃ key, keyAt s s.current = some key ∧ key.Normal := by
  induction h with
  | initial e =>
    refine ⟨by simp [Good,seed], ?_, Reg.fromExpr e, rfl, Reg.fromExpr_normal e⟩
    intro row member
    cases member
  | @installed st next data after cap c prior moved ih =>
    obtain ⟨good,valid,key,known,normal⟩ := ih
    let charged := { st with generated := st.generated + 1 }
    have step := move_exact (capturedMemo hash) derivativeStorage derivative_storage_exact
      cap charged c data known
    have projected := advance_with_exact (capturedMemo hash) cap charged c data valid
    rw [Option.some.inj (step.symm.trans moved)] at projected
    have applied : advance brzozowski cap charged c = some next := projected.1.symm
    obtain ⟨goodNext,knownNext,_,_⟩ := (advances brzozowski cap charged key c good known).2 next applied
    exact ⟨goodNext, projected.2, _, knownNext, RustResidualFrontier.derive_normal _ _ normal⟩

/-- A memo miss that is refused by the state cap still computes its
candidate through the captured frame. This domain statement precedes
the insertion test and therefore also covers that final failed attempt. -/
theorem reachable_frame (h : Cursor hash s memo) (c : Scalar) :
    ∃ key, keyAt s s.current = some key ∧ normalCheck key = true ∧
      (capturedMemo hash).resolve memo key c =
        MatchRelD2MirDerivativeCaptured.captured.run hash (brzozowskiMemo hash) memo key c := by
  obtain ⟨_,_,key,found,normal⟩ := cursor_invariant h
  exact ⟨key, found, (normalCheck_iff key).mpr normal, capturedMemo_normal _ _ _ _ normal⟩

theorem no_abnormal_resolver (h : Cursor hash s memo) (key : Reg)
    (active : keyAt s s.current = some key) (bad : normalCheck key = false) : False := by
  obtain ⟨_,_,current,known,normal⟩ := cursor_invariant h
  obtain rfl := Option.some.inj (known.symm.trans active)
  rw [(normalCheck_iff _).mpr normal] at bad
  contradiction

end RegexRel.MatchRelG3DerivativeDomain
