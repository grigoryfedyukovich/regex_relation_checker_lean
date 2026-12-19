module

public import RegexRel.MatchRelD2MirAllocationBounds

@[expose] public section
namespace RegexRel.MatchRelD2MirFromExpr

open RustAstAdapter (Expr)
open RustResidualAlgebra (Reg)
open MatchRelD2MirRepeat (ConstructorExact captured_repeat_exact)

theorem converter_success_normal (control : Control) (calls : Calls)
    (constructors : ConstructorExact calls.constructors) (expression : Expr) (result : Reg)
    (converted : control.run calls expression = some result) : result.Normal := by
  revert result
  induction expression using Expr.rec
      (motive_2 := fun expressions => ∀ keys, control.collect calls expressions = some keys →
        ∀ key ∈ keys, key.Normal) with
  | empty _ | anchorEnd _ =>
    intro key converted
    rw [Control.run, constructors.epsilon] at converted
    exact (Option.some.inj converted) ▸ Reg.Normal.eps
  | anchorStart _ =>
    intro key converted
    rw [Control.run, constructors.epsilon, constructors.nullValue] at converted
    split at converted
    · exact (Option.some.inj converted) ▸ Reg.Normal.eps
    · exact (Option.some.inj converted) ▸ Reg.Normal.null
  | literal _ _ =>
    intro key converted
    rw [Control.run] at converted
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp converted
    rw [constructors.atom]
    exact Reg.mkAtom_normal _
  | charSet _ _ =>
    intro key converted
    rw [Control.run] at converted
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp converted
    rw [constructors.atom]
    exact Reg.mkAtom_normal _
  | concat parts span ih =>
    intro key converted
    cases parts with
    | nil =>
      rw [Control.run, constructors.epsilon, constructors.nullValue] at converted
      split at converted
      · exact (Option.some.inj converted) ▸ Reg.Normal.eps
      · exact (Option.some.inj converted) ▸ Reg.Normal.null
    | cons head rest =>
      rw [Control.run] at converted
      obtain ⟨keys, ran, rfl⟩ := Option.map_eq_some_iff.mp converted
      rw [constructors.concat keys (ih keys ran)]
      exact Reg.mkConcat_normal _ (ih keys ran)
  | alt parts span ih =>
    intro key converted
    cases parts with
    | nil =>
      rw [Control.run, constructors.epsilon, constructors.nullValue] at converted
      split at converted
      · exact (Option.some.inj converted) ▸ Reg.Normal.null
      · exact (Option.some.inj converted) ▸ Reg.Normal.eps
    | cons head rest =>
      rw [Control.run] at converted
      obtain ⟨keys, ran, rfl⟩ := Option.map_eq_some_iff.mp converted
      rw [constructors.alternate keys (ih keys ran)]
      exact Reg.mkAlt_normal _ (ih keys ran)
  | «repeat» body lower upper span ih =>
    intro key converted
    rw [Control.run] at converted
    obtain ⟨inner, ran, assembled⟩ := Option.bind_eq_some_iff.mp converted
    have normalized := ih inner ran
    rw [captured_repeat_exact _ constructors _ _ _ normalized] at assembled
    let actual := if control.repeatLowerFromAst then lower else 0
    change (if calls.reserve (min calls.wordMax (actual + 1)) = true then
      some (inner.expandRepeat actual upper) else none) = some key at assembled
    by_cases allocated : calls.reserve (min calls.wordMax (actual + 1)) = true
    · rw [ite_eq_left allocated] at assembled
      exact (Option.some.inj assembled) ▸ Reg.expandRepeat_normal inner normalized actual upper
    · rw [ite_eq_right allocated] at assembled
      cases assembled
  | nil =>
    rename_i keys converted key member
    rw [Control.collect] at converted
    obtain rfl := Option.some.inj converted
    cases member
  | cons head rest ihHead ihRest =>
    rename_i keys converted key member
    rw [Control.collect] at converted
    obtain ⟨first, firstRan, later⟩ := Option.bind_eq_some_iff.mp converted
    obtain ⟨next, nextRan, assembled⟩ := Option.bind_eq_some_iff.mp later
    obtain rfl := Option.some.inj assembled
    rcases List.mem_cons.mp member with rfl | tail
    · exact ihHead _ firstRan
    · exact ihRest next nextRan key tail

theorem captured_success_normal (address : UInt64) (reserve : Nat → Bool) (wordMax : Nat)
    (expression : Expr) (key : Reg) (converted : capturedFromExpr address reserve wordMax expression = some key) :
    key.Normal :=
  converter_success_normal _ _ captured_constructors_exact expression key converted

end RegexRel.MatchRelD2MirFromExpr
