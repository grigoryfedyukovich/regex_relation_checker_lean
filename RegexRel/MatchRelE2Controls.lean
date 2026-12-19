module

public import RegexRel.MatchRelE2Admission

@[expose] public section
namespace RegexRel.MatchRelE2

open RustResidualMatch
open RustDerivativeSearch (Limits)

def deadVisitControls (m : Model K) [DecidableEq K] (root : K) (cap : Nat) :
    Stop × Nat × Nat :=
  let lim : Limits := ⟨cap,1,fun i => i⟩
  let out := run m lim root [RustNfaStep.Controls.ascii, RustNfaStep.Controls.snow]
  (out.stop,out.after.states.length,out.after.generated)

theorem deadVisitValues (m : Model K) [DecidableEq K] (root next : K)
    (step : m.step root RustNfaStep.Controls.ascii = next)
    (dead : m.dead next = true) (fresh : next ≠ root) :
    deadVisitControls m root 2 = (.decided false,2,1) ∧
      deadVisitControls m root 1 = (.stateLimit,1,1) := by
  let charged := {seed root with generated := 1}
  let t : State K := ⟨[root,next],1,[⟨0,RustNfaStep.Controls.ascii,1⟩],1⟩
  let lim : Nat → Limits := fun cap => ⟨cap,1,fun i => i⟩
  have miss : findState [root] next = none :=
    (findState_miss ..).mpr (by simpa using fresh)
  have moved : advance m 2 charged RustNfaStep.Controls.ascii = some t := by
    simp [advance, charged, seed, lookup, keyAt, step, intern, miss, t]
  have known : keyAt (seed root) (seed root).current = some root := rfl
  have fresh' : m.step root RustNfaStep.Controls.ascii ∉ (seed root).states := by
    simpa [step, seed] using fresh
  have ok := walk_dead_suffix (m := m) (lim := lim 2) (s := seed root) (t := t)
    (start_good m root) known (by change 0 < 1; omega) moved (by rwa [step]) [RustNfaStep.Controls.snow]
  have bad := fresh_dead_refusal (m := m) (lim := lim 1) (s := seed root)
    (start_good m root) known (by change 0 < 1; omega) (by rwa [step]) fresh' (by change 1 ≤ 1; omega)
    (suffix := [RustNfaStep.Controls.snow])
  constructor
  · unfold deadVisitControls run
    change ((walk m (lim 2) _ _).stop, (walk m (lim 2) _ _).after.states.length,
      (walk m (lim 2) _ _).after.generated) = _
    rw [ok]
    rfl
  · unfold deadVisitControls run
    change ((walk m (lim 1) _ _).stop, (walk m (lim 1) _ _).after.states.length,
      (walk m (lim 1) _ _).after.generated) = _
    rw [bad]
    rfl

/-- The first scalar takes an epsilon residual to a fresh dead state.
The clock would expire on the second scalar. Both workers reject after
one move at capacity two and refuse that move at capacity one. -/
theorem concrete_dead_visit_controls :
    let e := RustAstAdapter.Expr.empty ⟨0,0⟩
    let bz := RustResidualAlgebra.Reg.fromExpr e
    let am := RustAntimirovSearch.sourceForm e
    deadVisitControls brzozowski bz 2 = (.decided false,2,1) ∧
    deadVisitControls antimirov am 2 = (.decided false,2,1) ∧
    deadVisitControls brzozowski bz 1 = (.stateLimit,1,1) ∧
    deadVisitControls antimirov am 1 = (.stateLimit,1,1) := by
  dsimp only
  let e := RustAstAdapter.Expr.empty ⟨0,0⟩
  have seedB : RustResidualAlgebra.Reg.fromExpr e = .eps := by
    simp [e,RustResidualAlgebra.Reg.fromExpr]
  have b := deadVisitValues brzozowski (RustResidualAlgebra.Reg.fromExpr e) .null
    (by rw [seedB]; simp [brzozowski, RustResidualFrontier.derive, RustResidualFrontier.deriveWith])
    (by simp [brzozowski]) (by rw [seedB]; intro e; cases e)
  open RustAntimirovSearch RustResidualAlgebra in
  have seedA : (sourceForm e).val = [.eps] := by
    simp [sourceForm, initialForm, seedB, RustLinearForm.canonical]
  open RustAntimirovSearch RustResidualAlgebra in
  have stepA : antimirov.step (sourceForm e) RustNfaStep.Controls.ascii = emptyForm := by
    apply Subtype.ext
    change lazyVector _ _ = []
    rw [lazyVector_eq, seedA]
    simp [RustLinearForm.step, RustLinearForm.rawPartial, RustLinearForm.canonical]
  open RustAntimirovSearch in
  have a := deadVisitValues antimirov (sourceForm e) emptyForm stepA (by decide)
    (by intro h; have := congrArg Subtype.val h; simp [emptyForm,seedA] at this)
  exact ⟨b.1,a.1,b.2,a.2⟩

end RegexRel.MatchRelE2
