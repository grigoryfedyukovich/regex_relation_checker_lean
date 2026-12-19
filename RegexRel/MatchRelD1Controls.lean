module

public import RegexRel.MatchRelD1Updates
public import RegexRel.MatchRelD1Hash

@[expose] public section

namespace RegexRel.MatchRelD1Controls

open RustResidualAlgebra RustResidualMatch MatchRelD1Updates

def a : Scalar := ⟨97, by decide⟩
def b : Scalar := ⟨98, by decide⟩
def loopKey : Reg := .star (.atom [⟨97,97⟩])
def tight : RustDerivativeSearch.Limits := ⟨1, 1, fun _ => 0⟩
def loopEdge : Edge := ⟨0, a, 0⟩
def installed (n : Nat) : State Reg := {(seed loopKey) with cache := [loopEdge], generated := n}

private theorem step_a : brzozowski.step loopKey a = loopKey := by
  simp [brzozowski, loopKey, RustResidualFrontier.derive, RustResidualFrontier.deriveWith,
    Reg.label, Interval.contains, a, Reg.mkConcat, Reg.flattenConcat]

private theorem step_b : brzozowski.step loopKey b = .null := by
  simp [brzozowski, loopKey, RustResidualFrontier.derive, RustResidualFrontier.deriveWith,
    Reg.label, Interval.contains, b, Reg.mkConcat, Reg.flattenConcat]

private theorem first_move (n : Nat) :
    advance brzozowski 1 {(seed loopKey) with generated := n} a = some (installed n) := by
  have revisit : intern [loopKey] loopKey 1 = some (0, [loopKey]) :=
    intern_revisit (s := seed loopKey) (by simp [seed]) (id := 0) (key := loopKey) rfl 1
  simp only [advance, seed, lookup, List.findSome?_nil, keyAt, List.getElem?_cons_zero]
  change (intern [loopKey] (brzozowski.step loopKey a) 1 >>= _) = _
  rw [step_a, revisit]
  rfl

private theorem first_walk (tail : List Scalar) :
    run brzozowski tight loopKey (a :: tail) = walk brzozowski tight tail (installed 1) := by
  have noDeadline : ¬ tight.deadline ≤ tight.clock (seed loopKey).generated := by decide
  rw [run, walk, ite_eq_right noDeadline]
  dsimp only
  rw [show advance brzozowski tight.maxStates
    {(seed loopKey) with generated := (seed loopKey).generated + 1} a =
      some (installed 1) from first_move 1]
  have notDead : brzozowski.dead loopKey = false := by simp [brzozowski, loopKey]
  dsimp only
  rw [show keyAt (installed 1) (installed 1).current = some loopKey from rfl]
  simp only [notDead, Bool.false_eq_true, ite_false]

/-- The first move at capacity misses the transition cache and reuses ID 0.
The second move hits that edge and agrees with recomputation. -/
theorem one_slot_revisit :
    lookup 0 a (seed loopKey).cache = none ∧
      advance brzozowski 1 (seed loopKey) a = some (installed 0) ∧
      lookup 0 a (installed 0).cache = some 0 ∧
      advance brzozowski 1 (installed 0) a = some (installed 0) ∧
      keyAt (installed 0) 0 = some (brzozowski.step loopKey a) ∧
      run brzozowski tight loopKey [a, a] = ⟨.decided true, installed 2⟩ := by
  refine ⟨rfl, first_move 0, rfl, rfl, by rw [step_a]; rfl, ?_⟩
  rw [first_walk, walk]
  have unexpired : ¬ tight.deadline ≤ tight.clock (installed 1).generated := by decide
  rw [ite_eq_right unexpired]
  dsimp only
  rw [show advance brzozowski tight.maxStates
    {(installed 1) with generated := (installed 1).generated + 1} a =
      some (installed 2) from rfl]
  dsimp only
  rw [show keyAt (installed 2) (installed 2).current = some loopKey from rfl]
  simp only [walk, ite_self, finish,
    show keyAt (installed 2) (installed 2).current = some loopKey from rfl]
  simp [brzozowski, loopKey, RustResidualFrontier.nullable]

/-- Changing the second scalar to b introduces Null. The full interner
refuses the new key and preserves the installed loop edge. -/
theorem one_slot_refusal :
    run brzozowski tight loopKey [a, b] = ⟨.stateLimit, installed 2⟩ := by
  rw [first_walk]
  have good : Good brzozowski (installed 1) := by
    refine ⟨by simp [installed, seed], ?_⟩
    intro e h
    have same : e = loopEdge := List.mem_singleton.mp h
    subst e
    exact ⟨loopKey, rfl, by rw [show loopEdge.letter = a from rfl, step_a]; rfl⟩
  exact refused_fresh_retains_store brzozowski tight b [] good rfl
    (by decide) (by rw [step_b]; simp [installed, seed, loopKey]) (Nat.le_refl _)

/-- An explicitly constant bucket function makes the two unequal structural
keys collide. The wrong row is skipped and a genuine second row is found. -/
theorem same_bucket_different_key :
    let hash := fun _ : Reg => (0 : UInt64)
    let wrong : RustResidualCache.Entry Reg Nat := ⟨hash .null, .null, 10⟩
    let right : RustResidualCache.Entry Reg Nat := ⟨hash .eps, .eps, 20⟩
    wrong.bucket = right.bucket ∧ wrong.key ≠ right.key ∧
      RustResidualCache.lookup hash .eps [wrong] = none ∧
      RustResidualCache.lookup hash .eps [wrong, right] = some 20 := by
  refine ⟨rfl, (by intro same; cases same), ?_, ?_⟩
  · simp [RustResidualCache.lookup]
  · simp [RustResidualCache.lookup]

end RegexRel.MatchRelD1Controls
