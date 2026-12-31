import RegexRel.OneReader.BuilderRecRepeatTree

namespace RegexRel.OneReader.BuilderRecRepeat
open RustAstAdapter (Expr)
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Actual block budgets, maximized rather than added over recursive
children: each invocation receives a fresh child frame and its own fuel. -/
mutual
  def bodyFuel : Expr → Nat × Nat
    | .empty _ | .anchorStart _ | .anchorEnd _ | .literal _ _ | .charSet _ _ => (9,0)
    | .concat xs _ => (max (5*xs.length+7) (listFuel xs).1,(listFuel xs).2)
    | .alt xs _ => (max (5*xs.length+9) (listFuel xs).1,(listFuel xs).2)
    | .repeat e lo (some hi) _ => (max 5 (bodyFuel e).1,max (5*lo+8*(hi-lo)+12) (bodyFuel e).2)
    | .repeat e lo none _ => (max 5 (bodyFuel e).1,max (5*lo+15) (bodyFuel e).2)
  termination_by e => sizeOf e
  decreasing_by all_goals simp_wf; all_goals omega
  def listFuel : List Expr → Nat × Nat
    | [] => (0,0)
    | x::xs => (max (bodyFuel x).1 (listFuel xs).1,max (bodyFuel x).2 (listFuel xs).2)
  termination_by xs => sizeOf xs
  decreasing_by all_goals simp_wf; all_goals omega
end

theorem FullTree.weaken {B R B' R' e}
    (h : FullTree B R e) (b : B ≤ B') (r : R ≤ R') : FullTree B' R' e := by
  induction h with
  | empty s fuel => exact .empty s (fuel.trans b)
  | anchorStart s fuel => exact .anchorStart s (fuel.trans b)
  | anchorEnd s fuel => exact .anchorEnd s (fuel.trans b)
  | literal x s fuel => exact .literal x s (fuel.trans b)
  | charSet x s fuel => exact .charSet x s (fuel.trans b)
  | concat xs s fuel _ ih => exact .concat xs s (fuel.trans b) ih
  | alt xs s fuel _ ih => exact .alt xs s (fuel.trans b) ih
  | bounded body lo hi s fuel rep _ ih => exact .bounded body lo hi s (fuel.trans b) (rep.trans r) ih
  | unbounded body lo s fuel rep _ ih => exact .unbounded body lo s (fuel.trans b) (rep.trans r) ih

theorem listFuel_member {x : Expr} {xs : List Expr} (m : x ∈ xs) :
    (bodyFuel x).1 ≤ (listFuel xs).1 ∧ (bodyFuel x).2 ≤ (listFuel xs).2 := by
  induction xs with
  | nil => cases m
  | cons y ys ih =>
    rw [listFuel]
    rcases List.mem_cons.mp m with h|h
    · subst y; exact ⟨Nat.le_max_left ..,Nat.le_max_left ..⟩
    · obtain ⟨b,r⟩ := ih h
      exact ⟨b.trans (Nat.le_max_right ..),r.trans (Nat.le_max_right ..)⟩

theorem bodyFuel_full (e : Expr) : FullTree (bodyFuel e).1 (bodyFuel e).2 e := by
  cases e with
  | empty s => rw [bodyFuel]; exact .empty s (by decide)
  | anchorStart s => rw [bodyFuel]; exact .anchorStart s (by decide)
  | anchorEnd s => rw [bodyFuel]; exact .anchorEnd s (by decide)
  | literal x s => rw [bodyFuel]; exact .literal x s (by decide)
  | charSet x s => rw [bodyFuel]; exact .charSet x s (by decide)
  | concat xs s =>
    rw [bodyFuel]
    refine .concat xs s (Nat.le_max_left ..) (fun child m => ?_)
    have hlt := List.sizeOf_lt_of_mem m
    obtain ⟨b,r⟩ := listFuel_member m
    exact (bodyFuel_full child).weaken (b.trans (Nat.le_max_right ..)) r
  | alt xs s =>
    rw [bodyFuel]
    refine .alt xs s (Nat.le_max_left ..) (fun child m => ?_)
    have hlt := List.sizeOf_lt_of_mem m
    obtain ⟨b,r⟩ := listFuel_member m
    exact (bodyFuel_full child).weaken (b.trans (Nat.le_max_right ..)) r
  | «repeat» child lo hi s =>
    cases hi with
    | none =>
      rw [bodyFuel]
      exact .unbounded child lo s (Nat.le_max_left ..) (Nat.le_max_left ..)
        ((bodyFuel_full child).weaken (Nat.le_max_right ..) (Nat.le_max_right ..))
    | some hi =>
      rw [bodyFuel]
      exact .bounded child lo hi s (Nat.le_max_left ..) (Nat.le_max_left ..)
        ((bodyFuel_full child).weaken (Nat.le_max_right ..) (Nat.le_max_right ..))
termination_by sizeOf e
decreasing_by all_goals simp_wf; all_goals omega

theorem full_exists (e : Expr) : ∃ B R, FullTree B R e :=
  ⟨(bodyFuel e).1,(bodyFuel e).2,bodyFuel_full e⟩

open BuilderRec BuilderLeaves RustNfaArena RustNfaCompile
/-- No caller-chosen numeric fuel premise remains: the evaluator executes
the old accepted model at the recursion depth computed from its tree. -/
theorem runFuel_accepted {img r arena e}
    (cap : repeatGate img = true) (fit : WordFit r)
    (admitted : SourceAdmissible r.wordMax e) (wf : ArenaWF r arena)
    (envelope : BuildEnvelope r arena e) :
    runFullTree img (bodyFuel e).1 (bodyFuel e).2 (plan r.wordMax e).depth
      (builderVal arena) (encodeFull e) = (buildFrom r arena e).map nfaVal :=
  runFullTree_accepted cap fit (bodyFuel_full e) admitted (Nat.le_refl _) wf envelope

end RegexRel.OneReader.BuilderRecRepeat
