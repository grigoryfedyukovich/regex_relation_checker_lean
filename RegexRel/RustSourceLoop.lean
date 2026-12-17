module

public import RegexRel.RustSourceIntegration
public import RegexRel.RustSourceRefinement

@[expose] public section

/-!
# CEGAR over source ASTs, scalar probes, and the stable source map

The loop rebuilds each abstract expression from the normalized source tree and
the current source-map state. Concrete fallback lowers the original source
trees. Positive probes use the structural-key reconstruction theorem; abstract
negative results supply refinement hints only. Neither source/core abstraction
commutation nor a concrete hash-table execution contract is assumed.

The finite Unicode instance below is executable. It enumerates scalar values
and is a reference search alphabet, not the production interval-compression
algorithm. Budgets are cooperative request results, not wall-clock guarantees.
-/

namespace RegexRel.RustSourceLoop

open RustAstAdapter RustSourceKey CegarLoop

universe u
variable {n : Nat} {α : Type u}

/-- Enumerate exactly the Unicode scalar values through a finite bounded type. -/
def scalarEquiv : {c : Fin 0x110000 // c.val < 0xD800 ∨ 0xDFFF < c.val} ≃ Scalar where
  toFun c := ⟨c.val.val, ⟨by have h := c.val.isLt; omega, c.property⟩⟩
  invFun c := ⟨⟨c.val, by have h := c.property.1; omega⟩, c.property.2⟩
  left_inv c := by apply Subtype.ext; apply Fin.ext; rfl
  right_inv c := by apply Subtype.ext; rfl

instance scalarFintype : Fintype Scalar := Fintype.ofEquiv _ scalarEquiv

structure Outcome (α : Type u) (n : Nat) where
  report : Report α
  state : State n

def finish (state : State n) (report : Report α) : Outcome α n := ⟨report, state⟩

def recordRefinement (outcome : Outcome α n) : Outcome α n :=
  ⟨afterRefinement outcome.report, outcome.state⟩

/-- Source-shaped scheduling, retaining the final live dictionary and order. -/
def loop [DecidableEq α] (code : Fin n → α)
    (probe : State n → Nat → Option (BoundedSearch.Result α))
    (concrete : Nat → Option (Answer α)) : Nat → State n → Nat → Outcome α n
  | fuel, state, index =>
      match probe state index with
      | none => finish state { answer := .unknown }
      | some result =>
          if isExhausted result then finish state { answer := .yes, abstractCalls := 1 }
          else
            match fuel with
            | 0 => finish state (afterAttempt (fallback concrete (index + 1)))
            | fuel + 1 =>
                if state.active = ∅ then
                  finish state (afterAttempt (fallback concrete (index + 1)))
                else recordRefinement
                  (loop code probe concrete fuel
                    (RustSourceRefinement.refine code state (hint result)) (index + 1))

theorem loop_sound [DecidableEq α] (code : Fin n → α) (relation : Relation)
    (left right : Language α)
    (probe : State n → Nat → Option (BoundedSearch.Result α))
    (concrete : Nat → Option (Answer α))
    (hprobe : ∀ state index, probe state index = some .exhausted → Holds relation left right)
    (hconcrete : ∀ index answer, concrete index = some answer → answer.Sound relation left right)
    (fuel : Nat) (state : State n) (index : Nat) :
    (loop code probe concrete fuel state index).report.answer.Sound relation left right := by
  induction fuel generalizing state index with
  | zero =>
      rw [loop]
      cases hp : probe state index with
      | none => trivial
      | some result =>
          dsimp only
          split
          next h => exact hprobe state index ((isExhausted_iff result).mp h ▸ hp)
          next h => exact fallback_sound relation left right concrete hconcrete (index + 1)
  | succ fuel ih =>
      rw [loop]
      cases hp : probe state index with
      | none => trivial
      | some result =>
          dsimp only
          split
          next h => exact hprobe state index ((isExhausted_iff result).mp h ▸ hp)
          next h =>
            split
            next ha => exact fallback_sound relation left right concrete hconcrete (index + 1)
            next ha => exact ih _ _

theorem loop_bounds [DecidableEq α] (code : Fin n → α)
    (probe : State n → Nat → Option (BoundedSearch.Result α))
    (concrete : Nat → Option (Answer α)) (fuel : Nat) (state : State n) (index : Nat)
    (hc : Consistent state.active state.order) :
    (loop code probe concrete fuel state index).report.abstractCalls ≤ fuel + 1 ∧
    (loop code probe concrete fuel state index).report.refinements ≤ fuel ∧
    (loop code probe concrete fuel state index).report.refinements ≤ state.active.card ∧
    (loop code probe concrete fuel state index).report.concreteCalls ≤ 1 := by
  change (fun outcome : Outcome α n => outcome.report.abstractCalls ≤ fuel + 1 ∧
    outcome.report.refinements ≤ fuel ∧ outcome.report.refinements ≤ state.active.card ∧
    outcome.report.concreteCalls ≤ 1) (loop code probe concrete fuel state index)
  have hf (i : Nat) : (fallback concrete i).abstractCalls = 0 ∧
      (fallback concrete i).refinements = 0 ∧ (fallback concrete i).concreteCalls ≤ 1 := by
    cases h : concrete i <;> simp [fallback, h]
  induction fuel generalizing state index with
  | zero =>
      rw [loop]
      cases hp : probe state index with
      | none => simp [finish]
      | some result =>
          dsimp only
          split
          next h => simp [finish]
          next h =>
            obtain ⟨ha, hr, hcon⟩ := hf (index + 1)
            simp [finish, afterAttempt, ha, hr, hcon]
  | succ fuel ih =>
      rw [loop]
      cases hp : probe state index with
      | none => simp [finish]
      | some result =>
          dsimp only
          split
          next h => simp [finish]
          next h =>
            split
            next ha =>
              obtain ⟨hca, hr, hcon⟩ := hf (index + 1)
              simp [finish, afterAttempt, hca, hr, hcon]
            next ha =>
              have decrease := RustSourceRefinement.refine_card_lt code state hc (hint result)
                (Finset.nonempty_iff_ne_empty.mpr ha)
              obtain ⟨hca, hr, hcard, hcon⟩ :=
                ih (RustSourceRefinement.refine code state (hint result)) (index + 1)
                  (RustSourceRefinement.refine_consistent code state hc (hint result))
              simp only [recordRefinement, afterRefinement]
              exact ⟨by omega, by omega, by omega, hcon⟩

theorem loop_state_invariants [DecidableEq α] (code : Fin n → α)
    (probe : State n → Nat → Option (BoundedSearch.Result α))
    (concrete : Nat → Option (Answer α)) (fuel : Nat) (state : State n) (index : Nat)
    (hc : Consistent state.active state.order) :
    Consistent (loop code probe concrete fuel state index).state.active
      (loop code probe concrete fuel state index).state.order ∧
    (loop code probe concrete fuel state index).state.active ⊆ state.active := by
  induction fuel generalizing state index with
  | zero =>
      rw [loop]
      cases hp : probe state index with
      | none => exact ⟨hc, fun _ h => h⟩
      | some result =>
          dsimp only
          split <;> exact ⟨hc, fun _ h => h⟩
  | succ fuel ih =>
      rw [loop]
      cases hp : probe state index with
      | none => exact ⟨hc, fun _ h => h⟩
      | some result =>
          dsimp only
          split
          next h => exact ⟨hc, fun _ h => h⟩
          next h =>
            split
            next ha => exact ⟨hc, fun _ h => h⟩
            next ha =>
              obtain ⟨hc', hs⟩ :=
                ih (RustSourceRefinement.refine code state (hint result)) (index + 1)
                  (RustSourceRefinement.refine_consistent code state hc (hint result))
              exact ⟨hc', Finset.Subset.trans hs
                (RustSourceRefinement.refine_subset code state (hint result))⟩

theorem loop_uniqueKeys [DecidableEq α] (target : Fin n → Expr) (code : Fin n → α)
    (probe : State n → Nat → Option (BoundedSearch.Result α))
    (concrete : Nat → Option (Answer α)) (fuel : Nat) (state : State n) (index : Nat)
    (hc : Consistent state.active state.order) (hu : UniqueKeys target state.active) :
    UniqueKeys target (loop code probe concrete fuel state index).state.active :=
  uniqueKeys_mono target (loop_state_invariants code probe concrete fuel state index hc).2 hu

theorem loop_negative_origin [DecidableEq α] (code : Fin n → α)
    (probe : State n → Nat → Option (BoundedSearch.Result α))
    (concrete : Nat → Option (Answer α)) (fuel : Nat) (state : State n) (index : Nat)
    (witness : Option (List α))
    (h : (loop code probe concrete fuel state index).report.answer = .no witness) :
    ∃ next, concrete next = some (.no witness) := by
  have hf (i : Nat) (hh : (fallback concrete i).answer = .no witness) :
      ∃ next, concrete next = some (.no witness) := by
    cases hc : concrete i with
    | none => simp [fallback, hc] at hh
    | some answer =>
        have heq : answer = .no witness := by simpa [fallback, hc] using hh
        exact ⟨i, heq ▸ hc⟩
  induction fuel generalizing state index with
  | zero =>
      rw [loop] at h
      cases hp : probe state index with
      | none => simp [hp, finish] at h
      | some result =>
          simp only [hp] at h
          split at h
          next hs => cases h
          next hs => exact hf (index + 1) h
  | succ fuel ih =>
      rw [loop] at h
      cases hp : probe state index with
      | none => simp [hp, finish] at h
      | some result =>
          simp only [hp] at h
          split at h
          next hs => cases h
          next hs =>
            split at h
            next ha => exact hf (index + 1) h
            next ha => exact ih _ _ h

theorem loop_definitive [DecidableEq α] (code : Fin n → α)
    (probe : State n → Nat → Option (BoundedSearch.Result α))
    (concrete : Nat → Option (Answer α))
    (hprobe : ∀ state index, ∃ result, probe state index = some result)
    (hconcrete : ∀ index, (fallback concrete index).answer.verdict ≠ .unknown)
    (fuel : Nat) (state : State n) (index : Nat) :
    (loop code probe concrete fuel state index).report.answer.verdict ≠ .unknown := by
  induction fuel generalizing state index with
  | zero =>
      obtain ⟨result, hp⟩ := hprobe state index
      rw [loop, hp]
      dsimp only
      split
      next h => simp [finish, Answer.verdict]
      next h => exact hconcrete (index + 1)
  | succ fuel ih =>
      obtain ⟨result, hp⟩ := hprobe state index
      rw [loop, hp]
      dsimp only
      split
      next h => simp [finish, Answer.verdict]
      next h =>
        split
        next ha => exact hconcrete (index + 1)
        next ha => exact ih _ _

/-- Original-tree freshness for all allocated stable IDs. -/
def fresh (code : Fin n → Scalar) (r : Expr) : Bool :=
  r.atoms.all (fun atom => (List.finRange n).all (fun i => !(Atom.test atom (code i))))

theorem fresh_iff (code : Fin n → Scalar) (r : Expr) :
    fresh code r = true ↔ RustSourceAbstraction.SourceFresh code r := by
  simp [fresh, RustSourceAbstraction.SourceFresh, List.all_eq_true]

def mayAbstract (code : Fin n → Scalar) (left right : Expr) (allowMarkers : Bool) : Bool :=
  allowMarkers && decide (0 < n) && fresh code left && fresh code right

theorem mayAbstract_guards (code : Fin n → Scalar) (left right : Expr) (allowMarkers : Bool)
    (h : mayAbstract code left right allowMarkers = true) :
    RustSourceAbstraction.SourceFresh code left ∧
    RustSourceAbstraction.SourceFresh code right := by
  simp only [mayAbstract, Bool.and_eq_true] at h
  exact ⟨(fresh_iff code left).mp h.1.2, (fresh_iff code right).mp h.2⟩

/-- Concrete fallback is lowered from the original, unabstracted source. -/
def core (r : Expr) : Regex Atom := PublicAst.normalize r.erase

@[simp] theorem core_denote (r : Expr) : (core r).denote Atom.test = r.denote := by
  rw [core, PublicAst.normalize_correct, Expr.erase_test_denote]

def sourceProbe (relation : Relation) (le : Expr → Expr → Bool) (left right : Expr)
    (target : Fin n → Expr) (code : Fin n → Scalar) (budgets : Nat → Option Bounds)
    (state : State n) (index : Nat) : Option (BoundedSearch.Result Scalar) :=
  (budgets index).map fun bounds => boundedAttempt relation (CegarEncoding.scalarTest Atom.test code)
    (RustSourceIntegration.keyedLowered target state.active state.order (Expr.normalize le left))
    (RustSourceIntegration.keyedLowered target state.active state.order (Expr.normalize le right))
    bounds

theorem sourceProbe_positive (relation : Relation) (le : Expr → Expr → Bool) (left right : Expr)
    (target : Fin n → Expr) (code : Fin n → Scalar) (hinj : Function.Injective code)
    (hleft : RustSourceAbstraction.SourceFresh code left)
    (hright : RustSourceAbstraction.SourceFresh code right)
    (budgets : Nat → Option Bounds) (state : State n) (index : Nat)
    (h : sourceProbe relation le left right target code budgets state index = some .exhausted) :
    Holds relation left.denote right.denote := by
  cases hb : budgets index with
  | none => simp [sourceProbe, hb] at h
  | some bounds =>
      have checked : boundedAttempt relation (CegarEncoding.scalarTest Atom.test code)
          (RustSourceIntegration.keyedLowered target state.active state.order (Expr.normalize le left))
          (RustSourceIntegration.keyedLowered target state.active state.order (Expr.normalize le right))
          bounds = .exhausted := by simpa [sourceProbe, hb] using h
      have ha := boundedAttempt_exhausted relation (CegarEncoding.scalarTest Atom.test code)
        _ _ bounds checked
      cases relation with
      | equivalent =>
          exact RustSourceIntegration.keyed_normalized_scalar_equivalent
            target state.active state.order code hinj le left right hleft hright ha
      | included =>
          exact RustSourceIntegration.keyed_normalized_scalar_included
            target state.active state.order code hinj le left right hleft hright ha

def run (relation : Relation) (le : Expr → Expr → Bool) (left right : Expr)
    (target : Fin n → Expr) (code : Fin n → Scalar) (allowMarkers : Bool)
    (maxRefinements : Nat) (budgets : Nat → Option Bounds)
    (concrete : Nat → Option (Answer Scalar)) : Outcome Scalar n :=
  if mayAbstract code left right allowMarkers then
    loop code (sourceProbe relation le left right target code budgets) concrete
      maxRefinements (State.all n) 0
  else finish (State.all n) (fallback concrete 0)

theorem run_sound (relation : Relation) (le : Expr → Expr → Bool) (left right : Expr)
    (target : Fin n → Expr) (code : Fin n → Scalar) (hinj : Function.Injective code)
    (allowMarkers : Bool) (maxRefinements : Nat) (budgets : Nat → Option Bounds)
    (concrete : Nat → Option (Answer Scalar))
    (hconcrete : ∀ index answer, concrete index = some answer →
      answer.Sound relation left.denote right.denote) :
    (run relation le left right target code allowMarkers maxRefinements budgets concrete).report.answer.Sound relation left.denote right.denote := by
  unfold run
  split
  next accepted =>
    obtain ⟨hl, hr⟩ := mayAbstract_guards code left right allowMarkers accepted
    exact loop_sound code relation left.denote right.denote _ concrete
      (sourceProbe_positive relation le left right target code hinj hl hr budgets)
      hconcrete maxRefinements (State.all n) 0
  next rejected => exact fallback_sound relation _ _ concrete hconcrete 0

theorem run_definitive (relation : Relation) (le : Expr → Expr → Bool) (left right : Expr)
    (target : Fin n → Expr) (code : Fin n → Scalar) (allowMarkers : Bool)
    (maxRefinements : Nat) (budgets : Nat → Option Bounds)
    (concrete : Nat → Option (Answer Scalar))
    (hbudgets : ∀ index, ∃ bounds, budgets index = some bounds)
    (hconcrete : ∀ index, (fallback concrete index).answer.verdict ≠ .unknown) :
    (run relation le left right target code allowMarkers maxRefinements budgets concrete).report.answer.verdict ≠ .unknown := by
  unfold run
  split
  next accepted =>
    apply loop_definitive
    · intro state index
      obtain ⟨bounds, hb⟩ := hbudgets index
      rw [sourceProbe, hb]
      exact ⟨_, rfl⟩
    · exact hconcrete
  next rejected => exact hconcrete 0

theorem run_bounds (relation : Relation) (le : Expr → Expr → Bool) (left right : Expr)
    (target : Fin n → Expr) (code : Fin n → Scalar) (allowMarkers : Bool)
    (maxRefinements : Nat) (budgets : Nat → Option Bounds)
    (concrete : Nat → Option (Answer Scalar)) :
    (run relation le left right target code allowMarkers maxRefinements budgets concrete).report.abstractCalls ≤ maxRefinements + 1 ∧
    (run relation le left right target code allowMarkers maxRefinements budgets concrete).report.refinements ≤ min maxRefinements n ∧
    (run relation le left right target code allowMarkers maxRefinements budgets concrete).report.concreteCalls ≤ 1 := by
  unfold run
  split
  next accepted =>
    obtain ⟨ha, hr, hn, hcon⟩ := loop_bounds code
      (sourceProbe relation le left right target code budgets) concrete maxRefinements
      (State.all n) 0 (consistent_all n)
    exact ⟨ha, le_min hr (by simpa [State.all] using hn), hcon⟩
  next rejected =>
    cases hc : concrete 0 <;> simp [finish, fallback, hc]

theorem run_state_invariants (relation : Relation) (le : Expr → Expr → Bool) (left right : Expr)
    (target : Fin n → Expr) (code : Fin n → Scalar) (allowMarkers : Bool)
    (maxRefinements : Nat) (budgets : Nat → Option Bounds)
    (concrete : Nat → Option (Answer Scalar)) :
    Consistent
      (run relation le left right target code allowMarkers maxRefinements budgets concrete).state.active
      (run relation le left right target code allowMarkers maxRefinements budgets concrete).state.order := by
  unfold run
  split
  next accepted => exact (loop_state_invariants code _ concrete maxRefinements (State.all n) 0
    (consistent_all n)).1
  next rejected => exact consistent_all n

theorem run_negative_origin (relation : Relation) (le : Expr → Expr → Bool) (left right : Expr)
    (target : Fin n → Expr) (code : Fin n → Scalar) (allowMarkers : Bool)
    (maxRefinements : Nat) (budgets : Nat → Option Bounds)
    (concrete : Nat → Option (Answer Scalar)) (witness : Option (List Scalar))
    (h : (run relation le left right target code allowMarkers maxRefinements budgets concrete).report.answer = .no witness) : ∃ index, concrete index = some (.no witness) := by
  unfold run at h
  split at h
  next accepted => exact loop_negative_origin code _ concrete maxRefinements (State.all n) 0 witness h
  next rejected =>
    cases hc : concrete 0 with
    | none => simp [finish, fallback, hc] at h
    | some answer =>
        have heq : answer = .no witness := by simpa [finish, fallback, hc] using h
        exact ⟨0, heq ▸ hc⟩

def runBounded (relation : Relation) (le : Expr → Expr → Bool) (left right : Expr)
    (target : Fin n → Expr) (code : Fin n → Scalar) (allowMarkers : Bool)
    (maxRefinements : Nat) (budgets : Nat → Option Bounds) : Outcome Scalar n :=
  run relation le left right target code allowMarkers maxRefinements budgets
    (boundedConcrete relation Atom.test (core left) (core right) budgets)

theorem runBounded_sound (relation : Relation) (le : Expr → Expr → Bool) (left right : Expr)
    (target : Fin n → Expr) (code : Fin n → Scalar) (hinj : Function.Injective code)
    (allowMarkers : Bool) (maxRefinements : Nat) (budgets : Nat → Option Bounds) :
    (runBounded relation le left right target code allowMarkers maxRefinements budgets).report.answer.Sound relation left.denote right.denote := by
  apply run_sound relation le left right target code hinj allowMarkers maxRefinements budgets
  intro index answer h
  simpa only [core_denote] using
    boundedConcrete_sound relation Atom.test (core left) (core right) budgets index answer h

theorem runBounded_bounds (relation : Relation) (le : Expr → Expr → Bool) (left right : Expr)
    (target : Fin n → Expr) (code : Fin n → Scalar) (allowMarkers : Bool)
    (maxRefinements : Nat) (budgets : Nat → Option Bounds) :
    (runBounded relation le left right target code allowMarkers maxRefinements budgets).report.abstractCalls ≤ maxRefinements + 1 ∧
    (runBounded relation le left right target code allowMarkers maxRefinements budgets).report.refinements ≤ min maxRefinements n ∧
    (runBounded relation le left right target code allowMarkers maxRefinements budgets).report.concreteCalls ≤ 1 :=
  run_bounds relation le left right target code allowMarkers maxRefinements budgets _

/-- Every bounded negative is a concrete, minimum-symbol-length counterexample. -/
theorem runBounded_no_shortest (relation : Relation) (le : Expr → Expr → Bool) (left right : Expr)
    (target : Fin n → Expr) (code : Fin n → Scalar) (allowMarkers : Bool)
    (maxRefinements : Nat) (budgets : Nat → Option Bounds) (witness : Option (List Scalar))
    (h : (runBounded relation le left right target code allowMarkers maxRefinements budgets).report.answer = .no witness) :
    ∃ word, witness = some word ∧ BadWord relation left.denote right.denote word ∧
      ∀ other, BadWord relation left.denote right.denote other → word.length ≤ other.length := by
  obtain ⟨index, horigin⟩ := run_negative_origin relation le left right target code allowMarkers
    maxRefinements budgets _ witness h
  cases hb : budgets index with
  | none => simp [boundedConcrete, hb] at horigin
  | some bounds =>
      have heq : fromBounded (boundedAttempt relation Atom.test (core left) (core right) bounds) =
          .no witness := by simpa [boundedConcrete, hb] using horigin
      cases ha : boundedAttempt relation Atom.test (core left) (core right) bounds with
      | exhausted => simp [ha, fromBounded] at heq
      | unknown => simp [ha, fromBounded] at heq
      | found word =>
          have hw : witness = some word := by simpa [ha, fromBounded, eq_comm] using heq
          refine ⟨word, hw, ?_⟩
          simpa only [core_denote] using
            boundedAttempt_found relation Atom.test (core left) (core right) bounds word ha

end RegexRel.RustSourceLoop
