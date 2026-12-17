module

public import RegexRel.RustOwnedNormalize
public import RegexRel.RustRecursiveSourceContract

@[expose] public section

namespace RegexRel.RustOwnedSourceContract

/-!
The normalizer produces the two owned-cell results once. Candidate selection,
keyed abstraction, refinement, and the finite scalar search reuse the source
reference algorithms. These compute in Lean's model, including the complete
finite fallback. The contract concerns modeled reports and cooperative call
bounds, and supplies no production worklist, parsing, or timing refinement.
-/

open RustAstAdapter (Expr Atom)
open RustSourceKey (State)
open CegarLoop
open RustQuickSortRecursiveResourceEnvelope (CapacityEnvelope)
open RustRecursiveSourceContract (BoundedContract)

def normalizePair (elementBytes heapCapacity : Nat) (left right : Expr) : Option (Expr × Expr) := do
  let leftNormalized ← RustOwnedNormalize.normalize elementBytes heapCapacity left
  let rightNormalized ← RustOwnedNormalize.normalize elementBytes heapCapacity right
  pure (leftNormalized, rightNormalized)

theorem normalizePair_exact (elementBytes heapCapacity : Nat) (left right : Expr)
    (positive : 0 < elementBytes) (leftCapacity : CapacityEnvelope heapCapacity left)
    (rightCapacity : CapacityEnvelope heapCapacity right) :
    normalizePair elementBytes heapCapacity left right =
      some (Expr.normalize RustDebugFullOrder.le left, Expr.normalize RustDebugFullOrder.le right) := by
  simp only [normalizePair, bind, pure,
    RustOwnedNormalize.normalize_admitted elementBytes heapCapacity left positive leftCapacity,
    RustOwnedNormalize.normalize_admitted elementBytes heapCapacity right positive rightCapacity,
    Option.bind_some, RustDebugFullNormalize.normalize]

def prepare (scoreCap : Nat) (normalized : Expr × Expr) (requested : Nat) :
    RustSourceConstruction.InitialMap :=
  RustSourceConstruction.build scoreCap RustDebugDerivedIntegration.structuralKey normalized.1 normalized.2 requested

/-- The checked normalized values are cached and reused by each probe. The
original source expressions still drive freshness and concrete evaluation. -/
def probe {n : Nat} (relation : Relation) (normalized : Expr × Expr)
    (target : Fin n → Expr) (code : Fin n → Scalar) (budgets : Nat → Option Bounds)
    (state : State n) (index : Nat) : Option (BoundedSearch.Result Scalar) :=
  (budgets index).map fun bounds =>
    boundedAttempt relation (CegarEncoding.scalarTest Atom.test code)
      (RustSourceIntegration.keyedLowered target state.active state.order normalized.1)
      (RustSourceIntegration.keyedLowered target state.active state.order normalized.2) bounds

def runWithMap {n : Nat} (relation : Relation) (originalLeft originalRight : Expr)
    (normalized : Expr × Expr) (target : Fin n → Expr) (code : Fin n → Scalar)
    (allowMarkers : Bool) (maxRefinements : Nat) (budgets : Nat → Option Bounds)
    (concrete : Nat → Option (Answer Scalar)) : RustSourceLoop.Outcome Scalar n :=
  if RustSourceLoop.mayAbstract code originalLeft originalRight allowMarkers then
    RustSourceLoop.loop code (probe relation normalized target code budgets) concrete maxRefinements (State.all n) 0
  else RustSourceLoop.finish (State.all n) (fallback concrete 0)

theorem runWithMap_guard_rejected {n : Nat} (relation : Relation) (left right : Expr)
    (normalized : Expr × Expr) (target : Fin n → Expr) (code : Fin n → Scalar)
    (allowMarkers : Bool) (maxRefinements : Nat) (budgets : Nat → Option Bounds)
    (concrete : Nat → Option (Answer Scalar))
    (rejected : RustSourceLoop.mayAbstract code left right allowMarkers = false) :
    runWithMap relation left right normalized target code allowMarkers maxRefinements budgets concrete =
      RustSourceLoop.finish (State.all n) (fallback concrete 0) := by
  simp [runWithMap, rejected]

theorem probe_exact {n : Nat} (relation : Relation) (left right : Expr)
    (target : Fin n → Expr) (code : Fin n → Scalar) (budgets : Nat → Option Bounds)
    (state : State n) (index : Nat) :
    probe relation (Expr.normalize RustDebugFullOrder.le left, Expr.normalize RustDebugFullOrder.le right)
      target code budgets state index =
        RustSourceLoop.sourceProbe relation RustDebugFullOrder.le left right target code budgets state index := rfl

theorem runWithMap_exact {n : Nat} (relation : Relation) (left right : Expr)
    (target : Fin n → Expr) (code : Fin n → Scalar)
    (allowMarkers : Bool) (maxRefinements : Nat) (budgets : Nat → Option Bounds)
    (concrete : Nat → Option (Answer Scalar)) :
    runWithMap relation left right
      (Expr.normalize RustDebugFullOrder.le left, Expr.normalize RustDebugFullOrder.le right)
      target code allowMarkers maxRefinements budgets concrete =
      RustSourceLoop.run relation RustDebugFullOrder.le left right target code
        allowMarkers maxRefinements budgets concrete := by
  unfold runWithMap RustSourceLoop.run
  have agreement := funext (fun state => funext (probe_exact relation left right target code budgets state))
  rw [agreement]

def runBounded (elementBytes heapCapacity : Nat) (relation : Relation)
    (scoreCap : Nat) (left right : Expr) (requested : Nat)
    (allowMarkers : Bool) (maxRefinements : Nat) (budgets : Nat → Option Bounds) :
    Option (Report Scalar) :=
  (normalizePair elementBytes heapCapacity left right).map fun normalized =>
    let prepared := prepare scoreCap normalized requested
    (runWithMap relation left right normalized prepared.target prepared.code allowMarkers maxRefinements budgets
      (boundedConcrete relation Atom.test (RustSourceLoop.core left) (RustSourceLoop.core right) budgets)).report

theorem runBounded_exact (elementBytes heapCapacity : Nat) (relation : Relation)
    (scoreCap : Nat) (left right : Expr) (requested : Nat)
    (allowMarkers : Bool) (maxRefinements : Nat) (budgets : Nat → Option Bounds)
    (positive : 0 < elementBytes) (leftCapacity : CapacityEnvelope heapCapacity left)
    (rightCapacity : CapacityEnvelope heapCapacity right) :
    runBounded elementBytes heapCapacity relation scoreCap left right requested allowMarkers maxRefinements budgets =
      some (RustSourceConstruction.runBounded relation scoreCap RustDebugDerivedIntegration.structuralKey
        RustDebugFullOrder.le left right requested allowMarkers maxRefinements budgets) := by
  unfold runBounded
  rw [normalizePair_exact _ _ _ _ positive leftCapacity rightCapacity, Option.map_some]
  dsimp only
  rw [runWithMap_exact]
  rfl

theorem admitted_bounded_contract (elementBytes heapCapacity : Nat) (relation : Relation)
    (scoreCap : Nat) (left right : Expr) (requested : Nat)
    (allowMarkers : Bool) (maxRefinements : Nat) (budgets : Nat → Option Bounds)
    (positive : 0 < elementBytes) (leftCapacity : CapacityEnvelope heapCapacity left)
    (rightCapacity : CapacityEnvelope heapCapacity right) :
    ∃ report, runBounded elementBytes heapCapacity relation scoreCap left right requested
      allowMarkers maxRefinements budgets = some report ∧
      BoundedContract relation left right requested maxRefinements report := by
  refine ⟨_, runBounded_exact _ _ _ _ _ _ _ _ _ _ positive leftCapacity rightCapacity, ?_⟩
  exact ⟨RustSourceConstruction.runBounded_sound relation scoreCap RustDebugDerivedIntegration.structuralKey
      RustDebugFullOrder.le left right requested allowMarkers maxRefinements budgets,
    RustSourceConstruction.runBounded_no_shortest relation scoreCap RustDebugDerivedIntegration.structuralKey
      RustDebugFullOrder.le left right requested allowMarkers maxRefinements budgets,
    RustSourceConstruction.runBounded_bounds relation scoreCap RustDebugDerivedIntegration.structuralKey
      RustDebugFullOrder.le left right requested allowMarkers maxRefinements budgets⟩

def completeDecision (elementBytes heapCapacity : Nat) (relation : Relation)
    (scoreCap : Nat) (left right : Expr) (requested : Nat)
    (allowMarkers : Bool) (maxRefinements : Nat) (abstractBounds : Bounds) : Option Bool :=
  (normalizePair elementBytes heapCapacity left right).map fun normalized =>
    let prepared := prepare scoreCap normalized requested
    decide ((runWithMap relation left right normalized prepared.target prepared.code allowMarkers maxRefinements
      (fun _ => some abstractBounds) (fun _ => some (CegarAgreement.totalAnswer relation Atom.test
        (RustSourceLoop.core left) (RustSourceLoop.core right)))).report.answer.verdict = .yes)

theorem completeDecision_exact (elementBytes heapCapacity : Nat) (relation : Relation)
    (scoreCap : Nat) (left right : Expr) (requested : Nat)
    (allowMarkers : Bool) (maxRefinements : Nat) (abstractBounds : Bounds)
    (positive : 0 < elementBytes) (leftCapacity : CapacityEnvelope heapCapacity left)
    (rightCapacity : CapacityEnvelope heapCapacity right) :
    completeDecision elementBytes heapCapacity relation scoreCap left right requested
      allowMarkers maxRefinements abstractBounds =
        some (RustSourceConstruction.completeDecision relation scoreCap RustDebugDerivedIntegration.structuralKey
          RustDebugFullOrder.le left right requested allowMarkers maxRefinements abstractBounds) := by
  unfold completeDecision
  rw [normalizePair_exact _ _ _ _ positive leftCapacity rightCapacity, Option.map_some]
  dsimp only
  rw [runWithMap_exact]
  rfl

theorem admitted_complete_contract (elementBytes heapCapacity : Nat) (relation : Relation)
    (scoreCap : Nat) (left right : Expr) (requested : Nat)
    (allowMarkers : Bool) (maxRefinements : Nat) (abstractBounds : Bounds)
    (positive : 0 < elementBytes) (leftCapacity : CapacityEnvelope heapCapacity left)
    (rightCapacity : CapacityEnvelope heapCapacity right) :
    completeDecision elementBytes heapCapacity relation scoreCap left right requested
      allowMarkers maxRefinements abstractBounds = some true ↔ Holds relation left.denote right.denote := by
  rw [completeDecision_exact _ _ _ _ _ _ _ _ _ _ positive leftCapacity rightCapacity, Option.some.injEq]
  exact RustSourceConstruction.completeDecision_correct relation scoreCap RustDebugDerivedIntegration.structuralKey
    RustDebugFullOrder.le left right requested allowMarkers maxRefinements abstractBounds

theorem admitted_bounded_complete_agreement (elementBytes heapCapacity : Nat) (relation : Relation)
    (scoreCap : Nat) (left right : Expr) (requested : Nat) (allowMarkers : Bool)
    (maxRefinements : Nat) (budgets : Nat → Option Bounds) (abstractBounds : Bounds)
    (positive : 0 < elementBytes) (leftCapacity : CapacityEnvelope heapCapacity left)
    (rightCapacity : CapacityEnvelope heapCapacity right) (report : Report Scalar)
    (ran : runBounded elementBytes heapCapacity relation scoreCap left right requested
      allowMarkers maxRefinements budgets = some report)
    (definitive : report.answer.verdict ≠ .unknown) :
    completeDecision elementBytes heapCapacity relation scoreCap left right requested
      allowMarkers maxRefinements abstractBounds = some true ↔ report.answer.verdict = .yes := by
  rw [admitted_complete_contract _ _ _ _ _ _ _ _ _ _ positive leftCapacity rightCapacity]
  obtain ⟨checked, checkedBy, contract⟩ := admitted_bounded_contract elementBytes heapCapacity
    relation scoreCap left right requested allowMarkers maxRefinements budgets positive leftCapacity rightCapacity
  have equality : checked = report := Option.some.inj (checkedBy.symm.trans ran)
  subst checked
  cases result : report.answer with
  | yes =>
    have holds := contract.sound
    rw [result] at holds
    simp [Answer.verdict, show Holds relation left.denote right.denote from holds]
  | no witness =>
    have sound := contract.sound
    rw [result] at sound
    simp [Answer.verdict, sound.1]
  | unknown => exact False.elim (definitive (congrArg Answer.verdict result))

namespace Controls

theorem no_candidates (relation : Relation) (left right : Expr) (normalized : Expr × Expr)
    (target : Fin 0 → Expr) (code : Fin 0 → Scalar) (allowMarkers : Bool)
    (fuel : Nat) (budgets : Nat → Option Bounds) (concrete : Nat → Option (Answer Scalar)) :
    runWithMap relation left right normalized target code allowMarkers fuel budgets concrete =
      RustSourceLoop.finish (State.all 0) (fallback concrete 0) := by
  apply runWithMap_guard_rejected
  simp [RustSourceLoop.mayAbstract]

theorem abstract_budget_absent {n : Nat} (relation : Relation) (left right : Expr)
    (normalized : Expr × Expr) (target : Fin n → Expr) (code : Fin n → Scalar)
    (allowMarkers : Bool) (fuel : Nat) (budgets : Nat → Option Bounds)
    (concrete : Nat → Option (Answer Scalar))
    (admitted : RustSourceLoop.mayAbstract code left right allowMarkers = true)
    (missing : budgets 0 = none) :
    (runWithMap relation left right normalized target code allowMarkers fuel budgets concrete).report =
      { answer := .unknown } := by
  simp [runWithMap, admitted, RustSourceLoop.loop, probe, missing, RustSourceLoop.finish]

theorem abstract_exhaustion {n : Nat} (relation : Relation) (left right : Expr)
    (normalized : Expr × Expr) (target : Fin n → Expr) (code : Fin n → Scalar)
    (allowMarkers : Bool) (fuel : Nat) (budgets : Nat → Option Bounds)
    (concrete : Nat → Option (Answer Scalar))
    (admitted : RustSourceLoop.mayAbstract code left right allowMarkers = true)
    (exhausted : probe relation normalized target code budgets (State.all n) 0 = some .exhausted) :
    (runWithMap relation left right normalized target code allowMarkers fuel budgets concrete).report =
      { answer := .yes, abstractCalls := 1 } := by
  simp [runWithMap, admitted, RustSourceLoop.loop, exhausted, isExhausted, RustSourceLoop.finish]

theorem two_refinements_then_budget_absent {n : Nat} (relation : Relation) (left right : Expr)
    (normalized : Expr × Expr) (target : Fin n → Expr) (code : Fin n → Scalar)
    (allowMarkers : Bool) (fuel : Nat) (budgets : Nat → Option Bounds)
    (concrete : Nat → Option (Answer Scalar))
    (admitted : RustSourceLoop.mayAbstract code left right allowMarkers = true)
    (initialLive : (State.all n).active ≠ ∅)
    (nextLive : (RustSourceRefinement.refine code (State.all n) none).active ≠ ∅)
    (first : probe relation normalized target code budgets (State.all n) 0 = some .unknown)
    (second : probe relation normalized target code budgets
      (RustSourceRefinement.refine code (State.all n) none) 1 = some .unknown)
    (missing : budgets 2 = none) :
    (runWithMap relation left right normalized target code allowMarkers (fuel + 2) budgets concrete).report =
      { answer := .unknown, abstractCalls := 2, refinements := 2 } := by
  rw [runWithMap, ite_eq_left admitted, RustSourceLoop.loop, first]
  simp only [isExhausted, Bool.false_eq_true, ite_false, initialLive, hint]
  rw [RustSourceLoop.loop, second]
  simp only [isExhausted, Bool.false_eq_true, ite_false, nextLive, hint]
  change (RustSourceLoop.recordRefinement (RustSourceLoop.recordRefinement
    (RustSourceLoop.loop code (probe relation normalized target code budgets) concrete fuel
      (RustSourceRefinement.refine code (RustSourceRefinement.refine code (State.all n) none) none) 2))).report = _
  rw [RustSourceLoop.loop]
  simp [probe, missing, RustSourceLoop.finish, RustSourceLoop.recordRefinement, afterRefinement]

end Controls

end RegexRel.RustOwnedSourceContract
