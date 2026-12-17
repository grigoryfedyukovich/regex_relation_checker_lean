module

public import RegexRel.RustSourceConstruction
public import RegexRel.RustQuickSortRecursiveResourceEnvelope

@[expose] public section

/-!
# Source CEGAR through the admitted recursive Debug normalizer

This module composes the Stage85--87 normalizer with the computed source-map
runner.  Both candidate preparation and every abstract probe use
`normalizeWithRecursiveEntry`.  The freshness guard still examines the two
original ASTs, and concrete fallback still lowers those original ASTs.

Exact equality with the accepted source runner transports soundness, shortest
negative witnesses, call bounds, and total finite decision correctness.  A
separate two-input capacity premise guarantees that all characterized large
normalization calls take the recursive stable entry.  The semantic equality
is unconditional because the normalizer is totalized; fallback freedom is
claimed only with that capacity premise.

The runner remains a noncomputable source model.  Candidate ranking uses the
accepted source-selection model and concrete structural Debug key; physical
containers, pointer execution, allocator success, and real deadlines are
outside this composition.
-/

namespace RegexRel.RustRecursiveSourceContract

open RustAstAdapter (Expr Atom)
open RustSourceKey (State)
open CegarLoop
open RustQuickSortRecursiveNormalize
open RustQuickSortRecursiveAdmission
open RustQuickSortRecursiveResourceEnvelope (CapacityEnvelope)
open RustStableEntryRecursiveNormalize (LargeResources)

variable {n : Nat}

/-- The recursive normalizer is the exact source normalizer at the concrete
full-expression Debug comparator. -/
theorem normalize_eq (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (root : Expr) :
    normalizeWithRecursiveEntry smallElement elementBytes heapCapacity root =
      Expr.normalize RustDebugFullOrder.le root := by
  simpa only [RustDebugFullNormalize.normalize] using
    normalizeWithRecursiveEntry_eq smallElement elementBytes heapCapacity root

/-- Prepare the computed candidate map from recursively normalized inputs.
The renderer is the accepted ordinary Debug encoding of canonical keys. -/
noncomputable def prepare (smallElement : Bool) (elementBytes heapCapacity scoreCap : Nat)
    (left right : Expr) (requested : Nat) : RustSourceConstruction.InitialMap :=
  RustSourceConstruction.build scoreCap RustDebugDerivedIntegration.structuralKey
    (normalizeWithRecursiveEntry smallElement elementBytes heapCapacity left)
    (normalizeWithRecursiveEntry smallElement elementBytes heapCapacity right) requested

theorem prepare_eq (smallElement : Bool) (elementBytes heapCapacity scoreCap : Nat)
    (left right : Expr) (requested : Nat) :
    prepare smallElement elementBytes heapCapacity scoreCap left right requested =
      RustSourceConstruction.build scoreCap RustDebugDerivedIntegration.structuralKey
        (Expr.normalize RustDebugFullOrder.le left)
        (Expr.normalize RustDebugFullOrder.le right) requested := by
  simp only [prepare, normalize_eq]

/-- The selected representatives also agree with the existing source-order
Debug candidate selection, including its root exclusion and count bound. -/
theorem prepare_entries_eq_source_selection (smallElement : Bool)
    (elementBytes heapCapacity scoreCap : Nat) (left right : Expr) (requested : Nat) :
    (prepare smallElement elementBytes heapCapacity scoreCap left right requested).entries =
      RustDebugDerivedIntegration.select scoreCap
        (normalizeWithRecursiveEntry smallElement elementBytes heapCapacity left)
        (normalizeWithRecursiveEntry smallElement elementBytes heapCapacity right) requested := by
  exact (RustDebugDerivedIntegration.select_eq_source scoreCap
    (normalizeWithRecursiveEntry smallElement elementBytes heapCapacity left)
    (normalizeWithRecursiveEntry smallElement elementBytes heapCapacity right) requested).symm

/-- Rebuild an abstract probe from the same original inputs using the recursive
normalizer before keyed abstraction and lowering. -/
noncomputable def sourceProbe (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (relation : Relation) (left right : Expr) (target : Fin n → Expr)
    (code : Fin n → Scalar) (budgets : Nat → Option Bounds)
    (state : State n) (index : Nat) : Option (BoundedSearch.Result Scalar) :=
  (budgets index).map fun bounds =>
    boundedAttempt relation (CegarEncoding.scalarTest Atom.test code)
      (RustSourceIntegration.keyedLowered target state.active state.order
        (normalizeWithRecursiveEntry smallElement elementBytes heapCapacity left))
      (RustSourceIntegration.keyedLowered target state.active state.order
        (normalizeWithRecursiveEntry smallElement elementBytes heapCapacity right)) bounds

theorem sourceProbe_eq (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (relation : Relation) (left right : Expr) (target : Fin n → Expr)
    (code : Fin n → Scalar) (budgets : Nat → Option Bounds)
    (state : State n) (index : Nat) :
    sourceProbe smallElement elementBytes heapCapacity relation left right target code
        budgets state index =
      RustSourceLoop.sourceProbe relation RustDebugFullOrder.le left right target code
        budgets state index := by
  simp only [sourceProbe, RustSourceLoop.sourceProbe, normalize_eq]

/-- Preserve the original-tree guard and concrete callback, changing only the
normalization used to construct abstract probes. -/
noncomputable def runWithMap (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (relation : Relation) (left right : Expr) (target : Fin n → Expr)
    (code : Fin n → Scalar) (allowMarkers : Bool) (maxRefinements : Nat)
    (budgets : Nat → Option Bounds) (concrete : Nat → Option (Answer Scalar)) :
    RustSourceLoop.Outcome Scalar n :=
  if RustSourceLoop.mayAbstract code left right allowMarkers then
    RustSourceLoop.loop code
      (sourceProbe smallElement elementBytes heapCapacity relation left right target code budgets)
      concrete maxRefinements (State.all n) 0
  else RustSourceLoop.finish (State.all n) (fallback concrete 0)

theorem runWithMap_eq (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (relation : Relation) (left right : Expr) (target : Fin n → Expr)
    (code : Fin n → Scalar) (allowMarkers : Bool) (maxRefinements : Nat)
    (budgets : Nat → Option Bounds) (concrete : Nat → Option (Answer Scalar)) :
    runWithMap smallElement elementBytes heapCapacity relation left right target code
        allowMarkers maxRefinements budgets concrete =
      RustSourceLoop.run relation RustDebugFullOrder.le left right target code
        allowMarkers maxRefinements budgets concrete := by
  have probe_eq :
      sourceProbe smallElement elementBytes heapCapacity relation left right target code budgets =
        RustSourceLoop.sourceProbe relation RustDebugFullOrder.le left right target code budgets := by
    funext state index
    exact sourceProbe_eq smallElement elementBytes heapCapacity relation left right
      target code budgets state index
  simp only [runWithMap, RustSourceLoop.run, probe_eq]

/-- Rejection by the original-tree freshness guard goes directly to concrete
fallback, without substituting normalized inputs for that guard. -/
theorem runWithMap_guard_rejected (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (relation : Relation) (left right : Expr) (target : Fin n → Expr)
    (code : Fin n → Scalar) (allowMarkers : Bool) (maxRefinements : Nat)
    (budgets : Nat → Option Bounds) (concrete : Nat → Option (Answer Scalar))
    (rejected : RustSourceLoop.mayAbstract code left right allowMarkers = false) :
    runWithMap smallElement elementBytes heapCapacity relation left right target code
        allowMarkers maxRefinements budgets concrete =
      RustSourceLoop.finish (State.all n) (fallback concrete 0) := by
  simp only [runWithMap, rejected, Bool.false_eq_true, ite_false]

/-- Computed bounded source entry.  Preparation and abstract probes use the
recursive normalizer; concrete search still receives the original ASTs. -/
noncomputable def runBounded (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (relation : Relation) (scoreCap : Nat) (left right : Expr) (requested : Nat)
    (allowMarkers : Bool) (maxRefinements : Nat) (budgets : Nat → Option Bounds) :
    Report Scalar :=
  let map := prepare smallElement elementBytes heapCapacity scoreCap left right requested
  (runWithMap smallElement elementBytes heapCapacity relation left right map.target map.code
    allowMarkers maxRefinements budgets
    (boundedConcrete relation Atom.test (RustSourceLoop.core left)
      (RustSourceLoop.core right) budgets)).report

theorem runBounded_eq (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (relation : Relation) (scoreCap : Nat) (left right : Expr) (requested : Nat)
    (allowMarkers : Bool) (maxRefinements : Nat) (budgets : Nat → Option Bounds) :
    runBounded smallElement elementBytes heapCapacity relation scoreCap left right requested
        allowMarkers maxRefinements budgets =
      RustSourceConstruction.runBounded relation scoreCap
        RustDebugDerivedIntegration.structuralKey RustDebugFullOrder.le left right requested
        allowMarkers maxRefinements budgets := by
  let map := prepare smallElement elementBytes heapCapacity scoreCap left right requested
  let reportFor : RustSourceConstruction.InitialMap → Report Scalar := fun current =>
    (RustSourceLoop.runBounded relation RustDebugFullOrder.le left right
      current.target current.code allowMarkers maxRefinements budgets).report
  have execution := runWithMap_eq smallElement elementBytes heapCapacity
    relation left right map.target map.code allowMarkers maxRefinements budgets
    (boundedConcrete relation Atom.test (RustSourceLoop.core left)
      (RustSourceLoop.core right) budgets)
  have report_eq :
      runBounded smallElement elementBytes heapCapacity relation scoreCap left right requested
        allowMarkers maxRefinements budgets = reportFor map := by
    exact congrArg
      (fun result : RustSourceLoop.Outcome Scalar map.entries.length => result.report)
      execution
  exact report_eq.trans (congrArg reportFor
    (prepare_eq smallElement elementBytes heapCapacity scoreCap left right requested))

theorem runBounded_sound (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (relation : Relation) (scoreCap : Nat) (left right : Expr) (requested : Nat)
    (allowMarkers : Bool) (maxRefinements : Nat) (budgets : Nat → Option Bounds) :
    (runBounded smallElement elementBytes heapCapacity relation scoreCap left right requested
      allowMarkers maxRefinements budgets).answer.Sound relation left.denote right.denote := by
  rw [runBounded_eq]
  exact RustSourceConstruction.runBounded_sound relation scoreCap
    RustDebugDerivedIntegration.structuralKey RustDebugFullOrder.le left right requested
    allowMarkers maxRefinements budgets

theorem runBounded_no_shortest (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (relation : Relation) (scoreCap : Nat) (left right : Expr) (requested : Nat)
    (allowMarkers : Bool) (maxRefinements : Nat) (budgets : Nat → Option Bounds)
    (witness : Option (List Scalar))
    (negative : (runBounded smallElement elementBytes heapCapacity relation scoreCap
      left right requested allowMarkers maxRefinements budgets).answer = .no witness) :
    ∃ word, witness = some word ∧ BadWord relation left.denote right.denote word ∧
      ∀ other, BadWord relation left.denote right.denote other → word.length ≤ other.length := by
  rw [runBounded_eq] at negative
  exact RustSourceConstruction.runBounded_no_shortest relation scoreCap
    RustDebugDerivedIntegration.structuralKey RustDebugFullOrder.le left right requested
    allowMarkers maxRefinements budgets witness negative

theorem runBounded_bounds (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (relation : Relation) (scoreCap : Nat) (left right : Expr) (requested : Nat)
    (allowMarkers : Bool) (maxRefinements : Nat) (budgets : Nat → Option Bounds) :
    (runBounded smallElement elementBytes heapCapacity relation scoreCap left right requested
      allowMarkers maxRefinements budgets).abstractCalls ≤ maxRefinements + 1 ∧
    (runBounded smallElement elementBytes heapCapacity relation scoreCap left right requested
      allowMarkers maxRefinements budgets).refinements ≤ min maxRefinements requested ∧
    (runBounded smallElement elementBytes heapCapacity relation scoreCap left right requested
      allowMarkers maxRefinements budgets).concreteCalls ≤ 1 := by
  simp only [runBounded_eq]
  exact RustSourceConstruction.runBounded_bounds relation scoreCap
    RustDebugDerivedIntegration.structuralKey RustDebugFullOrder.le left right requested
    allowMarkers maxRefinements budgets

theorem bounded_total_agreement (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (relation : Relation) (scoreCap : Nat) (left right : Expr) (requested : Nat)
    (allowMarkers : Bool) (maxRefinements : Nat) (budgets : Nat → Option Bounds)
    (definitive : (runBounded smallElement elementBytes heapCapacity relation scoreCap
      left right requested allowMarkers maxRefinements budgets).answer.verdict ≠ .unknown) :
    (runBounded smallElement elementBytes heapCapacity relation scoreCap left right requested
      allowMarkers maxRefinements budgets).answer.verdict =
      (CegarAgreement.totalAnswer relation Atom.test
        (RustSourceLoop.core left) (RustSourceLoop.core right)).verdict := by
  rw [runBounded_eq] at definitive ⊢
  exact RustSourceConstruction.bounded_total_agreement relation scoreCap
    RustDebugDerivedIntegration.structuralKey RustDebugFullOrder.le left right requested
    allowMarkers maxRefinements budgets definitive

/-- Total finite mode shares the recursive preparation and probe path.  Its
negative result is a verdict; witness extraction belongs to bounded mode. -/
noncomputable def completeDecision (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (relation : Relation) (scoreCap : Nat) (left right : Expr) (requested : Nat)
    (allowMarkers : Bool) (maxRefinements : Nat) (abstractBounds : Bounds) : Bool :=
  let map := prepare smallElement elementBytes heapCapacity scoreCap left right requested
  decide ((runWithMap smallElement elementBytes heapCapacity relation left right
    map.target map.code allowMarkers maxRefinements (fun _ => some abstractBounds)
    (fun _ => some (CegarAgreement.totalAnswer relation Atom.test
      (RustSourceLoop.core left) (RustSourceLoop.core right)))).report.answer.verdict = .yes)

theorem completeDecision_eq (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (relation : Relation) (scoreCap : Nat) (left right : Expr) (requested : Nat)
    (allowMarkers : Bool) (maxRefinements : Nat) (abstractBounds : Bounds) :
    completeDecision smallElement elementBytes heapCapacity relation scoreCap left right
        requested allowMarkers maxRefinements abstractBounds =
      RustSourceConstruction.completeDecision relation scoreCap
        RustDebugDerivedIntegration.structuralKey RustDebugFullOrder.le left right requested
        allowMarkers maxRefinements abstractBounds := by
  let map := prepare smallElement elementBytes heapCapacity scoreCap left right requested
  have observed := congrArg
    (fun outcome : RustSourceLoop.Outcome Scalar map.entries.length =>
      decide (outcome.report.answer.verdict = .yes))
    (runWithMap_eq smallElement elementBytes heapCapacity relation left right
      map.target map.code allowMarkers maxRefinements (fun _ => some abstractBounds)
      (fun _ => some (CegarAgreement.totalAnswer relation Atom.test
        (RustSourceLoop.core left) (RustSourceLoop.core right))))
  exact observed.trans (congrArg
    (fun prepared : RustSourceConstruction.InitialMap =>
      RustSourceAgreement.completeDecision relation RustDebugFullOrder.le left right
        prepared.target prepared.code allowMarkers maxRefinements abstractBounds)
    (prepare_eq smallElement elementBytes heapCapacity scoreCap left right requested))

theorem completeDecision_correct (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (relation : Relation) (scoreCap : Nat) (left right : Expr) (requested : Nat)
    (allowMarkers : Bool) (maxRefinements : Nat) (abstractBounds : Bounds) :
    completeDecision smallElement elementBytes heapCapacity relation scoreCap left right
      requested allowMarkers maxRefinements abstractBounds = true ↔
        Holds relation left.denote right.denote := by
  rw [completeDecision_eq]
  exact RustSourceConstruction.completeDecision_correct relation scoreCap
    RustDebugDerivedIntegration.structuralKey RustDebugFullOrder.le left right requested
    allowMarkers maxRefinements abstractBounds

/-- Every characterized large normalization call uses the recursive entry
through the entire small/large sorting front. -/
def NoSpecificationFallback (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (root : Expr) : Prop :=
  ∀ entries,
    LargeNormalizationCall smallElement elementBytes heapCapacity root entries →
      ∃ resources : LargeResources elementBytes heapCapacity entries.length,
        RustInsertionSortNormalize.sortFront
            (recursiveEntryLarge smallElement elementBytes heapCapacity) entries =
          RustQuickSortRecursiveEntry.recursiveNormalEntry RustDebugFullOrder.exprString
            smallElement elementBytes heapCapacity entries resources.1

theorem noSpecificationFallback_of_capacity (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (root : Expr)
    (capacity : CapacityEnvelope heapCapacity root) :
    NoSpecificationFallback smallElement elementBytes heapCapacity root := by
  intro entries call
  exact largeNormalizationCall_sortFront_executes_recursiveEntry smallElement
    elementBytes heapCapacity root
    (RustQuickSortRecursiveResourceEnvelope.capacityEnvelope_wholeExpressionResources
      elementBytes heapCapacity root capacity) entries call

/-- The whole-input normalization interface consumed by both preparation and
every later abstract probe of the original input. -/
structure NormalizationContract (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (root : Expr) : Prop where
  canonical : normalizeWithRecursiveEntry smallElement elementBytes heapCapacity root =
    Expr.normalize RustDebugFullOrder.le root
  language : (normalizeWithRecursiveEntry smallElement elementBytes heapCapacity root).denote =
    root.denote
  normalForm : RustDebugNormalForm.NormalForm
    (normalizeWithRecursiveEntry smallElement elementBytes heapCapacity root)
  noFallback : NoSpecificationFallback smallElement elementBytes heapCapacity root

theorem normalization_contract (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (root : Expr) (capacity : CapacityEnvelope heapCapacity root) :
    NormalizationContract smallElement elementBytes heapCapacity root :=
  ⟨normalize_eq smallElement elementBytes heapCapacity root,
    normalizeWithRecursiveEntry_correct smallElement elementBytes heapCapacity root,
    normalizeWithRecursiveEntry_normalForm smallElement elementBytes heapCapacity root,
    noSpecificationFallback_of_capacity smallElement elementBytes heapCapacity root capacity⟩

/-- Semantic and cooperative-call guarantees for one computed bounded report. -/
structure BoundedContract (relation : Relation) (left right : Expr)
    (requested maxRefinements : Nat) (report : Report Scalar) : Prop where
  sound : report.answer.Sound relation left.denote right.denote
  negative : ∀ witness, report.answer = .no witness →
    ∃ word, witness = some word ∧ BadWord relation left.denote right.denote word ∧
      ∀ other, BadWord relation left.denote right.denote other → word.length ≤ other.length
  calls : report.abstractCalls ≤ maxRefinements + 1 ∧
    report.refinements ≤ min maxRefinements requested ∧ report.concreteCalls ≤ 1

/-- One source-model endpoint combines admission of both original input trees,
fallback-free recursive normalization, bounded answer soundness, shortest
negative witnesses, and the existing cooperative call-count bounds. -/
theorem admitted_bounded_contract (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (relation : Relation) (scoreCap : Nat) (left right : Expr) (requested : Nat)
    (allowMarkers : Bool) (maxRefinements : Nat) (budgets : Nat → Option Bounds)
    (leftCapacity : CapacityEnvelope heapCapacity left)
    (rightCapacity : CapacityEnvelope heapCapacity right) :
    NormalizationContract smallElement elementBytes heapCapacity left ∧
    NormalizationContract smallElement elementBytes heapCapacity right ∧
    BoundedContract relation left right requested maxRefinements
      (runBounded smallElement elementBytes heapCapacity relation scoreCap left right requested
        allowMarkers maxRefinements budgets) := by
  refine ⟨normalization_contract smallElement elementBytes heapCapacity left leftCapacity,
    normalization_contract smallElement elementBytes heapCapacity right rightCapacity, ?_⟩
  exact ⟨runBounded_sound smallElement elementBytes heapCapacity relation scoreCap
      left right requested allowMarkers maxRefinements budgets,
    runBounded_no_shortest smallElement elementBytes heapCapacity relation scoreCap
      left right requested allowMarkers maxRefinements budgets,
    runBounded_bounds smallElement elementBytes heapCapacity relation scoreCap
      left right requested allowMarkers maxRefinements budgets⟩

/-- The analogous admitted total endpoint decides the language relation while
retaining the same two fallback-free normalization contracts. -/
theorem admitted_complete_contract (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (relation : Relation) (scoreCap : Nat) (left right : Expr) (requested : Nat)
    (allowMarkers : Bool) (maxRefinements : Nat) (abstractBounds : Bounds)
    (leftCapacity : CapacityEnvelope heapCapacity left)
    (rightCapacity : CapacityEnvelope heapCapacity right) :
    NormalizationContract smallElement elementBytes heapCapacity left ∧
    NormalizationContract smallElement elementBytes heapCapacity right ∧
    (completeDecision smallElement elementBytes heapCapacity relation scoreCap left right
      requested allowMarkers maxRefinements abstractBounds = true ↔
        Holds relation left.denote right.denote) :=
  ⟨normalization_contract smallElement elementBytes heapCapacity left leftCapacity,
    normalization_contract smallElement elementBytes heapCapacity right rightCapacity,
    completeDecision_correct smallElement elementBytes heapCapacity relation scoreCap
      left right requested allowMarkers maxRefinements abstractBounds⟩

end RegexRel.RustRecursiveSourceContract
