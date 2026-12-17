module

public import RegexRel.RustSearchResourceEnvelope
public import RegexRel.RustSourceLoop

@[expose] public section

namespace RegexRel.RustSearchCallbacks

open RustAstAdapter RustSearchMachine
open RustSearchResourceEnvelope (Budget Reservation ActualCall arenaResources reserve)
open RustNfaBackend (BackendReport SoundReport analyzePair relationLanguage)
open CegarLoop (Relation Holds Answer BadWord)
open RustSourceKey (State)
open RustNfaCompile (SourceAdmissible BuildEnvelope)
open RustQuickSortRecursiveResourceEnvelope (CapacityEnvelope)

structure SearchBudget where
  stateCap : Nat
  deadline : Nat
  storage : Budget
  clock : RustSearchExpand.ObservationSupply

inductive Reply where
  | budgetRefused
  | markerRefused
  | internalFailure
  | observed (report : BackendReport)

def relationKind : Relation → ProductQuery
  | .included => .inclusion
  | .equivalent => .equivalence

def checkBudget (limit : Nat) (left right : Expr) (budget : SearchBudget) : Bool :=
  let reservation := reserve limit budget.stateCap left right
  let _ : Decidable (budget.storage.admits reservation) := by
    unfold Budget.admits
    infer_instance
  decide (0 < budget.stateCap ∧ budget.storage.admits reservation)

theorem budget_gate (limit : Nat) (left right : Expr) (budget : SearchBudget) :
    checkBudget limit left right budget = true ↔
      0 < budget.stateCap ∧ budget.storage.admits (reserve limit budget.stateCap left right) := by
  simp [checkBudget]

def execute (relation : Relation) (limit : Nat) (left right first second : Expr)
    (budget : Option SearchBudget) : Reply :=
  match budget with
  | none => .budgetRefused
  | some budget =>
    if checkBudget limit left right budget then
      match analyzePair (relationKind relation) (arenaResources limit left right) first second
          budget.stateCap budget.deadline budget.clock with
      | none => .internalFailure
      | some report => .observed report
    else .budgetRefused

def concrete (relation : Relation) (limit : Nat) (left right : Expr) (budget : Option SearchBudget) : Reply :=
  execute relation limit left right left right budget

def abstract {n : Nat} (relation : Relation) (limit : Nat) (left right : Expr) (normalized : Expr × Expr)
    (targets : Fin n → Expr) (code : Fin n → Scalar) (allowMarkers : Bool) (state : State n)
    (budget : Option SearchBudget) : Reply :=
  if RustSourceLoop.mayAbstract code left right allowMarkers then
    execute relation limit left right
      (RustScalarAbstraction.materialize code targets state.active state.order normalized.1)
      (RustScalarAbstraction.materialize code targets state.active state.order normalized.2) budget
  else .markerRefused

def projectAnswer (report : BackendReport) : Answer Scalar :=
  match report.status, report.verdict, report.witness with
  | .decided, some true, none => .yes
  | .decided, some false, some text => .no (some (RustSearchWitness.decode text))
  | _, _, _ => .unknown

def asConcrete : Reply → Option (Answer Scalar)
  | .observed report => some (projectAnswer report)
  | _ => none

def asProbe : Reply → Option (BoundedSearch.Result Scalar)
  | .observed report =>
    some (match projectAnswer report with
      | .yes => .exhausted
      | .no (some word) => .found word
      | _ => .unknown)
  | _ => none

private theorem relation_language (relation : Relation) (left right : Set (List Scalar)) (word : List Scalar) :
    word ∈ relationLanguage (relationKind relation) left right ↔ BadWord relation left right word := by
  cases relation with
  | included => rfl
  | equivalent =>
    change (word ∈ left ∧ word ∉ right) ∨ (word ∈ right ∧ word ∉ left) ↔ ¬ (word ∈ left ↔ word ∈ right)
    by_cases a : word ∈ left <;> by_cases b : word ∈ right <;> simp [a, b]

private theorem absent_holds (relation : Relation) (left right : Set (List Scalar))
    (absent : relationLanguage (relationKind relation) left right = ∅) : Holds relation left right := by
  have exclusion (word : List Scalar) : ¬ BadWord relation left right word := by
    intro bad
    have inside := (relation_language relation left right word).mpr bad
    simp [absent] at inside
  cases relation with
  | included =>
    intro word member
    by_contra absent
    exact exclusion word ⟨member, absent⟩
  | equivalent =>
    apply Set.ext
    intro word
    exact not_not.mp (exclusion word)

private theorem project_contract (relation : Relation) (left right : Set (List Scalar)) (report : BackendReport)
    (sound : SoundReport (relationLanguage (relationKind relation) left right) false report) :
    (projectAnswer report).Sound relation left right ∧
      ∀ word, projectAnswer report = .no (some word) →
        ∀ other, BadWord relation left right other → RustSearchOrder.Shortlex word other := by
  cases status : report.status with
  | timeout | stateLimit => simp [projectAnswer, status, Answer.Sound]
  | decided =>
    simp only [SoundReport, status, Bool.not_false] at sound
    rcases sound with ⟨text, verdict, witness, bad, minimal, _⟩ | ⟨verdict, witness, absent⟩
    · have badWord := (relation_language relation left right _).mp bad
      simp only [projectAnswer, status, verdict, witness, Answer.Sound]
      refine ⟨⟨CegarLoop.badWord_not_holds relation left right _ badWord, ?_⟩, ?_⟩
      · intro word exactWord
        exact (Option.some.inj exactWord) ▸ badWord
      · intro word equality other badOther
        have same := Option.some.inj (Answer.no.inj equality)
        exact same ▸ minimal other ((relation_language relation left right other).mpr badOther)
    · simp [projectAnswer, status, verdict, witness, Answer.Sound, absent_holds relation left right absent]

structure Inputs (limit bytes heap : Nat) (left right : Expr) : Prop where
  elementWidth : 0 < bytes
  word : max (RustNfaCompile.stateCost limit left) (RustNfaCompile.stateCost limit right) ≤ limit
  leftSource : SourceAdmissible limit left
  rightSource : SourceAdmissible limit right
  leftSort : CapacityEnvelope heap left
  rightSort : CapacityEnvelope heap right

structure Normalized (bytes heap : Nat) (left right : Expr) (pair : Expr × Expr) : Prop where
  leftRun : RustOwnedNormalize.normalize bytes heap left = some pair.1
  rightRun : RustOwnedNormalize.normalize bytes heap right = some pair.2

private theorem concrete_ready (limit bytes heap : Nat) (left right : Expr)
    (inputs : Inputs limit bytes heap left right) :
    BuildEnvelope (arenaResources limit left right) [] left ∧
      BuildEnvelope (arenaResources limit left right) [] right := by
  obtain ⟨a, _⟩ := RustSearchResourceEnvelope.all_construction_calls_admitted limit bytes heap left right left
    (left.normalize RustDebugFullOrder.le) (.inl rfl) inputs.word inputs.elementWidth inputs.leftSort
    (RustOwnedNormalize.normalize_admitted bytes heap left inputs.elementWidth inputs.leftSort) inputs.leftSource
  obtain ⟨b, _⟩ := RustSearchResourceEnvelope.all_construction_calls_admitted limit bytes heap left right right
    (right.normalize RustDebugFullOrder.le) (.inr rfl) inputs.word inputs.elementWidth inputs.rightSort
    (RustOwnedNormalize.normalize_admitted bytes heap right inputs.elementWidth inputs.rightSort) inputs.rightSource
  exact ⟨a.2, b.2⟩

private theorem execute_sound (relation : Relation) (limit : Nat) (left right first second : Expr)
    (budget : Option SearchBudget) (report : BackendReport)
    (firstOK : SourceAdmissible limit first) (secondOK : SourceAdmissible limit second)
    (firstSpace : BuildEnvelope (arenaResources limit left right) [] first)
    (secondSpace : BuildEnvelope (arenaResources limit left right) [] second)
    (observed : execute relation limit left right first second budget = .observed report) :
    SoundReport (relationLanguage (relationKind relation) first.denote second.denote) false report := by
  cases budget with
  | none => simp [execute] at observed
  | some spec =>
    by_cases checked : checkBudget limit left right spec = true
    · have gate := (budget_gate limit left right spec).mp checked
      obtain ⟨actual, computed, sound⟩ := RustNfaBackend.analyzePair_admitted (relationKind relation)
        (arenaResources limit left right) first second spec.stateCap spec.deadline spec.clock
        gate.1 firstOK firstSpace secondOK secondSpace
      simp [execute, checked, computed] at observed
      cases observed
      cases relation <;> exact sound
    · simp [execute, Bool.eq_false_iff.mpr checked] at observed

theorem concrete_callback_sound (relation : Relation) (limit bytes heap : Nat) (left right : Expr)
    (inputs : Inputs limit bytes heap left right) (budget : Option SearchBudget) (answer : Answer Scalar)
    (observed : asConcrete (concrete relation limit left right budget) = some answer) :
    answer.Sound relation left.denote right.denote := by
  cases result : concrete relation limit left right budget with
  | budgetRefused | markerRefused | internalFailure => simp [asConcrete, result] at observed
  | observed report =>
    have equal : projectAnswer report = answer := by simpa [asConcrete, result] using observed
    obtain ⟨first, second⟩ := concrete_ready limit bytes heap left right inputs
    have sound := execute_sound relation limit left right left right budget report inputs.leftSource
      inputs.rightSource first second result
    exact equal ▸ (project_contract relation left.denote right.denote report sound).1

theorem concrete_found_minimum (relation : Relation) (limit bytes heap : Nat) (left right : Expr)
    (inputs : Inputs limit bytes heap left right) (budget : Option SearchBudget) (word : List Scalar)
    (observed : asConcrete (concrete relation limit left right budget) = some (.no (some word))) :
    ∀ other, BadWord relation left.denote right.denote other → RustSearchOrder.Shortlex word other := by
  cases result : concrete relation limit left right budget with
  | budgetRefused | markerRefused | internalFailure => simp [asConcrete, result] at observed
  | observed report =>
    have exactWord : projectAnswer report = .no (some word) := by simpa [asConcrete, result] using observed
    obtain ⟨first, second⟩ := concrete_ready limit bytes heap left right inputs
    have sound := execute_sound relation limit left right left right budget report inputs.leftSource
      inputs.rightSource first second result
    exact (project_contract relation left.denote right.denote report sound).2 word exactWord

theorem abstract_exhausted_implies_holds {n : Nat} (relation : Relation) (limit bytes heap : Nat)
    (left right : Expr) (input : Inputs limit bytes heap left right) (normalized : Expr × Expr)
    (cache : Normalized bytes heap left right normalized) (targets : Fin n → Expr) (code : Fin n → Scalar)
    (injective : Function.Injective code) (allowMarkers : Bool) (live : State n) (budget : Option SearchBudget)
    (observed : asProbe (abstract relation limit left right normalized targets code allowMarkers live budget) =
      some .exhausted) : Holds relation left.denote right.denote := by
  unfold abstract at observed
  by_cases admitted : RustSourceLoop.mayAbstract code left right allowMarkers = true
  · simp only [admitted, ite_true] at observed
    let lookup := RustSourceKey.lookup targets live.active live.order
    let first := RustScalarAbstraction.materialize code targets live.active live.order normalized.1
    let second := RustScalarAbstraction.materialize code targets live.active live.order normalized.2
    change asProbe (execute relation limit left right first second budget) = some .exhausted at observed
    obtain ⟨_, _, firstReady⟩ := RustSearchResourceEnvelope.all_construction_calls_admitted limit bytes heap left right
      left normalized.1 (.inl rfl) input.word input.elementWidth input.leftSort cache.leftRun input.leftSource
    obtain ⟨_, _, secondReady⟩ := RustSearchResourceEnvelope.all_construction_calls_admitted limit bytes heap left right
      right normalized.2 (.inr rfl) input.word input.elementWidth input.rightSort cache.rightRun input.rightSource
    cases result : execute relation limit left right first second budget with
    | budgetRefused | markerRefused | internalFailure => simp [asProbe, result] at observed
    | observed report =>
      have yes : projectAnswer report = .yes := by
        rw [result] at observed
        cases decision : projectAnswer report with
        | yes => rfl
        | unknown => simp [asProbe, decision] at observed
        | no witness => cases witness <;> simp [asProbe, decision] at observed
      have sound := execute_sound relation limit left right first second budget report
        (firstReady code lookup).1 (secondReady code lookup).1
        (firstReady code lookup).2 (secondReady code lookup).2 result
      have related := (project_contract relation first.denote second.denote report sound).1
      rw [yes] at related
      have original := RustSourceLoop.mayAbstract_guards code left right allowMarkers admitted
      have leftNorm := Option.some.inj ((RustOwnedNormalize.normalize_admitted bytes heap left input.elementWidth
        input.leftSort).symm.trans cache.leftRun)
      have rightNorm := Option.some.inj ((RustOwnedNormalize.normalize_admitted bytes heap right input.elementWidth
        input.rightSort).symm.trans cache.rightRun)
      change Holds relation first.denote second.denote at related
      dsimp only [first, second] at related
      rw [RustScalarAbstraction.abstractExpr_denote, RustScalarAbstraction.abstractExpr_denote,
        ← leftNorm, ← rightNorm] at related
      cases relation with
      | included =>
        exact RustSourceIntegration.keyed_normalized_scalar_included targets live.active live.order
          code injective RustDebugFullOrder.le left right original.1 original.2 related
      | equivalent =>
        exact RustSourceIntegration.keyed_normalized_scalar_equivalent targets live.active live.order
          code injective RustDebugFullOrder.le left right original.1 original.2 related
  · simp [Bool.eq_false_iff.mpr admitted, asProbe] at observed

theorem callbacks_admitted (relation : Relation) (limit bytes heap : Nat) (left right first second : Expr)
    (inputs : Inputs limit bytes heap left right) (budget : SearchBudget)
    (admitted : checkBudget limit left right budget = true)
    (leftCall : ActualCall bytes heap left first) (rightCall : ActualCall bytes heap right second) :
    ∃ report, execute relation limit left right first second (some budget) = .observed report := by
  have fit := (budget_gate limit left right budget).mp admitted
  obtain ⟨a, b, ca, cb, report, ran, _⟩ := RustSearchResourceEnvelope.all_calls_admitted limit budget.stateCap
    budget.deadline bytes heap left right first second (relationKind relation) budget.storage budget.clock fit.1
    inputs.elementWidth inputs.word fit.2 inputs.leftSource inputs.rightSource inputs.leftSort inputs.rightSort
    leftCall rightCall
  refine ⟨RustNfaBackend.project (a.side, b.side) report, ?_⟩
  simp [execute, admitted, analyzePair, ca, cb, ran]

namespace Controls

theorem unavailable_budget_refuses (relation : Relation) (limit : Nat) (left right : Expr) :
    concrete relation limit left right none = .budgetRefused := rfl

theorem zero_cap_refuses (relation : Relation) (limit : Nat) (left right : Expr)
    (deadline : Nat) (storage : Budget) (clock : RustSearchExpand.ObservationSupply) :
    concrete relation limit left right (some ⟨0, deadline, storage, clock⟩) = .budgetRefused := by
  simp [concrete, execute, checkBudget]

theorem timeout_is_unknown (nodes transitions : Nat) :
    asProbe (.observed ⟨.timeout, none, none, none, nodes, transitions⟩) = some .unknown := rfl

theorem cap_exit_is_unknown (nodes transitions : Nat) :
    asProbe (.observed ⟨.stateLimit, none, none, none, nodes, transitions⟩) = some .unknown := rfl

theorem found_probe_is_only_a_hint (text : String) (nodes transitions : Nat) :
    asProbe (.observed ⟨.decided, some false, some text, some .leftOnly, nodes, transitions⟩) =
      some (.found (RustSearchWitness.decode text)) := rfl

theorem marker_refused_from_original {n : Nat} (relation : Relation) (word : Nat) (left right : Expr)
    (cached : Expr × Expr) (targets : Fin n → Expr) (code : Fin n → Scalar) (state : State n)
    (budget : Option SearchBudget) (collision : ¬ RustSourceAbstraction.SourceFresh code left) :
    abstract relation word left right cached targets code true state budget = .markerRefused := by
  have blocked : RustSourceLoop.fresh code left = false :=
    Bool.eq_false_iff.mpr (fun judge => collision ((RustSourceLoop.fresh_iff code left).mp judge))
  simp [abstract, RustSourceLoop.mayAbstract, blocked]

end Controls

end RegexRel.RustSearchCallbacks
