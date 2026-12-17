module

public import RegexRel.RustSearchCallbacks
public import RegexRel.RustOwnedSourceContract

@[expose] public section

namespace RegexRel.RustOwnedSearchSource

open RustAstAdapter
open CegarLoop (Relation Answer Report BadWord fallback)
open RustSearchCallbacks (SearchBudget Inputs Normalized asConcrete asProbe)
open RustSourceConstruction (InitialMap)

structure Options where
  word : Nat
  elementBytes : Nat
  sortHeap : Nat
  scoreCap : Nat
  requested : Nat
  allowMarkers : Bool
  maxRefinements : Nat
  budgets : Nat → Option SearchBudget

def concrete (relation : Relation) (left right : Expr) (options : Options) (index : Nat) :
    Option (Answer Scalar) :=
  asConcrete (RustSearchCallbacks.concrete relation options.word left right (options.budgets index))

def probe (relation : Relation) (left right : Expr) (normalized : Expr × Expr)
    (map : InitialMap) (options : Options) (state : RustSourceKey.State map.entries.length) (index : Nat) :
    Option (BoundedSearch.Result Scalar) :=
  asProbe (RustSearchCallbacks.abstract relation options.word left right normalized map.target map.code
    options.allowMarkers state (options.budgets index))

def runWithMap (relation : Relation) (left right : Expr) (normalized : Expr × Expr)
    (map : InitialMap) (options : Options) : RustSourceLoop.Outcome Scalar map.entries.length :=
  if RustSourceLoop.mayAbstract map.code left right options.allowMarkers then
    RustSourceLoop.loop map.code (probe relation left right normalized map options)
      (concrete relation left right options) options.maxRefinements map.state 0
  else RustSourceLoop.finish map.state (fallback (concrete relation left right options) 0)

def checkedSourceRun (relation : Relation) (left right : Expr) (options : Options) :
    Option (Report Scalar) := do
  let normalized ← RustOwnedSourceContract.normalizePair options.elementBytes options.sortHeap left right
  let map := RustOwnedSourceContract.prepare options.scoreCap normalized options.requested
  some (runWithMap relation left right normalized map options).report

theorem runBounded_admitted (relation : Relation) (left right : Expr) (options : Options)
    (input : Inputs options.word options.elementBytes options.sortHeap left right) :
    ∃ report, checkedSourceRun relation left right options = some report := by
  unfold checkedSourceRun
  rw [RustOwnedSourceContract.normalizePair_exact _ _ _ _
    input.elementWidth input.leftSort input.rightSort]
  exact ⟨_, rfl⟩

private theorem concrete_is_sound (relation : Relation) (left right : Expr) (options : Options)
    (input : Inputs options.word options.elementBytes options.sortHeap left right) :
    ∀ index answer, concrete relation left right options index = some answer →
      answer.Sound relation left.denote right.denote := by
  intro index answer observed
  exact RustSearchCallbacks.concrete_callback_sound relation options.word options.elementBytes options.sortHeap
    left right input (options.budgets index) answer observed

private theorem map_sound (relation : Relation) (left right : Expr) (normalized : Expr × Expr)
    (map : InitialMap) (options : Options)
    (input : Inputs options.word options.elementBytes options.sortHeap left right)
    (cache : Normalized options.elementBytes options.sortHeap left right normalized) :
    (runWithMap relation left right normalized map options).report.answer.Sound relation left.denote right.denote := by
  have sound := concrete_is_sound relation left right options input
  unfold runWithMap
  split
  · exact RustSourceLoop.loop_sound map.code relation left.denote right.denote
      (probe relation left right normalized map options) (concrete relation left right options)
      (fun state index accepted => RustSearchCallbacks.abstract_exhausted_implies_holds relation options.word
        options.elementBytes options.sortHeap left right input normalized cache map.target map.code
        map.code_injective options.allowMarkers state (options.budgets index) accepted)
      sound options.maxRefinements map.state 0
  · exact CegarLoop.fallback_sound relation left.denote right.denote _ sound 0

private theorem map_bounds (relation : Relation) (left right : Expr) (normalized : Expr × Expr)
    (map : InitialMap) (options : Options) (sized : map.entries.length ≤ options.requested) :
    let report := (runWithMap relation left right normalized map options).report
    report.abstractCalls ≤ options.maxRefinements + 1 ∧
      report.refinements ≤ min options.maxRefinements options.requested ∧ report.concreteCalls ≤ 1 := by
  unfold runWithMap
  split
  · obtain ⟨abstract, fuel, active, last⟩ := RustSourceLoop.loop_bounds map.code
      (probe relation left right normalized map options) (concrete relation left right options)
      options.maxRefinements map.state 0 map.consistent
    have total : map.state.active.card = map.entries.length := by
      simp [InitialMap.state, RustSourceKey.State.all]
    exact ⟨abstract, le_min fuel (active.trans (total.trans_le sized)), last⟩
  · cases found : concrete relation left right options 0 <;> simp [RustSourceLoop.finish, fallback, found]

private theorem concrete_source (relation : Relation) (left right : Expr) (normalized : Expr × Expr)
    (map : InitialMap) (options : Options) (witness : Option (List Scalar))
    (negative : (runWithMap relation left right normalized map options).report.answer = .no witness) :
    ∃ index, concrete relation left right options index = some (.no witness) := by
  unfold runWithMap at negative
  split at negative
  · exact RustSourceLoop.loop_negative_origin map.code (probe relation left right normalized map options)
      (concrete relation left right options) options.maxRefinements map.state 0 witness negative
  · cases found : concrete relation left right options 0 with
    | none => simp [RustSourceLoop.finish, fallback, found] at negative
    | some answer =>
      have equal : answer = .no witness := by simpa [RustSourceLoop.finish, fallback, found] using negative
      exact ⟨0, equal ▸ found⟩

private theorem concrete_reports_word (relation : Relation) (left right : Expr) (options : Options)
    (index : Nat) (witness : Option (List Scalar))
    (returned : concrete relation left right options index = some (.no witness)) :
    ∃ word, witness = some word := by
  unfold concrete at returned
  cases reply : RustSearchCallbacks.concrete relation options.word left right (options.budgets index) with
  | budgetRefused | markerRefused | internalFailure => simp [reply, asConcrete] at returned
  | observed report =>
    simp only [reply, asConcrete, Option.some.injEq, RustSearchCallbacks.projectAnswer] at returned
    split at returned
    · cases returned
    · exact ⟨_, (Answer.no.inj returned).symm⟩
    · cases returned

def Contract (relation : Relation) (left right : Expr) (options : Options) (report : Report Scalar) : Prop :=
  report.answer.Sound relation left.denote right.denote ∧
  (∀ witness, report.answer = .no witness →
    ∃ word, witness = some word ∧
      ∀ other, BadWord relation left.denote right.denote other → RustSearchOrder.Shortlex word other) ∧
  report.abstractCalls ≤ options.maxRefinements + 1 ∧
  report.refinements ≤ min options.maxRefinements options.requested ∧
  report.concreteCalls ≤ 1

theorem admitted_bounded_contract (relation : Relation) (left right : Expr) (options : Options)
    (input : Inputs options.word options.elementBytes options.sortHeap left right) :
    ∃ report, checkedSourceRun relation left right options = some report ∧ Contract relation left right options report := by
  let normalized := (left.normalize RustDebugFullOrder.le, right.normalize RustDebugFullOrder.le)
  let map := RustOwnedSourceContract.prepare options.scoreCap normalized options.requested
  have cache : Normalized options.elementBytes options.sortHeap left right normalized :=
    ⟨RustOwnedNormalize.normalize_admitted _ _ _ input.elementWidth input.leftSort,
     RustOwnedNormalize.normalize_admitted _ _ _ input.elementWidth input.rightSort⟩
  have size : map.entries.length ≤ options.requested :=
    RustSourceConstruction.build_length_le_requested _ _ _ _ _
  let report := (runWithMap relation left right normalized map options).report
  refine ⟨report, ?_, map_sound relation left right normalized map options input cache, ?_,
    map_bounds relation left right normalized map options size⟩
  · unfold checkedSourceRun
    rw [RustOwnedSourceContract.normalizePair_exact _ _ _ _
      input.elementWidth input.leftSort input.rightSort]
    rfl
  · intro witness negative
    obtain ⟨index, returned⟩ := concrete_source relation left right normalized map options witness negative
    obtain ⟨word, rfl⟩ := concrete_reports_word relation left right options index witness returned
    exact ⟨word, rfl, RustSearchCallbacks.concrete_found_minimum relation options.word options.elementBytes
      options.sortHeap left right input (options.budgets index) word returned⟩

namespace Controls

theorem probe_unavailable_budget (relation : Relation) (left right : Expr) (normalized : Expr × Expr)
    (map : InitialMap) (options : Options) (state : RustSourceKey.State map.entries.length) (index : Nat)
    (empty : options.budgets index = none) :
    probe relation left right normalized map options state index = none := by
  unfold probe RustSearchCallbacks.abstract
  split <;> simp [empty, RustSearchCallbacks.execute, asProbe]

theorem no_initial_budget_blocks_probe_and_fallback (relation : Relation) (left right : Expr)
    (normalized : Expr × Expr) (map : InitialMap) (options : Options) (missing : options.budgets 0 = none) :
    (runWithMap relation left right normalized map options).report.answer = .unknown := by
  unfold runWithMap
  split
  · cases options.maxRefinements <;>
      simp [RustSourceLoop.loop, probe_unavailable_budget relation left right normalized map options map.state 0 missing,
        RustSourceLoop.finish]
  · simp [RustSourceLoop.finish, fallback, concrete, RustSearchCallbacks.concrete,
      RustSearchCallbacks.execute, asConcrete, missing]

theorem freshness_refusal_runs_original_once (relation : Relation) (left right : Expr)
    (normalized : Expr × Expr) (map : InitialMap) (options : Options)
    (blocked : RustSourceLoop.mayAbstract map.code left right options.allowMarkers = false) :
    (runWithMap relation left right normalized map options).report = fallback (concrete relation left right options) 0 := by
  simp [runWithMap, blocked, RustSourceLoop.finish]

end Controls

end RegexRel.RustOwnedSearchSource
