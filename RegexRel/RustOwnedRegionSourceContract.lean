module

public import RegexRel.RustSearchRegionComplete
public import RegexRel.RustOwnedAutomataSourceContract

@[expose] public section

namespace RegexRel.RustOwnedRegionSourceContract

open RustAstAdapter RustSearchMachine RustSearchRegion
open RustOwnedSearchSource (Options checkedSourceRun)
open RustSearchCallbacks (Inputs SearchBudget Normalized relationKind)
open RustSearchResourceEnvelope (ActualCall arenaResources reserve)
open CegarLoop (Relation Holds Answer fallback)
open RustNfaCompile (SourceAdmissible)
open RustNfaArena (NfaWF checkNfa_iff)
open RustOwnedAutomataSourceContract (booleanAnswer)

structure OriginalRegion (relation : Relation) where
  first : RustNfaBackend.Compiled
  second : RustNfaBackend.Compiled
  keys : List (Key (.product (relationKind relation) first.nfa second.nfa))

structure Fits {relation : Relation} (options : Options) (left right : Expr)
    (region : OriginalRegion relation) : Prop where
  input : Inputs options.word options.elementBytes options.sortHeap left right
  firstCompiled : RustNfaBackend.compile (arenaResources options.word left right) left = some region.first
  secondCompiled : RustNfaBackend.compile (arenaResources options.word left right) right = some region.second
  cover : checkCover (query := .product (relationKind relation) region.first.nfa region.second.nfa)
    (region.first.side, region.second.side) region.keys = true
  visited : region.keys.length + 1 ≤ options.word
  polls : (reserve options.word region.keys.length left right).clockObservations ≤ options.word

/-- Every callback gets the same nonexpiring observation plan. Its
original concrete invocation is covered. Abstract invocations can exhaust
their small cap and return unknown before that fallback. -/
def completeBudget {relation : Relation} (word : Nat) (left right : Expr)
    (region : OriginalRegion relation) : SearchBudget :=
  let cap := region.keys.length
  let allocation := reserve word cap left right
  ⟨cap, 1, ⟨word, allocation.closureSlots, allocation.representativeSlots, allocation.queueEntries,
    allocation.storedStateSlots, allocation.witnessScalars, allocation.clockObservations⟩, fun _ => 0⟩

def completeOptions {relation : Relation} (options : Options) (left right : Expr)
    (region : OriginalRegion relation) : Options :=
  {options with budgets := fun _ => some (completeBudget options.word left right region)}

theorem complete_budget_checked {relation : Relation} (options : Options) (left right : Expr)
    (region : OriginalRegion relation) (space : Fits options left right region) :
    RustSearchCallbacks.checkBudget options.word left right (completeBudget options.word left right region) = true := by
  apply (RustSearchCallbacks.budget_gate _ _ _ _).mpr
  have nonempty := List.length_pos_of_mem ((checkCover_iff _ _).mp space.cover).deadMember
  refine ⟨nonempty, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, ?_, le_rfl⟩
  have larger := Nat.mul_le_mul_left region.keys.length (Nat.le_succ (reserve options.word region.keys.length left right).representativeSlots)
  exact larger.trans space.polls

private theorem compiled_footprint (word cap : Nat) (left right source : Expr)
    (compiled : RustNfaBackend.Compiled)
    (ran : RustNfaBackend.compile (arenaResources word left right) source = some compiled)
    (labels : RustNfaLabelBudget.Covers (reserve word cap left right).labelWidth source) :
    NfaWF (arenaResources word left right) compiled.nfa ∧
      RustNfaLabelBudget.Fits (reserve word cap left right).labelWidth compiled.nfa.states := by
  unfold RustNfaBackend.compile at ran
  obtain ⟨graph, built, result⟩ := Option.bind_eq_some_iff.mp ran
  split at result
  next okay =>
    cases result
    exact ⟨(checkNfa_iff _ _).mp okay, RustNfaLabelBudget.from_expr_labels _ labels built⟩
  next _ => contradiction

private theorem qualifies_original (word cap : Nat) (left right source : Expr)
    (chosen : source = left ∨ source = right) (valid : SourceAdmissible word source) :
    RustNfaLabelBudget.Covers (reserve word cap left right).labelWidth source := by
  obtain ⟨floor, fits⟩ := RustSearchResourceEnvelope.fits_label_budget source
    (RustSearchResourceEnvelope.input_fits word source valid) (RustSearchResourceEnvelope.label_floor source)
  have bound : RustSearchResourceEnvelope.maxLabelWidth source ≤ (reserve word cap left right).labelWidth := by
    rcases chosen with rfl | rfl
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _
  exact ⟨floor.trans bound, fun label span member => (fits label span member).trans bound⟩

theorem complete_concrete_definitive (relation : Relation) (left right : Expr) (options : Options)
    (region : OriginalRegion relation) (space : Fits options left right region) :
    ∀ index, (fallback (RustOwnedSearchSource.concrete relation left right
      (completeOptions options left right region)) index).answer.verdict ≠ .unknown := by
  intro index
  let spec := completeBudget options.word left right region
  let a := region.first
  let b := region.second
  let kind := relationKind relation
  let resources := arenaResources options.word left right
  let query := Query.product kind a.nfa b.nfa
  let profile : Profile query := (a.side, b.side)
  have checked : RustSearchCallbacks.checkBudget options.word left right spec = true :=
    complete_budget_checked options left right region space
  obtain ⟨wfA, labelA⟩ := compiled_footprint options.word spec.stateCap left right left a space.firstCompiled
    (qualifies_original _ _ _ _ _ (.inl rfl) space.input.leftSource)
  obtain ⟨wfB, labelB⟩ := compiled_footprint options.word spec.stateCap left right right b space.secondCompiled
    (qualifies_original _ _ _ _ _ (.inr rfl) space.input.rightSource)
  have branches := RustSearchResourceEnvelope.pair_reserve options.word spec.stateCap left right
    kind a.nfa b.nfa wfA wfB labelA labelB
  have pollFit : spec.stateCap * (RustSearchResources.fanout query + 1) ≤ options.word :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right branches 1)).trans space.polls
  have workFit := (Nat.mul_le_mul_left spec.stateCap (Nat.le_succ (RustSearchResources.fanout query))).trans pollFit
  obtain ⟨result, ran, definitive⟩ := RustSearchRegionComplete.run_complete_of_cover
    profile region.keys spec.stateCap spec.deadline options.word spec.clock space.cover le_rfl
    ⟨space.visited, workFit, pollFit⟩ (fun _ _ => by change 0 < 1; decide)
  let report := RustNfaBackend.project (query := query) profile result
  have executed : RustNfaBackend.analyzePair kind resources left right spec.stateCap spec.deadline spec.clock =
      some report := by
    have first : RustNfaBackend.compile resources left = some a := space.firstCompiled
    have second : RustNfaBackend.compile resources right = some b := space.secondCompiled
    simp only [RustNfaBackend.analyzePair, first, second, bind, pure, Option.bind_some]
    change (RustSearchDriver.run (query := query) profile spec.stateCap spec.deadline spec.clock).bind
      (fun r => some (RustNfaBackend.project profile r)) = some report
    simp only [ran, Option.bind_some, report]
  have projected : (RustSearchCallbacks.projectAnswer report).verdict ≠ .unknown := by
    have guard := definitive
    cases why : result.reason with
    | found word =>
      cases relation <;>
        simp [report, RustNfaBackend.project, why, RustNfaBackend.foundVerdict, RustSearchCallbacks.projectAnswer,
          query, kind, relationKind, Answer.verdict]
    | exhausted =>
      cases relation <;>
        simp [report, RustNfaBackend.project, why, RustNfaBackend.foundVerdict, RustSearchCallbacks.projectAnswer,
          query, kind, relationKind, Answer.verdict]
    | timeoutHead _ | timeoutExpansion _ _ | stateLimit _ _ =>
      simp [RustSearchResources.Definitive, why] at guard
  have callback : RustOwnedSearchSource.concrete relation left right (completeOptions options left right region) index =
      some (RustSearchCallbacks.projectAnswer report) := by
    change RustSearchCallbacks.asConcrete (RustSearchCallbacks.concrete relation options.word
      left right (some spec)) = _
    simp [RustSearchCallbacks.concrete, RustSearchCallbacks.execute, RustSearchCallbacks.asConcrete,
      checked, executed, kind, resources]
  simpa [fallback, callback] using projected

private theorem complete_map_definitive (relation : Relation) (left right : Expr) (options : Options)
    (region : OriginalRegion relation) (space : Fits options left right region) (normalized : Expr × Expr)
    (cache : Normalized options.elementBytes options.sortHeap left right normalized)
    (map : RustSourceConstruction.InitialMap) :
    let active := completeOptions options left right region
    (RustOwnedSearchSource.runWithMap relation left right normalized map active).report.answer.verdict ≠ .unknown := by
  dsimp only
  unfold RustOwnedSearchSource.runWithMap
  split
  next guard =>
    have everyProbe : ∀ state index,
        ∃ result, RustOwnedSearchSource.probe relation left right normalized map
          (completeOptions options left right region) state index = some result := by
      intro state index
      let lookup := RustSourceKey.lookup map.target state.active state.order
      let first := RustScalarAbstraction.materialize map.code map.target state.active state.order normalized.1
      let second := RustScalarAbstraction.materialize map.code map.target state.active state.order normalized.2
      let budget := completeBudget options.word left right region
      obtain ⟨report, ran⟩ := RustSearchCallbacks.callbacks_admitted relation options.word options.elementBytes
        options.sortHeap left right first second space.input budget (complete_budget_checked options left right region space)
        (.abstract normalized.1 map.code lookup cache.leftRun) (.abstract normalized.2 map.code lookup cache.rightRun)
      have markerGuard : RustSourceLoop.mayAbstract map.code left right options.allowMarkers = true := guard
      have observed : RustSearchCallbacks.asProbe
        (RustSearchCallbacks.abstract relation options.word left right normalized map.target map.code options.allowMarkers
          state (some budget)) = RustSearchCallbacks.asProbe (.observed report) := by
        unfold RustSearchCallbacks.abstract
        rw [ite_eq_left markerGuard]
        exact congrArg RustSearchCallbacks.asProbe ran
      rw [show RustOwnedSearchSource.probe relation left right normalized map
        (completeOptions options left right region) state index = _ from observed]
      exact ⟨_, rfl⟩
    exact RustSourceLoop.loop_definitive map.code _ _ everyProbe
      (complete_concrete_definitive relation left right options region space) _ _ _
  next _ =>
    exact complete_concrete_definitive relation left right options region space 0

def completeDecision (relation : Relation) (left right : Expr) (options : Options) (region : OriginalRegion relation) : Option Bool := do
  let report ← checkedSourceRun relation left right (completeOptions options left right region)
  booleanAnswer report.answer

theorem complete_admitted (relation : Relation) (left right : Expr) (options : Options)
    (region : OriginalRegion relation) (space : Fits options left right region) :
    ∃ report, checkedSourceRun relation left right (completeOptions options left right region) = some report ∧
      RustOwnedSearchSource.Contract relation left right (completeOptions options left right region) report ∧
      report.answer.verdict ≠ .unknown := by
  let active := completeOptions options left right region
  obtain ⟨report, ran, contracts⟩ := RustOwnedSearchSource.admitted_bounded_contract relation left right active space.input
  refine ⟨report, ran, contracts, ?_⟩
  let normalized := (left.normalize RustDebugFullOrder.le, right.normalize RustDebugFullOrder.le)
  let map := RustOwnedSourceContract.prepare options.scoreCap normalized options.requested
  change (RustOwnedSourceContract.normalizePair options.elementBytes options.sortHeap left right).bind _ =
    some report at ran
  rw [RustOwnedSourceContract.normalizePair_exact _ _ _ _ space.input.elementWidth
    space.input.leftSort space.input.rightSort] at ran
  change some (RustOwnedSearchSource.runWithMap relation left right normalized map active).report = some report at ran
  rw [← Option.some.inj ran]
  exact complete_map_definitive relation left right options region space normalized
    ⟨RustOwnedNormalize.normalize_admitted _ _ _ space.input.elementWidth space.input.leftSort,
     RustOwnedNormalize.normalize_admitted _ _ _ space.input.elementWidth space.input.rightSort⟩ map

theorem admitted_complete_correct (relation : Relation) (left right : Expr) (options : Options)
    (region : OriginalRegion relation) (space : Fits options left right region) :
    (∃ answer, completeDecision relation left right options region = some answer) ∧
    (completeDecision relation left right options region = some true ↔ Holds relation left.denote right.denote) ∧
    (completeDecision relation left right options region = some false ↔ ¬ Holds relation left.denote right.denote) := by
  obtain ⟨report, ran, contracts, definite⟩ := complete_admitted relation left right options region space
  unfold completeDecision
  simp only [ran, bind, Option.bind_some]
  have sound := contracts.1
  cases answer : report.answer with
  | yes =>
    have holds : Holds relation left.denote right.denote := by simpa [answer, Answer.Sound] using sound
    simp [booleanAnswer, holds]
  | no witness =>
    have impossible : ¬ Holds relation left.denote right.denote := by
      rw [answer] at sound
      exact sound.1
    simp [booleanAnswer, impossible]
  | unknown => exact (definite (by simp [answer, Answer.verdict])).elim

theorem bounded_definitive_agreement (relation : Relation) (left right : Expr) (options : Options)
    (region : OriginalRegion relation) (space : Fits options left right region) (report : CegarLoop.Report Scalar)
    (obs : checkedSourceRun relation left right options = some report)
    (definite : report.answer.verdict ≠ .unknown) :
    completeDecision relation left right options region = booleanAnswer report.answer := by
  obtain ⟨result, ran, contract⟩ := RustOwnedSearchSource.admitted_bounded_contract relation left right options space.input
  have equal := Option.some.inj (ran.symm.trans obs)
  subst result
  have complete := admitted_complete_correct relation left right options region space
  have sound := contract.1
  cases answer : report.answer with
  | yes => exact complete.2.1.mpr (by simpa [answer, Answer.Sound] using sound)
  | no witness =>
    rw [answer] at sound
    exact complete.2.2.mpr sound.1
  | unknown => exact (definite (by simp [answer, Answer.verdict])).elim

theorem complete_correct_of_original_cover (relation : Relation) (left right : Expr) (options : Options)
    (region : OriginalRegion relation) (space : Fits options left right region) :
    (∃ report, checkedSourceRun relation left right options = some report ∧
      RustOwnedSearchSource.Contract relation left right options report) ∧
    (∃ answer, completeDecision relation left right options region = some answer) ∧
    (completeDecision relation left right options region = some true ↔ Holds relation left.denote right.denote) ∧
    (completeDecision relation left right options region = some false ↔ ¬ Holds relation left.denote right.denote) :=
  ⟨RustOwnedSearchSource.admitted_bounded_contract relation left right options space.input,
    admitted_complete_correct relation left right options region space⟩

end RegexRel.RustOwnedRegionSourceContract
