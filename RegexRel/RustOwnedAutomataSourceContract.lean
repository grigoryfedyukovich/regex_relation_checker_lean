module

public import RegexRel.RustOwnedSearchSource

@[expose] public section

namespace RegexRel.RustOwnedAutomataSourceContract

open RustAstAdapter RustSearchMachine
open RustOwnedSearchSource (Options checkedSourceRun)
open RustSearchCallbacks (Inputs SearchBudget Normalized)
open RustSearchResourceEnvelope (ActualCall arenaResources reserve)
open CegarLoop (Relation Holds Answer fallback)
open RustNfaCompile (SourceAdmissible)
open RustNfaArena (NfaWF checkNfa_iff)

def stateCap (word : Nat) (left right : Expr) : Nat :=
  2 ^ (2 * (arenaResources word left right).stateSlots)

def completeBudget (word : Nat) (left right : Expr) : SearchBudget :=
  let cap := stateCap word left right
  let allocation := reserve word cap left right
  ⟨cap, 1, ⟨word, allocation.closureSlots, allocation.representativeSlots, allocation.queueEntries,
    allocation.storedStateSlots, allocation.witnessScalars, allocation.clockObservations⟩, fun _ => 0⟩

def completeOptions (options : Options) (left right : Expr) : Options :=
  {options with budgets := fun _ => some (completeBudget options.word left right)}

structure CompleteFits (options : Options) (left right : Expr) : Prop where
  input : Inputs options.word options.elementBytes options.sortHeap left right
  visited : stateCap options.word left right + 1 ≤ options.word
  transitions : (reserve options.word (stateCap options.word left right) left right).transitions ≤ options.word
  polls : (reserve options.word (stateCap options.word left right) left right).clockObservations ≤ options.word

theorem complete_budget_checked (options : Options) (left right : Expr)
    (space : CompleteFits options left right) :
    RustSearchCallbacks.checkBudget options.word left right (completeBudget options.word left right) = true := by
  apply (RustSearchCallbacks.budget_gate _ _ _ _).mpr
  refine ⟨Nat.pow_pos (by decide : 0 < 2), ?_⟩
  unfold RustSearchResourceEnvelope.Budget.admits completeBudget
  exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, space.transitions, le_rfl⟩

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
    (space : CompleteFits options left right) :
    ∀ index, (fallback (RustOwnedSearchSource.concrete relation left right
      (completeOptions options left right)) index).answer.verdict ≠ .unknown := by
  intro index
  let spec := completeBudget options.word left right
  let kind := RustSearchCallbacks.relationKind relation
  let resources := arenaResources options.word left right
  have checked : RustSearchCallbacks.checkBudget options.word left right spec = true :=
    complete_budget_checked options left right space
  have gate := (RustSearchCallbacks.budget_gate options.word left right spec).mp checked
  obtain ⟨a, b, builtA, builtB, _, _, _⟩ := RustSearchResourceEnvelope.all_calls_admitted options.word
    spec.stateCap spec.deadline options.elementBytes options.sortHeap left right left right kind spec.storage spec.clock
    gate.1 space.input.elementWidth space.input.word gate.2 space.input.leftSource space.input.rightSource
    space.input.leftSort space.input.rightSort .original .original
  obtain ⟨wfA, labelA⟩ := compiled_footprint options.word spec.stateCap left right left a builtA
    (qualifies_original _ _ _ _ _ (.inl rfl) space.input.leftSource)
  obtain ⟨wfB, labelB⟩ := compiled_footprint options.word spec.stateCap left right right b builtB
    (qualifies_original _ _ _ _ _ (.inr rfl) space.input.rightSource)
  let query := Query.product kind a.nfa b.nfa
  let profile : Profile query := (a.side, b.side)
  have count : stateCount query ≤ 2 * resources.stateSlots := by
    have fit := Nat.add_le_add wfA.toArenaWF.stateSlots wfB.toArenaWF.stateSlots
    simpa [query, stateCount, Nat.two_mul, resources] using fit
  have cap : RustSearchResources.keyBudget query ≤ spec.stateCap :=
    Nat.pow_le_pow_right (by decide : 0 < 2) count
  have fan := RustSearchResourceEnvelope.pair_reserve options.word spec.stateCap left right
    kind a.nfa b.nfa wfA wfB labelA labelB
  have fit := (Nat.mul_le_mul_left spec.stateCap fan).trans space.transitions
  obtain ⟨result, ran, definitive⟩ := RustSearchResources.run_complete_of_envelope (query := query)
    profile spec.stateCap spec.deadline options.word spec.clock cap fit (fun _ _ => by
      change 0 < 1
      decide)
  let report := RustNfaBackend.project (query := query) profile result
  have executed : RustNfaBackend.analyzePair kind resources left right spec.stateCap spec.deadline spec.clock =
      some report := by
    simp only [RustNfaBackend.analyzePair, resources, builtA, builtB, bind, pure, Option.bind_some]
    change (RustSearchDriver.run (query := query) profile spec.stateCap spec.deadline spec.clock).bind
      (fun r => some (RustNfaBackend.project profile r)) = some report
    simp only [ran, Option.bind_some, report]
  have projected : (RustSearchCallbacks.projectAnswer report).verdict ≠ .unknown := by
    have guard := definitive
    cases why : result.reason with
    | found word =>
      cases relation <;>
        simp [report, RustNfaBackend.project, why, RustNfaBackend.foundVerdict, RustSearchCallbacks.projectAnswer,
          query, kind, RustSearchCallbacks.relationKind, Answer.verdict]
    | exhausted =>
      cases relation <;>
        simp [report, RustNfaBackend.project, why, RustNfaBackend.foundVerdict, RustSearchCallbacks.projectAnswer,
          query, kind, RustSearchCallbacks.relationKind, Answer.verdict]
    | timeoutHead _ | timeoutExpansion _ _ | stateLimit _ _ =>
      simp [RustSearchResources.Definitive, why] at guard
  have callback : RustOwnedSearchSource.concrete relation left right (completeOptions options left right) index =
      some (RustSearchCallbacks.projectAnswer report) := by
    unfold RustOwnedSearchSource.concrete
    change RustSearchCallbacks.asConcrete (RustSearchCallbacks.concrete relation options.word
      left right (some spec)) = _
    simp [RustSearchCallbacks.concrete, RustSearchCallbacks.execute, RustSearchCallbacks.asConcrete,
      checked, executed, kind, resources]
  simpa [fallback, callback] using projected

private theorem complete_map_definitive (relation : Relation) (left right : Expr) (options : Options)
    (space : CompleteFits options left right) (normalized : Expr × Expr)
    (cache : Normalized options.elementBytes options.sortHeap left right normalized)
    (map : RustSourceConstruction.InitialMap) :
    let active := completeOptions options left right
    (RustOwnedSearchSource.runWithMap relation left right normalized map active).report.answer.verdict ≠ .unknown := by
  dsimp only
  unfold RustOwnedSearchSource.runWithMap
  split
  next guard =>
    have everyProbe : ∀ state index,
        ∃ result, RustOwnedSearchSource.probe relation left right normalized map
          (completeOptions options left right) state index = some result := by
      intro state index
      let lookup := RustSourceKey.lookup map.target state.active state.order
      let first := RustScalarAbstraction.materialize map.code map.target state.active state.order normalized.1
      let second := RustScalarAbstraction.materialize map.code map.target state.active state.order normalized.2
      let budget := completeBudget options.word left right
      obtain ⟨report, ran⟩ := RustSearchCallbacks.callbacks_admitted relation options.word options.elementBytes
        options.sortHeap left right first second space.input budget (complete_budget_checked options left right space)
        (.abstract normalized.1 map.code lookup cache.leftRun) (.abstract normalized.2 map.code lookup cache.rightRun)
      have markerGuard : RustSourceLoop.mayAbstract map.code left right options.allowMarkers = true := guard
      have observed : RustSearchCallbacks.asProbe
        (RustSearchCallbacks.abstract relation options.word left right normalized map.target map.code options.allowMarkers
          state (some budget)) = RustSearchCallbacks.asProbe (.observed report) := by
        unfold RustSearchCallbacks.abstract
        rw [ite_eq_left markerGuard]
        exact congrArg RustSearchCallbacks.asProbe ran
      rw [show RustOwnedSearchSource.probe relation left right normalized map
        (completeOptions options left right) state index = _ from observed]
      exact ⟨_, rfl⟩
    exact RustSourceLoop.loop_definitive map.code _ _ everyProbe
      (complete_concrete_definitive relation left right options space) _ _ _
  next _ =>
    exact complete_concrete_definitive relation left right options space 0

def booleanAnswer : Answer Scalar → Option Bool
  | .yes => some true
  | .no _ => some false
  | .unknown => none

def completeDecision (relation : Relation) (left right : Expr) (options : Options) : Option Bool := do
  let report ← checkedSourceRun relation left right (completeOptions options left right)
  booleanAnswer report.answer

theorem complete_admitted (relation : Relation) (left right : Expr) (options : Options)
    (space : CompleteFits options left right) :
    ∃ report, checkedSourceRun relation left right (completeOptions options left right) = some report ∧
      RustOwnedSearchSource.Contract relation left right (completeOptions options left right) report ∧
      report.answer.verdict ≠ .unknown := by
  let active := completeOptions options left right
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
  exact complete_map_definitive relation left right options space normalized
    ⟨RustOwnedNormalize.normalize_admitted _ _ _ space.input.elementWidth space.input.leftSort,
     RustOwnedNormalize.normalize_admitted _ _ _ space.input.elementWidth space.input.rightSort⟩ map

theorem admitted_complete_correct (relation : Relation) (left right : Expr) (options : Options)
    (space : CompleteFits options left right) :
    (∃ answer, completeDecision relation left right options = some answer) ∧
    (completeDecision relation left right options = some true ↔ Holds relation left.denote right.denote) ∧
    (completeDecision relation left right options = some false ↔ ¬ Holds relation left.denote right.denote) := by
  obtain ⟨report, ran, contracts, definite⟩ := complete_admitted relation left right options space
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
    (space : CompleteFits options left right) (report : CegarLoop.Report Scalar)
    (obs : checkedSourceRun relation left right options = some report)
    (definite : report.answer.verdict ≠ .unknown) :
    completeDecision relation left right options = booleanAnswer report.answer := by
  obtain ⟨result, ran, contract⟩ := RustOwnedSearchSource.admitted_bounded_contract relation left right options space.input
  have equal := Option.some.inj (ran.symm.trans obs)
  subst result
  have complete := admitted_complete_correct relation left right options space
  have sound := contract.1
  cases answer : report.answer with
  | yes => exact complete.2.1.mpr (by simpa [answer, Answer.Sound] using sound)
  | no witness =>
    rw [answer] at sound
    exact complete.2.2.mpr sound.1
  | unknown => exact (definite (by simp [answer, Answer.verdict])).elim

theorem closed_source_contract (relation : Relation) (left right : Expr) (options : Options)
    (space : CompleteFits options left right) :
    (∃ report, checkedSourceRun relation left right options = some report ∧
      RustOwnedSearchSource.Contract relation left right options report) ∧
    (∃ answer, completeDecision relation left right options = some answer) ∧
    (completeDecision relation left right options = some true ↔ Holds relation left.denote right.denote) ∧
    (completeDecision relation left right options = some false ↔ ¬ Holds relation left.denote right.denote) :=
  ⟨RustOwnedSearchSource.admitted_bounded_contract relation left right options space.input,
    admitted_complete_correct relation left right options space⟩

namespace Controls

def opts : Options := ⟨65536, 8, 128, 64, 0, false, 0, fun _ => none⟩

def span : Span := ⟨0, 1⟩
def letterA : Scalar := ⟨97, by decide⟩
def letterB : Scalar := ⟨98, by decide⟩
def literal (value : Scalar) : Expr := .literal value span

theorem small_complete (left right : Scalar) : CompleteFits opts (literal left) (literal right) := by
  have capacities (value : Scalar) : RustQuickSortRecursiveResourceEnvelope.CapacityEnvelope 128 (literal value) := by
    simp [RustQuickSortRecursiveResourceEnvelope.CapacityEnvelope, RustQuickSortRecursiveResourceEnvelope.maxAltWidth,
      RustQuickSortRecursiveResourceEnvelope.altWidth, RustSourceCandidates.subexprs, literal,
      RustDriftDriver.scaleBase, RustStableSmallSort.generalScratchLength, RustStableSmallSort.generalThreshold]
  have planCost (value : Scalar) : RustNfaCompile.stateCost 65536 (literal value) = 2 := by
    simp [RustNfaCompile.stateCost, RustNfaCompile.plan, literal]
  have admitted (value : Scalar) : SourceAdmissible opts.word (literal value) := by
    simp [SourceAdmissible, RustNfaCompile.plan, literal]
  have width (value : Scalar) : RustSearchResourceEnvelope.maxLabelWidth (literal value) = 1 := by
    simp [RustSearchResourceEnvelope.maxLabelWidth, RustSearchResourceEnvelope.labelWidth, literal,
      RustSourceCandidates.subexprs]
  refine ⟨⟨by decide, by simp [planCost, opts], admitted left, admitted right,
      capacities left, capacities right⟩, ?_, ?_, ?_⟩
  · simp [stateCap, arenaResources, planCost, opts]
  · simp [reserve, arenaResources, stateCap, planCost, width, opts]
  · simp [reserve, arenaResources, stateCap, planCost, width, opts]

theorem complete_when_no_candidates_and_equal :
    completeDecision .equivalent (literal letterA) (literal letterA) opts = some true :=
  (admitted_complete_correct .equivalent _ _ opts (small_complete _ _)).2.1.mpr rfl

private theorem literal_inclusion_implies_equal (left right : Scalar)
    (includes : Holds .included (literal left).denote (literal right).denote) : left = right := by
  change (literal left).denote ≤ (literal right).denote at includes
  have member : [left] ∈ (literal left).denote := by
    rw [literal, Expr.denote]
    change [left] = [left]
    rfl
  have other := includes member
  rw [literal, Expr.denote] at other
  change [left] = [right] at other
  exact (List.cons.inj other).1

theorem complete_when_literals_disagree :
    completeDecision .included (literal letterA) (literal letterB) opts = some false := by
  apply (admitted_complete_correct .included _ _ opts (small_complete _ _)).2.2.mpr
  intro includes
  exact (by decide : (97 : Nat) ≠ 98) (congrArg Subtype.val (literal_inclusion_implies_equal _ _ includes))

theorem complete_preserves_supplementary_witness :
    let marker := RustScalarAbstraction.Controls.markerA
    let left := literal marker
    let right := literal letterB
    ∃ report, checkedSourceRun .included left right (completeOptions opts left right) = some report ∧
      report.answer = .no (some [marker]) := by
  dsimp only
  let marker := RustScalarAbstraction.Controls.markerA
  obtain ⟨report, ran, contract, definite⟩ :=
    complete_admitted .included (literal marker) (literal letterB) opts (small_complete _ _)
  refine ⟨report, ran, ?_⟩
  cases answer : report.answer with
  | yes =>
    have holds := contract.1
    rw [answer] at holds
    exact ((by decide : (0x1F642 : Nat) ≠ 98)
      (congrArg Subtype.val (literal_inclusion_implies_equal _ _ holds))).elim
  | no witness =>
    obtain ⟨word, rfl, _⟩ := contract.2.1 witness answer
    have sound := contract.1
    rw [answer] at sound
    have bad := sound.2 word rfl
    change word ∈ (literal marker).denote ∧ word ∉ (literal letterB).denote at bad
    have member := bad.1
    rw [literal, Expr.denote] at member
    change word = [marker] at member
    rw [member]
  | unknown => exact (definite (by simp [answer, Answer.verdict])).elim

theorem bounded_unknown_next_to_complete :
    ∃ report, checkedSourceRun .included (literal letterA) (literal letterB) opts = some report ∧
      report.answer = .unknown ∧ completeDecision .included (literal letterA) (literal letterB) opts = some false := by
  let left := literal letterA
  let right := literal letterB
  have input := (small_complete letterA letterB).input
  unfold checkedSourceRun
  rw [RustOwnedSourceContract.normalizePair_exact _ _ _ _ input.elementWidth input.leftSort input.rightSort]
  refine ⟨_, rfl, ?_, complete_when_literals_disagree⟩
  exact RustOwnedSearchSource.Controls.no_initial_budget_blocks_probe_and_fallback .included left right _ _ opts rfl

end Controls

end RegexRel.RustOwnedAutomataSourceContract
