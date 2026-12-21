module

public import RegexRel.SourceRelation.Checked.Consequences
public import RegexRel.RelationModel.Admission
public import RegexRel.SourceRelation.Decision

@[expose] public section
namespace RegexRel.SourceRelation.Resource

open RustSearchMachine (Query)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (wordMax)
open RustSearchResources (fanout globalIntervals)
open RustNfaArena (Nfa Resources)
open RegexAbsenceCertificate (Prepared prepare)
open RustNfaOutgoing (labels intervals)

/-- Each addition is bounded by the remaining budget before it is performed. -/
def sumWithin : Nat → List Nat → Option Nat
  | _, [] => some 0
  | budget, size :: rest =>
    if size ≤ budget then
      (sumWithin (budget - size) rest).map (size + ·)
    else none

theorem sum_within_exact (budget : Nat) (sizes : List Nat) (total : Nat) :
    sumWithin budget sizes = some total ↔ total = sizes.sum ∧ total ≤ budget := by
  induction sizes generalizing budget total with
  | nil => simp [sumWithin]; omega
  | cons size rest ih =>
    by_cases fits : size ≤ budget
    · constructor
      · intro ran
        simp only [sumWithin, fits, ↓reduceIte] at ran
        obtain ⟨tail, computed, rfl⟩ := Option.map_eq_some_iff.mp ran
        obtain ⟨rfl, bound⟩ := (ih _ _).mp computed
        exact ⟨rfl, by omega⟩
      · rintro ⟨rfl, bound⟩
        have ran := (ih (budget - size) rest.sum).mpr ⟨rfl, by simp only [List.sum_cons] at bound; omega⟩
        simp [sumWithin, fits, ran]
    · simp only [sumWithin, fits, ↓reduceIte, reduceCtorEq, List.sum_cons, false_iff]
      omega

def intervalSizes : Query → List Nat
  | .single nfa => (labels nfa.states).map (fun label => label.val.length)
  | .product _ left right => (labels left.states).map (fun label => label.val.length) ++
      (labels right.states).map (fun label => label.val.length)

theorem interval_sizes_exact (query : Query) : (intervalSizes query).sum = globalIntervals query := by
  cases query <;> simp [intervalSizes, globalIntervals, intervals, List.sum_append]

/-- A positive cap needs one additional representable visited slot for a
fresh key refused at capacity. -/
def reserveCheck (maxWord cap : Nat) : Bool := decide (0 < cap ∧ cap < maxWord)

theorem reserve_check_exact (maxWord cap : Nat) :
    reserveCheck maxWord cap = true ↔ 0 < cap ∧ cap + 1 ≤ maxWord := by
  simp [reserveCheck]; omega

/-- Account for the two boundary representatives and one head poll. Dividing
before multiplying keeps the check within the modeled word range. -/
def counterCheck (maxWord cap : Nat) (sizes : List Nat) : Bool :=
  reserveCheck maxWord cap && decide (3 ≤ maxWord) &&
    match sumWithin ((maxWord - 3) / 2) sizes with
    | none => false
    | some count => decide (cap ≤ maxWord / (2 + 2 * count + 1))

structure CounterWidths (maxWord cap contenders : Nat) : Prop where
  positive : 0 < cap
  stateSlots : cap ≤ maxWord
  visitedSlots : cap + 1 ≤ maxWord
  fanout : contenders ≤ maxWord
  fanoutAndHead : contenders + 1 ≤ maxWord
  transitions : cap * contenders ≤ maxWord
  observations : cap * (contenders + 1) ≤ maxWord
  nodeId : ∀ id < cap, id ≤ maxWord

theorem counter_check_sound (maxWord cap : Nat) (sizes : List Nat)
    (checked : counterCheck maxWord cap sizes = true) :
    CounterWidths maxWord cap (2 + 2 * sizes.sum) := by
  simp only [counterCheck, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨reserve, wide⟩, check⟩ := checked
  obtain ⟨positive, slots⟩ := (reserve_check_exact maxWord cap).mp reserve
  cases counted : sumWithin ((maxWord - 3) / 2) sizes with
  | none => simp [counted] at check
  | some count =>
    obtain ⟨rfl, fit⟩ := (sum_within_exact _ _ _).mp counted
    have divBound : cap ≤ maxWord / (2 + 2 * sizes.sum + 1) := by
      simpa [counted] using check
    have least : 0 < 2 + 2 * sizes.sum + 1 := by omega
    have polls := (Nat.le_div_iff_mul_le least).mp divBound
    have each : 2 + 2 * sizes.sum + 1 ≤ maxWord := by omega
    exact ⟨positive, by omega, slots, by omega, each,
      (Nat.mul_le_mul_left cap (Nat.le_succ _)).trans polls, polls, fun id within => by omega⟩

def graphLengths (maxWord : Nat) : Query → Prop
  | .single graph => graph.states.length ≤ maxWord
  | .product _ left right => left.states.length ≤ maxWord ∧ right.states.length ≤ maxWord

instance (maxWord : Nat) (query : Query) : Decidable (graphLengths maxWord query) := by
  cases query <;> unfold graphLengths <;> infer_instance

def prepareCheck (cap : Nat) (built : Prepared) : Bool :=
  decide (graphLengths wordMax built.query) &&
    counterCheck wordMax cap (intervalSizes built.query)

theorem prepare_check_width (cap : Nat) (built : Prepared)
    (checked : prepareCheck cap built = true) :
    graphLengths wordMax built.query ∧ CounterWidths wordMax cap (fanout built.query) := by
  simp only [prepareCheck, Bool.and_eq_true] at checked
  obtain ⟨graphs, counters⟩ := checked
  refine ⟨of_decide_eq_true graphs, ?_⟩
  simpa only [interval_sizes_exact, fanout] using counter_check_sound _ _ _ counters

theorem preflight_implies_transition_room (cap : Nat) (built : Prepared)
    (checked : prepareCheck cap built = true) :
    cap * fanout built.query ≤ wordMax :=
  (prepare_check_width cap built checked).2.transitions

theorem native_deadline_fits (cfg : NativeConfig) : cfg.deadline.toNat ≤ wordMax := by
  have bound := cfg.deadline.toNat_lt
  change cfg.deadline.toNat < 2 ^ 64 at bound
  unfold wordMax
  omega

/-- The configured millisecond limit splits into bounded duration fields. -/
theorem native_deadline_parts_fit (cfg : NativeConfig) :
    cfg.deadline.toNat / 1000 ≤ wordMax ∧ cfg.deadline.toNat % 1000 * 1_000_000 < 1_000_000_000 := by
  have nanos := Nat.mod_lt cfg.deadline.toNat (by decide : 0 < 1000)
  exact ⟨(Nat.div_le_self _ _).trans (native_deadline_fits cfg), by omega⟩

/-- Source graph IDs use the checked arena lengths. -/
theorem graph_entries_fit {nfa : Nfa} (profile : RustSearchMachine.Side nfa)
    (lengthFit : nfa.states.length ≤ wordMax) :
    nfa.start ≤ wordMax ∧ nfa.accept ≤ wordMax ∧
    (∀ row ∈ nfa.states, ∀ id ∈ row.epsilon, id ≤ wordMax) ∧
    (∀ row ∈ nfa.states, ∀ edge ∈ row.transitions, edge.target ≤ wordMax) := by
  have valid := profile.wellFormed
  exact ⟨valid.startValid.le.trans lengthFit, valid.acceptValid.le.trans lengthFit,
    fun row present id used => (valid.epsilonTargets row present id used).le.trans lengthFit,
    fun row present edge used => (valid.labeledTargets row present edge used).le.trans lengthFit⟩

theorem checked_worker_word_safe (cap deadline : Nat) (built : Prepared)
    {worker : Checked.Worker built.query} (refines : worker.Refines)
    (checked : prepareCheck cap built = true) (clock : RustSearchExpand.ObservationSupply)
    (report : RustSearchDriver.Report built.query)
    (ran : worker built.profile cap deadline clock = some report) :
    report.after.store.nodes.length ≤ wordMax ∧ report.after.store.visited.length ≤ wordMax ∧
      report.after.store.queue.length ≤ wordMax ∧ report.after.generated ≤ wordMax ∧
      report.after.observations ≤ wordMax := by
  have width := (prepare_check_width cap built checked).2
  rw [Checked.Worker.typed_exact refines built.profile cap deadline clock width.positive] at ran
  exact RustSearchResources.run_word_safe built.profile cap deadline wordMax clock
    width.positive width.visitedSlots width.transitions width.observations report ran

/-- This preflight checks one preparation result, with no search execution. -/
def preflight (cap : Nat) (resources : Resources) (request : RegexScalarCodec.QueryInput) : Bool :=
  (prepare resources request).any (prepareCheck cap)

theorem preflight_iff (cap : Nat) (resources : Resources) (request : RegexScalarCodec.QueryInput) :
    preflight cap resources request = true ↔
      ∃ built, prepare resources request = some built ∧ prepareCheck cap built = true := by
  unfold preflight
  cases prepare resources request <;> simp

theorem preflight_prepared (cap : Nat) {resources : Resources} {request : RegexScalarCodec.QueryInput}
    {built : Prepared} (checked : preflight cap resources request = true)
    (compiled : prepare resources request = some built) :
    prepareCheck cap built = true := by
  simpa [preflight, compiled] using checked

theorem prepare_check_implies_room (ctx : Canonical.Context) (built : Prepared)
    (checked : prepareCheck ctx.cfg.cap.toNat built = true) : Canonical.Room ctx built :=
  preflight_implies_transition_room ctx.cfg.cap.toNat built checked

/-- The width premise of `planned_pinned_process` follows for every successful
preparation of the admitted request. -/
theorem preflight_implies_room (ctx : Canonical.Context) (request : RegexScalarCodec.QueryInput)
    (checked : preflight ctx.cfg.cap.toNat ctx.first request = true) :
    ∀ built, prepare ctx.first request = some built → Canonical.Room ctx built :=
  fun built compiled =>
    prepare_check_implies_room ctx built (preflight_prepared ctx.cfg.cap.toNat checked compiled)

/-- When the supplied reserves are the planned allocation, successful
preflight also gives every operand's state-cost condition in the process theorem. -/
theorem preflight_planned_bounds (ctx : Canonical.Context) (request : RegexScalarCodec.QueryInput)
    (allocation : ctx.first = RelationModel.Admission.allocation ctx.cfg.policy.wordMax request)
    (checked : preflight ctx.cfg.cap.toNat ctx.first request = true) :
    (∀ operand ∈ request.operands,
      RustNfaCompile.stateCost ctx.cfg.policy.wordMax operand.ast ≤ ctx.cfg.policy.wordMax) ∧
    (∀ built, prepare ctx.first request = some built → Canonical.Room ctx built) := by
  obtain ⟨built, compiled, _⟩ := (preflight_iff _ _ _).mp checked
  rw [allocation] at compiled
  have requirements := (RelationModel.Admission.planned_iff _ _).mp ⟨built, compiled⟩
  exact ⟨fun operand present => (requirements operand present).2, preflight_implies_room ctx request checked⟩

namespace Controls

theorem last_visited_slot_fits :
    reserveCheck wordMax (wordMax - 1) = true := by decide +kernel

theorem visited_slot_rejects_one_more :
    reserveCheck wordMax wordMax = false := by decide +kernel

theorem unrepresentable_cap_rejected :
    reserveCheck wordMax (wordMax + 1) = false := by decide +kernel

theorem poll_budget_exact_boundary :
    (wordMax / 3) * 3 = wordMax ∧ counterCheck wordMax (wordMax / 3) [] = true := by decide +kernel

theorem poll_budget_one_more :
    counterCheck wordMax (wordMax / 3 + 1) [] = false := by decide +kernel

open RustSearchInit.Controls (noEdges side)

theorem rejected_counter_guard_can_still_fit :
    counterCheck wordMax wordMax (intervalSizes (.single noEdges)) = false ∧
    RelationModel.Fit (query := .single noEdges) side wordMax 1 (fun _ => 0) := by
  refine ⟨by decide +kernel, ?_⟩
  exact RelationModel.sufficient_fit (query := .single noEdges) side wordMax 1 (fun _ => 0) (by decide +kernel) (by simp)

end Controls
end RegexRel.SourceRelation.Resource
