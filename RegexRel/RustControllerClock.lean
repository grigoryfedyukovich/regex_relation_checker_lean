module

public import RegexRel.RustOwnedRegionSourceContract

@[expose] public section

namespace RegexRel.RustControllerClock

open RustAstAdapter (Expr)
open RustOwnedSearchSource (Options checkedSourceRun Contract)
open RustSearchCallbacks (SearchBudget Inputs)
open RustSearchMachine (Query Profile Key)

def nanosPerMillisecond : Nat := 1000000
def u64Modulus : Nat := 2 ^ 64

/-- `before` is sampled before rewriting/building NFAs, `ready` after both
NFAs are built, and `innerStart` when the forward engine starts its clock. -/
structure Dispatch where
  before : Nat
  ready : Nat
  innerStart : Nat
  observations : Nat → Nat

structure Schedule where
  queryStart : Nat
  entryCheck : Nat
  timeoutMs : Nat
  dispatch : Nat → Dispatch

def elapsedMs (origin sample : Nat) : Nat := (sample - origin) / nanosPerMillisecond

/-- The original source narrows the u128 millisecond value before comparing. -/
def pinnedRemaining (timeoutMs origin sample : Nat) : Option Nat :=
  CegarAgreement.remaining timeoutMs (elapsedMs origin sample % u64Modulus)

/-- Compare the wide elapsed duration first. A successful subtraction leaves
a positive result representable in the original timeout's u64 type. -/
def checkedRemaining (timeoutMs origin sample : Nat) : Option Nat :=
  CegarAgreement.remaining timeoutMs (elapsedMs origin sample)

theorem pinned_exact (timeoutMs origin sample : Nat)
    (fits : elapsedMs origin sample < u64Modulus) :
    pinnedRemaining timeoutMs origin sample = checkedRemaining timeoutMs origin sample := by
  simp [pinnedRemaining, checkedRemaining, Nat.mod_eq_of_lt fits]

theorem checked_conversion_fits (timeoutMs origin sample duration : Nat)
    (inputFits : timeoutMs < u64Modulus)
    (accepted : checkedRemaining timeoutMs origin sample = some duration) :
    0 < duration ∧ duration < u64Modulus := by
  obtain ⟨positive, value⟩ := CegarAgreement.remaining_some _ _ _ accepted
  exact ⟨positive, (value ▸ Nat.sub_le timeoutMs (elapsedMs origin sample)).trans_lt inputFits⟩

theorem expired_iff (timeoutMs origin sample : Nat) (ordered : origin ≤ sample) :
    checkedRemaining timeoutMs origin sample = none ↔ origin + timeoutMs * nanosPerMillisecond ≤ sample := by
  rw [checkedRemaining, CegarAgreement.remaining_none_iff, elapsedMs, Nat.le_div_iff_mul_le]
  · omega
  · decide

def budget (schedule : Schedule) (template : SearchBudget) (index : Nat) : Option SearchBudget := do
  let _ ← checkedRemaining schedule.timeoutMs schedule.queryStart schedule.entryCheck
  let timing := schedule.dispatch index
  let _ ← checkedRemaining schedule.timeoutMs schedule.queryStart timing.before
  let remaining ← checkedRemaining schedule.timeoutMs schedule.queryStart timing.ready
  pure ⟨template.stateCap, remaining * nanosPerMillisecond, template.storage,
    fun poll => timing.observations poll - timing.innerStart⟩

def clocked (options : Options) (schedule : Schedule) (template : SearchBudget) : Options :=
  {options with budgets := budget schedule template}

theorem budget_refuses (schedule : Schedule) (template : SearchBudget) (index : Nat) :
    budget schedule template index = none ↔
      checkedRemaining schedule.timeoutMs schedule.queryStart schedule.entryCheck = none ∨
      checkedRemaining schedule.timeoutMs schedule.queryStart (schedule.dispatch index).before = none ∨
      checkedRemaining schedule.timeoutMs schedule.queryStart (schedule.dispatch index).ready = none := by
  cases entry : checkedRemaining schedule.timeoutMs schedule.queryStart schedule.entryCheck <;>
    cases before : checkedRemaining schedule.timeoutMs schedule.queryStart (schedule.dispatch index).before <;>
    cases ready : checkedRemaining schedule.timeoutMs schedule.queryStart (schedule.dispatch index).ready <;>
    simp [budget, entry, before, ready]

theorem budget_keeps_cap (schedule : Schedule) (template call : SearchBudget) (index : Nat)
    (ran : budget schedule template index = some call) :
    call.stateCap = template.stateCap ∧ call.storage = template.storage := by
  unfold budget at ran
  obtain ⟨_, _, later⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, later⟩ := Option.bind_eq_some_iff.mp later
  obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp later
  cases same
  exact ⟨rfl, rfl⟩

structure Ordered (schedule : Schedule) (index : Nat) : Prop where
  entry : schedule.queryStart ≤ schedule.entryCheck
  before : schedule.entryCheck ≤ (schedule.dispatch index).before
  ready : (schedule.dispatch index).before ≤ (schedule.dispatch index).ready
  launched : (schedule.dispatch index).ready ≤ (schedule.dispatch index).innerStart
  observed : ∀ poll, (schedule.dispatch index).innerStart ≤ (schedule.dispatch index).observations poll

def globalDeadline (schedule : Schedule) : Nat :=
  schedule.queryStart + schedule.timeoutMs * nanosPerMillisecond

/-- Truncating milliseconds adds the fractional remainder at the sample.
The backend's later start adds the dispatch delay. -/
def slack (schedule : Schedule) (index : Nat) : Nat :=
  let timing := schedule.dispatch index
  (timing.ready - schedule.queryStart) % nanosPerMillisecond + (timing.innerStart - timing.ready)

theorem slack_bound (schedule : Schedule) (index : Nat) :
    slack schedule index < nanosPerMillisecond +
      ((schedule.dispatch index).innerStart - (schedule.dispatch index).ready) := by
  exact Nat.add_lt_add_right (Nat.mod_lt _ (by decide)) _

theorem local_poll_correspondence (schedule : Schedule) (template call : SearchBudget) (index : Nat)
    (order : Ordered schedule index) (ran : budget schedule template index = some call) (poll : Nat) :
    call.clock poll < call.deadline ↔
      (schedule.dispatch index).observations poll < globalDeadline schedule + slack schedule index := by
  unfold budget at ran
  obtain ⟨_, _, later⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, later⟩ := Option.bind_eq_some_iff.mp later
  obtain ⟨remaining, derived, same⟩ := Option.bind_eq_some_iff.mp later
  cases same
  obtain ⟨positive, value⟩ := CegarAgreement.remaining_some _ _ _ derived
  let timing := schedule.dispatch index
  let used := elapsedMs schedule.queryStart timing.ready
  have sum : remaining + used = schedule.timeoutMs := by
    change remaining = schedule.timeoutMs - used at value
    omega
  have portions : (timing.ready - schedule.queryStart) % nanosPerMillisecond +
      nanosPerMillisecond * used = timing.ready - schedule.queryStart := Nat.mod_add_div _ _
  have startEarly : schedule.queryStart ≤ timing.ready := order.entry.trans (order.before.trans order.ready)
  have readyEarly : timing.ready ≤ timing.innerStart := order.launched
  have observed := order.observed poll
  have budgetSum := congrArg (nanosPerMillisecond * ·) sum
  rw [Nat.mul_add] at budgetSum
  change timing.observations poll - timing.innerStart < remaining * nanosPerMillisecond ↔
    timing.observations poll < schedule.queryStart + schedule.timeoutMs * nanosPerMillisecond +
      ((timing.ready - schedule.queryStart) % nanosPerMillisecond + (timing.innerStart - timing.ready))
  rw [Nat.mul_comm remaining, Nat.mul_comm schedule.timeoutMs]
  dsimp only [timing, used] at portions startEarly readyEarly ⊢
  dsimp only [used] at budgetSum
  unfold nanosPerMillisecond at budgetSum portions ⊢
  omega

theorem later_samples_do_not_reset (schedule : Schedule) (earlier later first second : Nat)
    (order : earlier ≤ later)
    (admittedFirst : checkedRemaining schedule.timeoutMs schedule.queryStart earlier = some first)
    (admittedSecond : checkedRemaining schedule.timeoutMs schedule.queryStart later = some second) :
    second ≤ first := by
  apply CegarAgreement.remaining_nonincreasing _ _ _ _ _
    (Nat.div_le_div_right (Nat.sub_le_sub_right order schedule.queryStart)) admittedFirst admittedSecond

theorem ready_fallback_complete {query : Query} (profile : Profile query) (cover : List (Key query))
    (schedule : Schedule) (template call : SearchBudget) (index wordMax : Nat)
    (ordered : Ordered schedule index) (dispatches : budget schedule template index = some call)
    (certified : RustSearchRegion.checkCover profile cover = true) (capacity : cover.length ≤ template.stateCap)
    (arith : RustSearchRegionComplete.ArithmeticFits template.stateCap (RustSearchResources.fanout query) wordMax)
    (time : ∀ poll < template.stateCap * (RustSearchResources.fanout query + 1),
      (schedule.dispatch index).observations poll < globalDeadline schedule) :
    ∃ report, RustSearchDriver.run profile call.stateCap call.deadline call.clock = some report ∧
      RustSearchResources.Definitive report := by
  have cap := (budget_keeps_cap schedule template call index dispatches).1
  rw [cap]
  apply RustSearchRegionComplete.run_complete_of_cover profile cover _ _ wordMax _ certified capacity arith
  intro poll queried
  exact (local_poll_correspondence schedule template call index ordered dispatches poll).mpr
    ((time poll queried).trans_le (Nat.le_add_right _ _))

/-- The same scheduling adapter supplies concrete and abstract calls. Its
controller guarantee holds for all observation streams. Chronology enters
the timing conclusions, while the visit cap and storage apply to each call. -/
theorem shared_schedule_contract (relation : CegarLoop.Relation) (left right : Expr) (options : Options)
    (schedule : Schedule) (template : SearchBudget)
    (input : Inputs options.word options.elementBytes options.sortHeap left right) :
    (∃ report, checkedSourceRun relation left right (clocked options schedule template) = some report ∧
      Contract relation left right (clocked options schedule template) report) ∧
    ∀ index, Ordered schedule index →
      ((budget schedule template index = none ↔
          globalDeadline schedule ≤ (schedule.dispatch index).ready) ∧
        ∀ call, budget schedule template index = some call →
          call.stateCap = template.stateCap ∧ call.storage = template.storage ∧
          ∀ poll, call.clock poll < call.deadline ↔
            (schedule.dispatch index).observations poll < globalDeadline schedule + slack schedule index) := by
  refine ⟨RustOwnedSearchSource.admitted_bounded_contract relation left right
    (clocked options schedule template) input, ?_⟩
  intro index ordered
  refine ⟨?_, ?_⟩
  · have before := ordered.entry.trans ordered.before
    have ready := before.trans ordered.ready
    rw [budget_refuses, expired_iff _ _ _ ordered.entry, expired_iff _ _ _ before, expired_iff _ _ _ ready]
    change (_ ≤ schedule.entryCheck ∨ _ ≤ (schedule.dispatch index).before ∨
      _ ≤ (schedule.dispatch index).ready) ↔ _ ≤ (schedule.dispatch index).ready
    exact ⟨fun refuses => refuses.elim (fun h => h.trans (ordered.before.trans ordered.ready))
      (fun h => h.elim (fun e => e.trans ordered.ready) id), fun h => .inr (.inr h)⟩
  · intro call admitted
    obtain ⟨cap, storage⟩ := budget_keeps_cap schedule template call index admitted
    exact ⟨cap, storage, local_poll_correspondence schedule template call index ordered admitted⟩

theorem wraparound_control :
    pinnedRemaining 1 0 (u64Modulus * nanosPerMillisecond) = some 1 ∧
      checkedRemaining 1 0 (u64Modulus * nanosPerMillisecond) = none := by
  decide +kernel

end RegexRel.RustControllerClock
