module

public import RegexRel.SourceRelation.Search
public import RegexRel.RelationModel.Release

@[expose] public section
namespace RegexRel.SourceRelation.Checked

open RustSearchMachine RustSearchStorage
open RustSearchInit (State initSearch)
open RustSearchDriver (Report Stop DriverTrace StoreSafe drive)
open RustSearchExpand (ObservationSupply poll)
open RustSearchResources (Definitive fanout outgoing_bound)

/-- The comparison uses the complete terminal report, including the arena,
ordered queue, visited keys, generated count and clock index. -/
abbrev Worker (query : Query) :=
  Profile query → Nat → Nat → ObservationSupply → Option (Report query)

def Worker.Refines {query : Query} (worker : Worker query) : Prop :=
  ∀ profile cap deadline clock, 0 < cap →
    worker profile cap deadline clock = Search.run profile cap deadline clock

theorem Worker.typed_exact {query : Query} {worker : Worker query}
    (refines : worker.Refines) (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) (positive : 0 < cap) :
    worker profile cap deadline clock = RustSearchDriver.run profile cap deadline clock :=
  (refines profile cap deadline clock positive).trans
    (Search.run_exact profile cap deadline clock positive)

/-- The finite FIFO progress measure and live-store invariants yield a
terminal execution with its initial state and complete modeled trace. -/
theorem Worker.terminates {query : Query} {worker : Worker query}
    (refines : worker.Refines) (profile : Profile query) (cap deadline wordLimit : Nat)
    (clock : ObservationSupply) (positive : 0 < cap)
    (arithmetic : cap * fanout query ≤ wordLimit) :
    ∃ report initial, worker profile cap deadline clock = some report ∧
      StoreSafe profile cap report ∧ (∃ key, initial.store = RustSearchInit.rootStore key) ∧
      initial.generated = 0 ∧ initial.observations = 0 ∧
      DriverTrace profile cap deadline clock initial 0 report := by
  rw [Worker.typed_exact refines profile cap deadline clock positive]
  exact RustSearchDriver.run_with_counted_trace profile cap deadline (fanout query) wordLimit
    clock positive arithmetic (outgoing_bound query)

/-- In the fitted case the worker produces the entire independent FIFO
report. In every terminal report definitiveness is equivalent to Fit. -/
theorem Worker.fit_exact {query : Query} {worker : Worker query} (refines : worker.Refines)
    (profile : Profile query) (cap deadline : Nat) (clock : ObservationSupply) (positive : 0 < cap)
    (report : Report query) (ran : worker profile cap deadline clock = some report) :
    (Definitive report ↔ RelationModel.Fit profile cap deadline clock) ∧
    (Definitive report → RelationModel.idealRun profile = some report) := by
  classical
  rw [Worker.typed_exact refines profile cap deadline clock positive] at ran
  exact ⟨Decidable.not_iff_not.mp (RelationModel.run_unknown_iff_not_fit profile cap deadline clock report ran),
    fun done => (RelationModel.transport_definitive profile cap deadline clock positive report ran done).1⟩

theorem Worker.found_minimum {query : Query} {worker : Worker query} (refines : worker.Refines)
    (profile : Profile query) (cap deadline : Nat) (clock : ObservationSupply) (positive : 0 < cap)
    (report : Report query) (ran : worker profile cap deadline clock = some report)
    (word : List Scalar) (found : report.reason = .found word) :
    word ∈ RustSearchFound.witnessLanguage query profile ∧
      ∀ other ∈ RustSearchFound.witnessLanguage query profile, RustSearchOrder.Shortlex word other := by
  rw [Worker.typed_exact refines profile cap deadline clock positive] at ran
  have least := RustSearchFound.run_found_minimum profile cap deadline (fanout query) (cap * fanout query)
    clock positive (Nat.le_refl _) (outgoing_bound query) report word ran found
  exact ⟨least.1, least.2.1⟩

theorem Worker.exhausted_empty {query : Query} {worker : Worker query} (refines : worker.Refines)
    (profile : Profile query) (cap deadline : Nat) (clock : ObservationSupply) (positive : 0 < cap)
    (report : Report query) (ran : worker profile cap deadline clock = some report)
    (exhausted : report.reason = .exhausted) :
    RustSearchFound.witnessLanguage query profile = ∅ :=
  RelationModel.exhausted_is_empty profile cap deadline clock positive report
    ((Worker.typed_exact refines profile cap deadline clock positive).symm.trans ran) exhausted

theorem Worker.limit_pending {query : Query} {worker : Worker query} (refines : worker.Refines)
    (profile : Profile query) (cap deadline : Nat) (clock : ObservationSupply) (positive : 0 < cap)
    (report : Report query) (ran : worker profile cap deadline clock = some report)
    (head : Nat) (suffix : List Scalar) (refused : report.reason = .stateLimit head suffix) :
    report.after.store.nodes.length = cap ∧ report.after.store.visited.length = cap + 1 ∧
    ∃ key, StoreWF (forCap cap) report.after.store (some key) ∧ key ∉ allocatedKeys report.after.store :=
  RelationModel.limit_is_first_excess_key profile cap deadline clock positive report head suffix
    ((Worker.typed_exact refines profile cap deadline clock positive).symm.trans ran) refused

/-- The observation interval is contiguous. A timeout is caused by its last
observation, with every earlier observation in the interval timely. -/
def PollPrefix (clock : ObservationSupply) (deadline first next : Nat) (expired : Bool) : Prop :=
  first ≤ next ∧
    (∀ i, first ≤ i → i < next - expired.toNat → clock i < deadline) ∧
    (expired = true → first < next ∧ deadline ≤ clock (next - 1))

private theorem emptyPollPrefix (clock : ObservationSupply) (deadline atIndex : Nat) :
    PollPrefix clock deadline atIndex atIndex false := by
  refine ⟨Nat.le_refl _, ?_, by simp⟩
  intro i past inside
  simp at inside
  omega

private theorem timelyPollPrefix {clock : ObservationSupply} {deadline i : Nat}
    (timely : clock i < deadline) : PollPrefix clock deadline i (i + 1) false := by
  refine ⟨Nat.le_succ _, ?_, by simp⟩
  intro j past inside
  simp at inside
  rwa [show j = i by omega]

private theorem latePollPrefix {clock : ObservationSupply} {deadline i : Nat}
    (late : deadline ≤ clock i) : PollPrefix clock deadline i (i + 1) true := by
  refine ⟨Nat.le_succ _, ?_, fun _ => ⟨Nat.lt_succ_self _, by simpa using late⟩⟩
  intro j past inside
  simp at inside
  omega

private theorem PollPrefix.append {clock : ObservationSupply} {deadline low middle high : Nat}
    {expired : Bool} (front : PollPrefix clock deadline low middle false)
    (tail : PollPrefix clock deadline middle high expired) :
    PollPrefix clock deadline low high expired := by
  refine ⟨front.1.trans tail.1, ?_, ?_⟩
  · intro i past inside
    by_cases before : i < middle
    · exact front.2.1 i past (by simpa using before)
    · exact tail.2.1 i (Nat.le_of_not_gt before) inside
  · intro stops
    obtain ⟨bound, late⟩ := tail.2.2 stops
    exact ⟨front.1.trans_lt bound, late⟩

private def expansionEnd {query : Query} : RustSearchExpand.Result query → State query
  | .complete state | .timeout state _ | .limit state _ => state

private def expansionTimedOut {query : Query} : RustSearchExpand.Result query → Bool
  | .timeout .. => true
  | _ => false

private def attemptEnd {query : Query} : RustSearchSuccessor.Attempt query → State query
  | .duplicate state | .queued _ state | .limit state => state

/-- An edge changes the generated count, arena or queue after its poll
without consuming a second observation. -/
private theorem attempt_clock {query : Query} {profile : Profile query} {cap parent : Nat}
    {before : State query} {letter : Scalar} {result : RustSearchSuccessor.Attempt query}
    (ran : RustSearchSuccessor.attempt profile cap before parent letter = some result) :
    (attemptEnd result).observations =
      before.observations := by
  unfold RustSearchSuccessor.attempt at ran
  cases atNode : nodeAt before.store parent with
  | none => simp [atNode] at ran
  | some node =>
    simp only [atNode, Bind.bind, Option.bind] at ran
    cases stepped : step query profile node.key letter with
    | none => simp [stepped] at ran
    | some key =>
      simp only [stepped] at ran
      cases inserted : visitedInsert (forCap cap) before.store key with
      | none => simp [inserted] at ran
      | some ins =>
        rcases ins with ⟨fresh, stored⟩
        cases fresh with
        | false =>
          simp [inserted] at ran
          rw [← ran]
          rfl
        | true =>
          simp only [inserted, ↓reduceIte] at ran
          split at ran
          · simp at ran
            rw [← ran]
            rfl
          · rename_i room
            cases appended : nodeAppend (forCap cap) stored ⟨key, some (parent, letter)⟩ with
            | none => simp [appended] at ran
            | some allocation =>
              rcases allocation with ⟨id, allocated⟩
              cases pushed : queuePush (forCap cap) allocated id with
              | none => simp [appended, pushed] at ran
              | some pending =>
                simp [appended, pushed] at ran
                rw [← ran]
                rfl

private theorem expansion_pollPrefix {query : Query} {profile : Profile query} {cap parent deadline : Nat}
    {clock : ObservationSupply} {before : State query} {letters : List Scalar}
    {result : RustSearchExpand.Result query}
    (trace : RustSearchExpand.PrefixTrace profile cap parent deadline clock before letters result) :
    PollPrefix clock deadline before.observations (expansionEnd result).observations
      (expansionTimedOut result) := by
  induction trace with
  | done state => exact emptyPollPrefix clock deadline state.observations
  | timeout _ _ _ expired => exact latePollPrefix expired
  | @limit before after _ _ allowed attempted =>
    have clockNext : after.observations = before.observations + 1 := attempt_clock attempted
    change PollPrefix clock deadline before.observations after.observations false
    rw [clockNext]
    exact timelyPollPrefix (Nat.lt_of_not_ge allowed)
  | @duplicate before middle _ _ _ allowed attempted _ ih =>
    have clockNext : middle.observations = before.observations + 1 := attempt_clock attempted
    rw [clockNext] at ih
    exact (timelyPollPrefix (Nat.lt_of_not_ge allowed)).append ih
  | @enqueue before middle _ _ _ _ allowed attempted _ ih =>
    have clockNext : middle.observations = before.observations + 1 := attempt_clock attempted
    rw [clockNext] at ih
    exact (timelyPollPrefix (Nat.lt_of_not_ge allowed)).append ih

def Stop.timedOut : Stop → Bool
  | .timeoutHead .. | .timeoutExpansion .. => true
  | _ => false

private theorem driver_pollPrefix {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) (fuel : Nat) (before : State query) (report : Report query)
    (ran : drive profile cap deadline clock fuel before = some report) :
    PollPrefix clock deadline before.observations report.after.observations
      (Stop.timedOut report.reason) := by
  induction fuel generalizing before with
  | zero =>
    rw [drive] at ran
    cases popped : queuePop before.store with
    | none =>
      simp only [popped, Option.some.injEq] at ran
      rw [← ran]
      exact emptyPollPrefix clock deadline before.observations
    | some pair => simp [popped] at ran
  | succ fuel ih =>
    rw [drive] at ran
    cases popped : queuePop before.store with
    | none =>
      simp only [popped, Option.some.injEq] at ran
      rw [← ran]
      exact emptyPollPrefix clock deadline before.observations
    | some pair =>
      obtain ⟨head, store⟩ := pair
      let active := poll {before with store := store}
      by_cases late : deadline ≤ clock before.observations
      · have actual : (⟨.timeoutHead head, active⟩ : Report query) = report := by
          simpa only [popped, late, ↓reduceIte, Option.pure_def, Option.some.injEq] using ran
        rw [← actual]
        exact latePollPrefix late
      · have headTime : PollPrefix clock deadline before.observations active.observations false :=
          timelyPollPrefix (Nat.lt_of_not_ge late)
        simp only [popped, late, ↓reduceIte] at ran
        change (_ >>= _) = some report at ran
        change (nodeAt active.store head >>= _) = some report at ran
        cases atNode : nodeAt active.store head with
        | none => simp [atNode] at ran
        | some node =>
          simp only [atNode, Bind.bind, Option.bind] at ran
          cases classified : queryBad query node.key with
          | none => simp [classified] at ran
          | some hit =>
            cases hit with
            | true =>
              simp only [classified, ↓reduceIte] at ran
              change (RustSearchWitness.reconstruct active.store head >>= _) = some report at ran
              cases rebuilt : RustSearchWitness.reconstruct active.store head with
              | none => simp [rebuilt] at ran
              | some word =>
                have actual : (⟨.found word, active⟩ : Report query) = report := by
                  simpa only [rebuilt, Bind.bind, Option.bind, Option.pure_def, Option.some.injEq] using ran
                rw [← actual]
                exact headTime
            | false =>
              simp only [classified, Bool.false_eq_true, ↓reduceIte] at ran
              change (RustSearchExpand.expand profile cap head deadline clock active >>= _) = some report at ran
              cases expanded : RustSearchExpand.expand profile cap head deadline clock active with
              | none => simp [expanded] at ran
              | some result =>
                simp only [expanded] at ran
                have scan : PollPrefix clock deadline active.observations (expansionEnd result).observations
                    (expansionTimedOut result) := by
                  unfold RustSearchExpand.expand at expanded
                  cases outgoing : RustSearchExpand.outgoing query node.key with
                  | none => simp [atNode, outgoing] at expanded
                  | some labels =>
                    exact expansion_pollPrefix (RustSearchExpand.run_trace profile cap head deadline clock
                      (RustSearchExpand.representatives labels) active result
                      (by simpa [atNode, outgoing] using expanded))
                have path := headTime.append scan
                cases result with
                | complete after => exact path.append (ih after ran)
                | timeout after suffix =>
                  have actual : (⟨.timeoutExpansion head suffix, after⟩ : Report query) = report :=
                    Option.some.inj ran
                  rw [← actual]
                  exact path
                | limit after suffix =>
                  have actual : (⟨.stateLimit head suffix, after⟩ : Report query) = report :=
                    Option.some.inj ran
                  rw [← actual]
                  exact path

theorem Worker.first_clock_stop {query : Query} {worker : Worker query} (refines : worker.Refines)
    (profile : Profile query) (cap deadline : Nat) (clock : ObservationSupply) (positive : 0 < cap)
    (report : Report query) (ran : worker profile cap deadline clock = some report) :
    PollPrefix clock deadline 0 report.after.observations (Stop.timedOut report.reason) := by
  rw [Worker.typed_exact refines profile cap deadline clock positive, RustSearchDriver.run] at ran
  cases started : initSearch profile cap (forCap cap) with
  | none => simp [started] at ran
  | some initial =>
    obtain ⟨_, original, initialized, _, _, _, _, _, _, _, _, _, first⟩ :=
      RustSearchInit.initialize_contract profile cap (forCap cap) positive
        (RustSearchInit.cap_reserves cap positive)
    have same := Option.some.inj (initialized.symm.trans started)
    subst original
    rw [← first]
    exact driver_pollPrefix profile cap deadline clock cap initial report (by simpa [started] using ran)

end RegexRel.SourceRelation.Checked
