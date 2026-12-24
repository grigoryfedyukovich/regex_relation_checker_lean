module

public import Batteries.Data.List.Lemmas
public import RegexRel.SourceRelation.Checked.RelationPolls
public import RegexRel.SourceRelation.Checked.CommandSchedule
public import RegexRel.SourceRelation.Checked.AnalysisSearch

/-! Raw clock samples have no relation-specific tags or stopping point.
The FIFO produces the actual poll sites, and its final reason determines
which subsequent readings serve extraction, validation and rendering. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Relation42

open Clock (Trace Prefix Terminal Poll Event Span)
open RegexAbsenceCertificate (Prepared)
open RustSearchDriver (Report)
open RustSearchExpand (ObservationSupply)
open RelationEvidence (Row inputFor check_sound)

set_option maxHeartbeats 4000000
set_option maxRecDepth 14000

/-- Absolute nanoseconds in measurement order, with the last value held
when the supplied samples end. -/
structure Time where
  ticks : Array Nat

def Time.read (t : Time) (index : Nat) : Nat :=
  t.ticks[min index (t.ticks.size - 1)]?.getD 0

def Time.valid (t : Time) : Bool :=
  decide (t.ticks.toList.IsChain (· ≤ ·)) &&
    decide (t.read t.ticks.size - t.read 0 < 2 ^ 64 * 1000000000)

theorem Time.ordered (t : Time) (valid : t.valid = true) :
    Monotone t.read := by
  intro i j order
  have sorted : t.ticks.toList.Pairwise (· ≤ ·) :=
    List.isChain_iff_pairwise.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1)
  by_cases empty : t.ticks.size = 0
  · have absent (k : Nat) : t.ticks[k]? = none := Array.getElem?_eq_none (by omega)
    simp [Time.read,absent]
  · have ib : min i (t.ticks.size - 1) < t.ticks.size := by omega
    have jb : min j (t.ticks.size - 1) < t.ticks.size := by omega
    simp only [Time.read,Array.getElem?_eq_getElem ib,Array.getElem?_eq_getElem jb,Option.getD_some]
    have clamped : min i (t.ticks.size - 1) ≤ min j (t.ticks.size - 1) :=
      Nat.le_min.mpr ⟨(Nat.min_le_left ..).trans order,Nat.min_le_right ..⟩
    rcases clamped.eq_or_lt with equal | earlier
    · exact Nat.le_of_eq (by congr 1)
    · exact List.pairwise_iff_getElem.mp sorted _ _
        (by simpa using ib) (by simpa using jb) earlier

theorem Time.read_le_last (t : Time) (valid : t.valid = true) (i : Nat) :
    t.read i ≤ t.read t.ticks.size := by
  have same : t.read (max i t.ticks.size) = t.read t.ticks.size := by
    simp [Time.read, Nat.min_eq_right (by omega : t.ticks.size - 1 ≤ max i t.ticks.size)]
  rw [← same]
  exact t.ordered valid (Nat.le_max_left ..)

theorem Time.duration (t : Time) (valid : t.valid = true) (i j : Nat) :
    t.read j - t.read i < 2 ^ 64 * 1000000000 := by
  have width : t.read t.ticks.size - t.read 0 < 2 ^ 64 * 1000000000 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp valid).2
  have first := t.ordered valid (Nat.zero_le i)
  have last := t.read_le_last valid j
  omega

def Time.frontend (t : Time) : Prefix :=
  ⟨⟨t.read 0,t.read 1⟩,⟨t.read 2,t.read 3⟩,t.read 4⟩

def Time.buildMillis (t : Time) : Nat :=
  t.frontend.building.millis

def Time.clock (t : Time) : ObservationSupply := fun index =>
  Clock.millis t.frontend.searchOrigin (t.read (5 + index))

def Time.polls (t : Time) (sites : List (Clock.GuardSite × Nat)) : List Poll :=
  (sites.zipIdx 5).map fun (sample,index) => ⟨sample.1,t.read index⟩

def Time.terminal (t : Time) (count : Nat) (found : Bool) : Terminal :=
  let index := 5 + count
  let witness := if found then some
    ⟨⟨t.read (index + 1),t.read (index + 2)⟩,⟨t.read (index + 3),t.read (index + 4)⟩⟩
    else none
  let render := index + if found then 5 else 1
  ⟨t.read index,witness,⟨t.read render,t.read (render + 1)⟩⟩

def Time.trace (t : Time) (sites : List (Clock.GuardSite × Nat)) (found : Bool) : Trace :=
  ⟨t.frontend,t.polls sites,t.terminal sites.length found⟩

@[simp] theorem Time.polls_length (t : Time) (sites : List (Clock.GuardSite × Nat)) :
    (t.polls sites).length = sites.length := by simp [Time.polls]

@[simp] theorem Time.terminal_branch (t : Time) (count : Nat) (found : Bool) :
    (t.terminal count found).witness.isSome = found := by cases found <;> rfl

private theorem Time.trace_ticks (t : Time) (sites : List (Clock.GuardSite × Nat)) (found : Bool) :
    ((t.trace sites found).events.map Event.ticks) =
      (List.range (5 + sites.length + (if found then 7 else 3))).map t.read := by
  have front :
      t.frontend.events.map Event.ticks = (List.range' 0 5).map t.read := rfl
  have polls : ((t.polls sites).map Poll.event).map Event.ticks =
      (List.range' 5 sites.length).map t.read := by
    simp only [Time.polls,List.map_map,Function.comp_def,Poll.event]
    rw [← List.zipIdx_map_snd 5 sites,List.map_map]
    rfl
  have back : (t.terminal sites.length found).events.map Event.ticks =
      (List.range' (5 + sites.length) (if found then 7 else 3)).map t.read := by
    cases found <;> simp [Time.terminal,Clock.Terminal.events,Clock.witnessEvents,
      List.range'_succ,Nat.add_assoc]
  rw [Time.trace,Clock.Trace.events,List.map_append,List.map_append,front,polls,back,
    ← List.map_append,← List.map_append]
  rw [List.range'_append_1 (s := 0) (m := 5)]
  exact congrArg (List.map t.read) (by
    simpa [List.range_eq_range'] using
      (List.range'_append_1 (s := 0) (m := 5 + sites.length)
        (n := if found then 7 else 3)))

theorem Time.trace_valid (t : Time) (valid : t.valid = true)
    (sites : List (Clock.GuardSite × Nat)) (found : Bool) :
    (t.trace sites found).valid = true := by
  apply ClockSites.valid_of_duration
  · rw [trace_ticks, List.pairwise_map]
    exact List.pairwise_le_range.imp (fun h => t.ordered valid h)
  · have fits := t.duration valid 0 (5 + sites.length + (if found then 5 else 1) + 1)
    exact fits.trans_le (by decide)

private theorem Time.polls_at (t : Time) (sites : List (Clock.GuardSite × Nat)) (i : Nat) :
    (t.polls sites)[i]? =
      sites[i]?.map (fun sample => ⟨sample.1,t.read (5 + i)⟩) := by
  simp [Time.polls, List.getElem?_zipIdx, Option.map_map, Function.comp_def]

theorem Time.trace_clock (t : Time) (sites : List (Clock.GuardSite × Nat)) (found : Bool)
    {i : Nat} (bound : i < sites.length) :
    (t.trace sites found).clock i = t.clock i := by
  simp only [Time.trace,Clock.Trace.clock,Clock.supply,Time.polls_at,
    List.getElem?_eq_getElem bound,Option.map_some,Time.clock]

private theorem Time.polls_match (t : Time) (sites : List (Clock.GuardSite × Nat)) (found : Bool)
    (values : sites.map Prod.snd = (List.range sites.length).map t.clock) :
    Observed.pollsOf (t.trace sites found) = sites := by
  apply List.ext_getElem? fun i => ?_
  simp only [Observed.pollsOf,List.getElem?_map,Time.trace,Time.polls_at,Option.map_map]
  change sites[i]?.map (fun sample => (sample.1,t.clock i)) = sites[i]?
  by_cases bound : i < sites.length
  · have value := congrArg (fun l : List Nat => l[i]?) values
    simp only [List.getElem?_map,List.getElem?_range bound,List.getElem?_eq_getElem bound,
      Option.map_some,Option.some.injEq] at value
    simp [List.getElem?_eq_getElem bound, ← value]
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt bound)]
    rfl

/-- The same FIFO walk supplies its final report and the rows that identify
the actual timer call sites. No second search is needed to tag the samples. -/
def Time.schedule (t : Time) (b : Prepared) (cap deadline : Nat) : Option (Observed.Run b) := do
  guard t.valid
  let (worker,rows) ← recordRun (inputFor b cap deadline t.clock)
  let trace := t.trace (rows.filterMap Observed.pollOf) (Clock.Stop.hasWitness worker.reason)
  return ⟨⟨worker,trace,[]⟩,rows⟩

theorem Time.schedule_complete {mir : String} (pipeline : Pipeline.Program mir)
    (t : Time) (b : Prepared) (cap deadline : Nat)
    (positive : 0 < cap) (safe : Resource.prepareCheck cap b = true) (valid : t.valid = true) :
    ∃ seen, t.schedule b cap deadline = some seen ∧
      AnalysisSearch.observe pipeline b cap deadline seen.timed.trace.events = some seen ∧
      seen.timed.trace.frontend = t.frontend ∧ seen.timed.trace.valid = true ∧
      CommandSchedule.Matches b cap deadline seen.timed.trace ∧
      (∀ i < seen.timed.worker.after.observations, seen.timed.trace.clock i = t.clock i) ∧
      RustSearchDriver.run b.profile cap deadline t.clock = some seen.timed.worker ∧
      seen.timed.remaining = [] := by
  let input := inputFor b cap deadline t.clock
  have room := Resource.preflight_implies_transition_room cap b safe
  have refines := worker_refines pipeline.base.worker b.query
  obtain ⟨worker,_,ran,_⟩ := Worker.terminates refines b.profile cap deadline
    MatchRelG3CliEndpoint.wordMax t.clock positive room
  have model := (Worker.typed_exact refines b.profile _ _ _ positive).symm.trans ran
  obtain ⟨rows,_,checked⟩ := RelationEvidence.emit_complete (i := input) positive model
  have run := (record_run_exact input worker rows).mpr checked
  let sites := rows.filterMap Observed.pollOf
  let trace := t.trace sites (Clock.Stop.hasWitness worker.reason)
  have values : sites.map Prod.snd = (List.range worker.after.observations).map t.clock :=
    (checked_polls checked).1
  have count : sites.length = worker.after.observations := by
    simpa using congrArg List.length values
  have reads : ∀ i < worker.after.observations, trace.clock i = t.clock i := by
    intro i bound
    exact t.trace_clock sites _ (by rwa [count])
  have changed := check_change_clock checked trace.clock reads
  change RelationEvidence.check (inputFor b cap deadline trace.clock) rows = some worker at changed
  have agree := check_sound changed
  have actual : execute pipeline.base.image b.profile cap deadline trace.clock = some worker :=
    (Worker.typed_exact refines b.profile _ _ _ positive).trans agree.2.1
  have length : worker.after.observations = trace.polls.length := by
    simpa [trace,Time.trace] using count.symm
  have branch : Clock.Stop.hasWitness worker.reason = trace.terminal.witness.isSome := by
    simp [trace,Time.trace]
  have tags : rows.filterMap Observed.pollOf = Observed.pollsOf trace :=
    (t.polls_match sites _ (by rwa [count])).symm
  have ordered := t.trace_valid valid sites (Clock.Stop.hasWitness worker.reason)
  have timed := Clock.phase_trace_agrees trace [] _ worker actual length branch ordered
  rw [List.append_nil] at timed
  have seen : AnalysisSearch.observe pipeline b cap deadline trace.events =
      some ⟨⟨worker,trace,[]⟩,rows⟩ := by
    rw [AnalysisSearch.observe_exact _ _ _ _ _ safe]
    simp only [Observed.inspect,timed,Bind.bind,Option.bind_some,agree.2.2,tags,↓reduceIte,changed]
    rfl
  refine ⟨⟨⟨worker,trace,[]⟩,rows⟩,?_,seen,rfl,ordered,?_,reads,model,rfl⟩
  · simp [Time.schedule,valid,run,guard,input,trace,sites]
  · intro other otherRows otherRun emitted
    cases Option.some.inj (agree.2.1.symm.trans otherRun)
    cases Option.some.inj (agree.2.2.symm.trans emitted)
    exact ⟨length,branch,tags⟩

end RegexRel.SourceRelation.Checked.Relation42
