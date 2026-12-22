module

public import RegexRel.SourceRelation.Checked.CommandTrace

/-! Consume one record of raw absolute reads. The caller retains the suffix.
The raw origin fields are checked before the worker receives any durations. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked

open RelationModel (Request)
open ClockSites (Reading)
open RegexAbsenceCertificate (Prepared)

namespace CanonicalPhases

structure Reached (b : Prepared) where
  observed : Observed.Run b
  elapsed : ClockSites.Result
  unread : List Reading

def run (command : CommandTrace.Program pin) (x : Request) (json : Bool)
    (b : Prepared) (cap deadline : Nat) (raw : List Reading) : Option (Reached b) := do
  let (trace,unread) ← ClockSites.takeRecord command.clock x json raw
  let seen ← Observed.inspect command.pipeline.base.image b cap deadline trace.events
  let duration ← ClockSites.execute command.clock x json seen.timed.trace
  return ⟨seen,duration,unread⟩

variable {pin : Canonical.Capture} {command : CommandTrace.Program pin}
  {x : Request} {json : Bool} {b : Prepared} {cap deadline : Nat}
  {raw : List Reading} {r : Reached b}

theorem components (h : run command x json b cap deadline raw = some r) :
    ∃ trace, ClockSites.takeRecord command.clock x json raw = some (trace,r.unread) ∧
      Observed.inspect command.pipeline.base.image b cap deadline trace.events = some r.observed ∧
      ClockSites.execute command.clock x json r.observed.timed.trace = some r.elapsed := by
  obtain ⟨⟨trace,remaining⟩,take,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨observed,worker,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨durations,read,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨trace,take,worker,read⟩

theorem append_unread (h : run command x json b cap deadline raw = some r) (tail : List Reading) :
    run command x json b cap deadline (raw ++ tail) = some {r with unread := r.unread ++ tail} := by
  obtain ⟨_,take,worker,read⟩ := components h
  simp only [run,ClockSites.suffix_irrelevant command.sites _ _ _ _ _ take tail,
    Bind.bind,Option.bind_some,worker,read]
  cases r
  rfl

end CanonicalPhases

variable {pin : Canonical.Capture} {command : CommandTrace.Program pin}
  {x : Request} {json : Bool} {b : Prepared} {cap deadline : Nat}
  {raw : List Reading} {r : CanonicalPhases.Reached b}

/-- A forward run fixes every reached phase, poll observation and timing
refresh. Each elapsed value uses the origin in the same observed execution.
The report and its FIFO evidence carry the same terminal decision. -/
theorem phase_trace_agrees (h : CanonicalPhases.run command x json b cap deadline raw = some r) :
    let t := r.observed.timed.trace
    raw = ClockSites.readings t ++ r.unread ∧
    t.valid = true ∧ r.observed.timed.remaining = [] ∧
    Clock.Stop.hasWitness r.observed.timed.worker.reason = t.terminal.witness.isSome ∧
    r.elapsed = ⟨t.phases,t.rendering,ClockSites.stageTotals t,t.clock⟩ ∧
    r.observed.rows.filterMap Observed.pollOf = Observed.pollsOf t ∧
    RelationEvidence.check (RelationEvidence.inputFor b cap deadline r.elapsed.clock)
      r.observed.rows = some r.observed.timed.worker ∧
    MatchJSON.Fits128 r.elapsed.phases r.elapsed.rendering := by
  obtain ⟨trace,take,worker,read⟩ := CanonicalPhases.components h
  obtain ⟨valid,input⟩ := (ClockSites.take_iff command.sites _ _ _ _ _).mp take
  have decoded := (ClockSites.decodeEvents_iff command.sites x json (ClockSites.readings trace)
    trace.events).mpr ⟨trace,valid,rfl,rfl⟩
  obtain ⟨rawTrace,events,empty,tvalid,branch⟩ :=
    ClockSites.observed_trace command.sites x json _ _ decoded worker
  have calculated := Option.some.inj
    (read.symm.trans (ClockSites.execute_exact command.sites x json _ tvalid))
  obtain ⟨_,_,_,pollSites,_,certified⟩ := Observed.inspect_exact command.pipeline.base.worker worker
  refine ⟨input.trans (congrArg (· ++ r.unread) rawTrace),tvalid,empty,branch,calculated,pollSites,?_,?_⟩
  · rw [calculated]
    exact certified
  · rw [calculated]
    exact (Clock.valid_clock _ tvalid).2

end RegexRel.SourceRelation.Checked
