module

public import RegexRel.SourceRelation.Checked.Observed

/-! The verifier consumes the bound envelope and external event transcript.
Its local row checker is the only source of a report. No emitter, worker,
decision procedure, or expected verdict is an input to the executable path.
A trusted reader supplies pin identities, a record budget and byte counting.
The delivery theorem covers successful writes. -/

@[expose] public section
namespace RegexRel.RelationEvidence

open RegexAbsenceCertificate (Prepared)
open SourceRelation SourceRelation.Checked
open SourceMatch.Emit (observe)
open Schema (Envelope Bound)
open RustNfaBackend (project)

def checkTimed (context : Context) (b : Prepared) (cap deadline : Nat)
    (events : List Clock.Event) (record : Envelope (List Row)) : Option (Clock.Result b.query) := do
  let timed ← Clock.run events (fun clock => checkBound context (inputFor b cap deadline clock) record)
  if record.payload.filterMap Observed.pollOf = Observed.pollsOf timed.trace then
    return timed
  else none

variable {context : Context} {b : Prepared} {cap deadline : Nat} {events : List Clock.Event}
  {record : Envelope (List Row)} {timed : Clock.Result b.query}

theorem timed_exact :
    checkTimed context b cap deadline events record = some timed ↔
      Clock.run events (fun clock => checkBound context (inputFor b cap deadline clock) record) =
        some timed ∧ record.payload.filterMap Observed.pollOf = Observed.pollsOf timed.trace := by
  unfold checkTimed
  cases result : Clock.run events (fun clock => checkBound context (inputFor b cap deadline clock) record) with
  | none => simp
  | some found =>
    by_cases tags : record.payload.filterMap Observed.pollOf = Observed.pollsOf found.trace
    · simp [tags]
      rintro rfl
      rfl
    · simp [tags]
      rintro rfl
      exact tags

theorem timed_sound (accepted : checkTimed context b cap deadline events record = some timed) :
    events = timed.trace.events ++ timed.remaining ∧ timed.trace.valid = true ∧
    record.payload.filterMap Observed.pollOf = Observed.pollsOf timed.trace ∧
    checkBound context (inputFor b cap deadline timed.trace.clock) record = some timed.worker := by
  obtain ⟨clocked, tags⟩ := timed_exact.mp accepted
  obtain ⟨consumed, verified, _, _, valid⟩ := Clock.run_exact clocked
  exact ⟨consumed, valid, tags, verified⟩

/-- Exact characterization for every candidate record. The supplied
record must be the very prefix emitted on this image and clock. -/
theorem timed_iff_inspected {mir : String} {image : Image} (admitted : decode mir = some image) :
    checkTimed context b cap deadline events record = some timed ↔
      Bound (expected context (inputFor b cap deadline timed.trace.clock)) record ∧
      Observed.inspect image b cap deadline events = some ⟨timed, record.payload⟩ := by
  constructor
  · intro ok
    obtain ⟨clocked, tags⟩ := timed_exact.mp ok
    obtain ⟨consumed, bound, count, stop, valid⟩ := Clock.run_exact clocked
    obtain ⟨header, checked⟩ := bound_exact.mp bound
    have ran := worker_agreement admitted checked
    have emitted := (check_sound checked).2.2
    have replayed := Clock.phase_trace_agrees timed.trace timed.remaining
      (execute image b.profile cap deadline) timed.worker ran count stop valid
    rw [← consumed] at replayed
    refine ⟨header, ?_⟩
    cases timed
    simp only [Observed.inspect, replayed, Bind.bind, Option.bind_some, emitted, tags,
      ↓reduceIte, checked]
    rfl
  · rintro ⟨header, observed⟩
    obtain ⟨_, _, _, tags, _, checked⟩ := Observed.inspect_exact admitted observed
    have accepted := bound_exact.mpr ⟨header, checked⟩
    unfold Observed.inspect at observed
    obtain ⟨result, ran, rest⟩ := Option.bind_eq_some_iff.mp observed
    obtain ⟨rows, _, rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · obtain ⟨_, _, pair⟩ := Option.bind_eq_some_iff.mp rest
      have same : result = timed := congrArg Observed.Run.timed (Option.some.inj pair)
      subst result
      obtain ⟨consumed, _, count, stop, valid⟩ := Clock.run_exact ran
      refine timed_exact.mpr ⟨?_, tags⟩
      rw [consumed]
      have ca := Clock.phase_trace_agrees timed.trace timed.remaining
        (fun clock => checkBound context (inputFor b cap deadline clock) record)
        timed.worker accepted count stop valid
      exact ca
    · cases rest

/-- Recompute the delivered streams and CI exit from the locally verified
report. The expected request and policy come from the trusted context. -/
def checkDelivery (context : Context) (options : Publication.Options) (b : Prepared) (cap deadline : Nat)
    (events : List Clock.Event) (record : Envelope (List Row)) : Option MatchCLI.Process := do
  let result ← checkTimed context b cap deadline events record
  let opts := {options with phases := result.trace.phases, rendering := result.trace.rendering}
  let reply := project b.profile result.worker
  let bytes := Publication.frame context.policy cap deadline opts context.request b reply
  return ⟨Publication.code opts reply, bytes, ByteArray.empty⟩

theorem delivery_agrees {ctx : Canonical.Context} {timed : Clock.Result b.query}
    (policy : context.policy = ctx.cfg.policy)
    (accepted : checkTimed context b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat events record = some timed)
    (sent : ∀ bytes, ctx.io (SourceMatch.Emit.body ctx.options.json) bytes = .delivered) :
    checkDelivery context ctx.options b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat events record =
      observe (Command.recorded (Observed.configure ctx timed.trace) context.request b).trace := by
  have localRun := (bound_exact.mp (timed_sound accepted).2.2.2).2
  have driver : RustSearchDriver.run b.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
      timed.trace.clock = some timed.worker := (check_sound localRun).2.1
  unfold Command.recorded
  dsimp only
  rw [Publication.delivered (opts := (Observed.configure ctx timed.trace).options) (io := (Observed.configure ctx timed.trace).io) (sent _)]
  simp only [checkDelivery, accepted, Bind.bind, Option.bind_some, Command.bodyBytes, Canonical.output,
    Observed.configure, Command.computed, RelationModel.evaluate, driver, policy]
  rfl

end RegexRel.RelationEvidence
