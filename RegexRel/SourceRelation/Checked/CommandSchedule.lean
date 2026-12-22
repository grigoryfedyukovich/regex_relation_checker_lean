module

public import RegexRel.SourceRelation.Checked.JoinedCommand

/-! Which service traces suffice for a complete checked command?
Only the reference FIFO's observation count, poll sites with elapsed
milliseconds and presence of the witness-only reads matter. The service
does not provide the verdict, certificate payload or any output field. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.CommandSchedule

open ClockSites (Reading)
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open MatchRelG3ConfigFile (Services)
open MatchRelG3CliEndpoint (Format)
open SourceMatch
open RelationEvidence (inputFor)
open JoinedCommand (base plan Shared)

set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

/-- Admissibility expressed entirely in terms of the mathematical FIFO,
the event producer and the service. Each trace may have an arbitrary tail. -/
def Matches (b : Prepared) (cap deadline : Nat) (t : Clock.Trace) : Prop :=
  ∀ worker rows, RustSearchDriver.run b.profile cap deadline t.clock = some worker →
    RelationEvidence.emit (inputFor b cap deadline t.clock) = some rows →
    worker.after.observations = t.polls.length ∧
    Clock.Stop.hasWitness worker.reason = t.terminal.witness.isSome ∧
    rows.filterMap Observed.pollOf = Observed.pollsOf t

def Admits (b : Prepared) (cap deadline : Nat) (raw : List Reading) : Prop :=
  ∃ t : Clock.Trace, ∃ tail, t.valid = true ∧ raw = ClockSites.readings t ++ tail ∧
    Matches b cap deadline t

variable {pin : Canonical.Capture} {p : JoinedCommand.Program pin}
  {mode : CanonicalRender.Mode p.process.command}
  {svc : Startup.Services} {argv : List String} {fs : Services I S} {fmt : Format I S}
  {io : Emit.Service} {l : SourceDelivery.Launch} {raw : List Reading}
  {q : QueryInput} {b : Prepared} {t : Clock.Trace}

abbrev phases (p : JoinedCommand.Program pin) (l : SourceDelivery.Launch) (b : Prepared)
    (raw : List Reading) :=
  CanonicalPhases.run p.process.command l.val.fields.request l.val.fields.options.json b
    l.val.cfg.cap.toNat l.val.cfg.deadline.toNat raw

/-- The universal service condition cannot be satisfied vacuously for any
clock or terminal choice. Planning entails all arithmetic side conditions
for termination, production and rechecking. -/
theorem total (planned : plan p io l = some (q,b)) (t : Clock.Trace) :
    let i := inputFor b l.val.cfg.cap.toNat l.val.cfg.deadline.toNat t.clock
    ∃ worker rows, RustSearchDriver.run b.profile i.cap i.deadline t.clock = some worker ∧
      RelationEvidence.emit i = some rows ∧ RelationEvidence.check i rows = some worker ∧
      execute p.process.command.pipeline.base.image b.profile i.cap i.deadline t.clock = some worker := by
  have safe := (JoinedCommand.preparation planned).2.1
  have room := Resource.preflight_implies_transition_room l.val.cfg.cap.toNat b safe
  have refines := worker_refines p.process.command.pipeline.base.worker b.query
  obtain ⟨worker,_,ran,_⟩ := Worker.terminates refines b.profile l.val.cfg.cap.toNat
    l.val.cfg.deadline.toNat MatchRelG3CliEndpoint.wordMax t.clock l.property.2.2 room
  have model := (Worker.typed_exact refines b.profile _ _ _ l.property.2.2).symm.trans ran
  obtain ⟨rows,generated,checked⟩ := RelationEvidence.emit_complete
    (i := inputFor b l.val.cfg.cap.toNat l.val.cfg.deadline.toNat t.clock) l.property.2.2 model
  exact ⟨worker,rows,model,generated,checked,ran⟩

theorem necessary {seen : CanonicalPhases.Reached b} (observed : phases p l b raw = some seen) :
    Admits b l.val.cfg.cap.toNat l.val.cfg.deadline.toNat raw := by
  obtain ⟨consumed,valid,_,branch,elapsed,sites,checked,_⟩ := phase_trace_agrees observed
  refine ⟨seen.observed.timed.trace,seen.unread,valid,consumed,?_⟩
  rw [elapsed] at checked
  obtain ⟨_,ran,generated⟩ := RelationEvidence.check_sound checked
  obtain ⟨trace,taken,worker,_⟩ := CanonicalPhases.components observed
  have count := (Observed.inspect_exact p.process.command.pipeline.base.worker worker).2.2.1
  intro other rows hr hs
  cases Option.some.inj (ran.symm.trans hr)
  cases Option.some.inj (generated.symm.trans hs)
  exact ⟨count,branch,sites⟩

theorem sufficient (planned : plan p io l = some (q,b))
    (service : Admits b l.val.cfg.cap.toNat l.val.cfg.deadline.toNat raw) :
    ∃ seen, phases p l b raw = some seen := by
  obtain ⟨time,rest,valid,input,shape⟩ := service
  obtain ⟨worker,rows,reference,generated,checked,ran⟩ := total planned time
  obtain ⟨count,branch,sites⟩ := shape worker rows reference generated
  have taken := (ClockSites.take_iff p.process.command.sites l.val.fields.request
    l.val.fields.options.json raw time rest).mpr ⟨valid,input⟩
  have timed := Clock.phase_trace_agrees time []
    (execute p.process.command.pipeline.base.image b.profile l.val.cfg.cap.toNat
      l.val.cfg.deadline.toNat) worker ran count branch valid
  rw [List.append_nil] at timed
  have observed : Observed.inspect p.process.command.pipeline.base.image b
      l.val.cfg.cap.toNat l.val.cfg.deadline.toNat time.events =
      some ⟨⟨worker,time,[]⟩,rows⟩ := by
    simp only [Observed.inspect,timed,Bind.bind,Option.bind_some,generated,sites,↓reduceIte,checked]
    rfl
  have durations := ClockSites.execute_exact p.process.command.sites l.val.fields.request
    l.val.fields.options.json time valid
  simp only [phases,CanonicalPhases.run,taken,Bind.bind,Option.bind_some,observed,durations]
  exact ⟨_,rfl⟩

theorem compatible_iff (planned : plan p io l = some (q,b)) :
    CanonicalProcess.compatible p.process io l raw = true ↔
      Admits b l.val.cfg.cap.toNat l.val.cfg.deadline.toNat raw := by
  have shape : CanonicalProcess.compatible p.process io l raw = (phases p l b raw).isSome := by
    unfold plan base at planned
    simp only [CanonicalProcess.compatible,planned]
    rfl
  rw [shape,Option.isSome_iff_exists]
  exact ⟨fun ⟨_,ran⟩ => necessary ran,sufficient planned⟩

/-- With a successful original launch and plan, the schedule condition is
necessary and sufficient for the ordinary branch even under a short write. -/
theorem ordinary_iff (entry : CanonicalEntry.run p.process.entry svc argv fs fmt = some (.ok l))
    (planned : plan p io l = some (q,b)) :
    (∃ a, JoinedCommand.run p mode svc argv fs fmt io raw = some (.ordinary a)) ↔
      Admits b l.val.cfg.cap.toNat l.val.cfg.deadline.toNat raw := by
  constructor
  · rintro ⟨a,actual⟩
    rw [JoinedCommand.run_exact] at actual
    obtain ⟨other,start,done⟩ := CanonicalProcess.ordinary_iff.mp actual
    cases Except.ok.inj (Option.some.inj (entry.symm.trans start))
    obtain ⟨⟨input,graph⟩,bound,done⟩ := Option.bind_eq_some_iff.mp done
    cases Option.some.inj (planned.symm.trans bound)
    obtain ⟨seen,reached,_⟩ := Option.bind_eq_some_iff.mp done
    exact necessary (p := p) (l := l) (b := b) (raw := raw) (seen := seen) reached
  · intro service
    obtain ⟨a,actual,_⟩ := JoinedCommand.complete (mode := mode) entry
      ((compatible_iff planned).mpr service)
    exact ⟨a,actual⟩

theorem published (entry : CanonicalEntry.run p.process.entry svc argv fs fmt = some (.ok l))
    (planned : plan p io l = some (q,b))
    (service : Admits b l.val.cfg.cap.toNat l.val.cfg.deadline.toNat raw)
    (sent : ∀ data, io (Emit.body l.val.fields.options.json) data = .delivered) :
    ∃ a, JoinedCommand.run p mode svc argv fs fmt io raw = some (.ordinary a) ∧
      a.built = b ∧ Shared p io l argv raw a ∧
      RelationModel.Complete l.val.cfg.policy l.val.fields.request a.built
        l.val.cfg.cap.toNat l.val.cfg.deadline.toNat a.reached.observed.timed.trace.clock a.reply ∧
      a.fields.witness.map (·.value) = a.reply.witness ∧
      a.bytes = CanonicalRender.bytes mode.repaired l.val.cfg.settings
        (CanonicalProcess.opts (base pin io l) a.reached.elapsed) a.request a.built a.reply ∧
      Emit.observe a.trace = some ⟨Publication.code (CanonicalProcess.opts
        (base pin io l) a.reached.elapsed) a.reply,a.bytes,ByteArray.empty⟩ ∧
      (Publication.code (CanonicalProcess.opts (base pin io l) a.reached.elapsed) a.reply ≠ 0 ↔
        MatchCLI.fails l.val.ci.rule (Publication.status a.reply.verdict) = true) := by
  obtain ⟨a,ran,agreement,same,witness,result,code⟩ := JoinedCommand.delivered (mode := mode)
    entry ((compatible_iff planned).mpr service) sent
  have facts := same
  obtain ⟨_,bound,_,semantics,_⟩ := facts
  have graph := congrArg Prod.snd (Option.some.inj (bound.symm.trans planned))
  exact ⟨a,ran,graph,same,semantics.measured.original,witness,agreement.bytes,result,code⟩

end RegexRel.SourceRelation.Checked.CommandSchedule
