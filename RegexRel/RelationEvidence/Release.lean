module

public import RegexRel.RelationEvidence.Wire

/-! Connecting independently accepted evidence to an interpreted process.
The command, clock events, two pinned captures, declared grammar revision,
limits and delivery service are external. There is no process outcome,
worker agreement, language verdict, or time total among the hypotheses. -/

@[expose] public section
namespace RegexRel.RelationEvidence

open SourceRelation SourceRelation.Checked
open RegexAbsenceCertificate (Prepared)
open SourceMatch

/-- An accepted event-bound envelope supplies the exploration itself.
The returned process is qualified on the original request. Its publication,
the external transcript, the bounded byte reader and the first resource stop
are projections of that one exploration. A resource stop carries no verdict. -/
theorem certified_process {ctx : Canonical.Context} {context : Context} {image : Image}
    {b : Prepared} {events : List Clock.Event} {timed : Clock.Result b.query}
    {record : Schema.Envelope (List Row)} {q : RegexScalarCodec.QueryInput}
    {svc : Startup.Services} {flags : List String} {fs : MatchRelG3ConfigFile.Services I S}
    {o : MatchRelG3CliEndpoint.Options} {parser : Trust.Parser.Program} {compiler : Trust.Compiler.Program}
    (admitted : decode ctx.pin.mir = some image)
    (parsed : Trust.Parser.decode ctx.pin.mir = some parser)
    (compiled : Trust.Compiler.decode ctx.pin.mir = some compiler)
    (width : Observed.InRange context.request)
    (policy : context.policy = ctx.cfg.policy) (sizing : context.byteSize = Wire.measured)
    (accepted : checkTimed context b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat events record = some timed)
    (entry : Command.Entry (Observed.configure ctx timed.trace) svc flags fs o context.request)
    (fmt : MatchRelG3CliEndpoint.Format I S)
    (read : RelationModel.parse ctx.cfg.policy context.request = .ok q)
    (built : RegexAbsenceCertificate.prepare ctx.first q = some b)
    (same : ctx.second = ctx.first)
    (safe : SourceRelation.Resource.prepareCheck ctx.cfg.cap.toNat b = true)
    (sent : ∀ bytes, ctx.io (Emit.body ctx.options.json) bytes = .delivered) :
    let cap := ctx.cfg.cap.toNat
    let deadline := ctx.cfg.deadline.toNat
    let i := inputFor b cap deadline timed.trace.clock
    let env := Observed.configure ctx timed.trace
    ∃ r, Observed.run image ctx context.request events = some r ∧
      Checked.Process.fromCapture env svc (flags ++ Startup.suffix context.request) fs fmt =
        some (.analyzed r) ∧
      Qualified env context.request q b r ∧
      r.reply = RustNfaBackend.project b.profile timed.worker ∧
      checkDelivery context ctx.options b cap deadline events record = Emit.observe r.trace ∧
      Wire.readFile context i ⟨(Wire.encode record.header record.payload).toArray⟩ = some timed.worker ∧
      (Stop.timedOut timed.worker.reason = true →
        0 < timed.worker.after.observations ∧
        (∀ k, k < timed.worker.after.observations - 1 → timed.trace.clock k < deadline) ∧
        deadline ≤ timed.trace.clock (timed.worker.after.observations - 1) ∧
        r.reply.verdict = none ∧ ¬RelationModel.Fit b.profile cap deadline timed.trace.clock) ∧
      (∀ parent rest, timed.worker.reason = .stateLimit parent rest →
        timed.worker.after.store.nodes.length = cap ∧ timed.worker.after.store.visited.length = cap + 1 ∧
        (∀ k, k < timed.worker.after.observations → timed.trace.clock k < deadline) ∧
        r.reply.verdict = none ∧ ¬RelationModel.Fit b.profile cap deadline timed.trace.clock) := by
  obtain ⟨bound, inspected⟩ := (timed_iff_inspected admitted).mp accepted
  obtain ⟨r, ran, invoked, qualified, checked, projected⟩ :=
    Observed.process_complete admitted parsed compiled width inspected entry fmt read built same safe sent
  refine ⟨r, ran, invoked, qualified, projected, ?_, ?_, ?_, ?_⟩
  · rw [qualified.delivered, projected]
    simp only [checkDelivery, accepted, Bind.bind, Option.bind_some, policy, Observed.configure,
      Canonical.output]
    rfl
  · obtain ⟨header, _, measured, bytes, count, rows, _⟩ := bound
    rw [header]
    rw [measured] at bytes
    simp only [expected, sizing] at bytes
    rw [count] at rows
    exact Wire.file_complete checked rows bytes
  · intro timeout
    rw [projected]
    exact first_deadline checked timeout
  · intro parent rest refusal
    rw [projected]
    obtain ⟨full, pending, _, timely, absent, lacks⟩ := first_refusal checked refusal
    exact ⟨full, pending, timely, absent, lacks⟩

end RegexRel.RelationEvidence
