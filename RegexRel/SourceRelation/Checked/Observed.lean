module
public import RegexRel.SourceMatch.Fix04.Route

public import RegexRel.SourceRelation.Checked.Clock
public import RegexRel.SourceRelation.Checked.Process
public import RegexRel.SourceMatch.Trust.Preparation

/-! Successful forward relation execution with event-derived timings.
The input clock and the six input phase fields of the template context
are completely replaced. Poll tags are checked against the independently
replayable FIFO prefix. The process uses the decoded result for validation,
then renders exactly the validated reply. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Observed

open RegexAbsenceCertificate (Prepared)
open RelationModel (Request)
open SourceMatch
open RelationEvidence (Row inputFor)

def configure (ctx : Canonical.Context) (trace : Clock.Trace) : Canonical.Context :=
  {ctx with clock := trace.clock, options :=
    {ctx.options with phases := trace.phases, rendering := trace.rendering}}

def pollOf (row : Row) : Option (Clock.GuardSite × Nat) :=
  match row.elapsed, row.phase with
  | some ms, .pop => some (.head, ms)
  | some ms, .scan .. => some (.edge, ms)
  | _, _ => none

def pollsOf (trace : Clock.Trace) : List (Clock.GuardSite × Nat) :=
  trace.polls.map fun p => (p.site, Clock.millis trace.frontend.searchOrigin p.ticks)

def prepared (ctx : Canonical.Context) : Request → Option Prepared
  | .empty s =>
    (Trust.Preparation.single ctx.pin.mir ctx.cfg ctx.first s).bind Except.toOption
  | .pair k a b =>
    (Trust.Preparation.pair ctx.pin.mir ctx.cfg k a b ctx.first ctx.second).bind Except.toOption

def InRange : Request → Prop
  | .empty s => s.utf8ByteSize < 2 ^ 64
  | .pair _ a b => a.utf8ByteSize < 2 ^ 64 ∧ b.utf8ByteSize < 2 ^ 64

theorem prepared_exact (ctx : Canonical.Context) (x : Request)
    {parser : Trust.Parser.Program} {compiler : Trust.Compiler.Program}
    (parsed : Trust.Parser.decode ctx.pin.mir = some parser)
    (compiled : Trust.Compiler.decode ctx.pin.mir = some compiler) (width : InRange x) :
    prepared ctx x = Canonical.preflight ctx x := by
  cases x with
  | empty pattern =>
    rw [prepared, Trust.Preparation.single_exact parsed compiled _ _ _ width, Canonical.preflight]
    cases Parse.run ctx.cfg pattern with
    | error => rfl
    | ok tree =>
      simp only [Except.toOption, Option.bind_some]
      cases buildOne ctx.first tree <;> rfl
  | pair k a b =>
    rw [prepared, Trust.Preparation.pair_exact parsed compiled _ _ _ _ _ _ width.1 width.2,
      Canonical.preflight]
    cases parsePair ctx.cfg a b with
    | error => rfl
    | ok trees =>
      simp only [Except.toOption, Option.bind_some]
      cases buildPair k ctx.first ctx.second trees <;> rfl

structure Run (b : Prepared) where
  timed : Clock.Result b.query
  rows : List Row

/-- This interpreter consumes clock events and an independently checked
record of the reached heads and representatives. The row list is generated
outside the verifier. No result fields are read from the event stream. -/
def inspect (image : Image) (b : Prepared) (cap deadline : Nat) (events : List Clock.Event) :
    Option (Run b) := do
  let timed ← Clock.run events (execute image b.profile cap deadline)
  let i := inputFor b cap deadline timed.trace.clock
  let rows ← RelationEvidence.emit i
  if rows.filterMap pollOf = pollsOf timed.trace then
    let _ ← RelationEvidence.check i rows
    return ⟨timed, rows⟩
  else none

theorem inspect_exact {mir : String} {image : Image} {b : Prepared} {cap deadline : Nat}
    {events : List Clock.Event} {seen : Run b}
    (admitted : decode mir = some image)
    (observed : inspect image b cap deadline events = some seen) :
    events = seen.timed.trace.events ++ seen.timed.remaining ∧
    seen.timed.trace.valid = true ∧
    seen.timed.worker.after.observations = seen.timed.trace.polls.length ∧
    seen.rows.filterMap pollOf = pollsOf seen.timed.trace ∧
    execute image b.profile cap deadline seen.timed.trace.clock = some seen.timed.worker ∧
    RelationEvidence.check (inputFor b cap deadline seen.timed.trace.clock) seen.rows =
      some seen.timed.worker := by
  unfold inspect at observed
  obtain ⟨timed, clockRan, next⟩ := Option.bind_eq_some_iff.mp observed
  obtain ⟨rows, _, next⟩ := Option.bind_eq_some_iff.mp next
  split at next
  · rename_i tags
    obtain ⟨actual, checked, same⟩ := Option.bind_eq_some_iff.mp next
    cases same
    obtain ⟨prefixEq, ran, count, _, valid⟩ := Clock.run_exact clockRan
    have eq : actual = timed.worker := Option.some.inj
      ((RelationEvidence.worker_agreement admitted checked).symm.trans ran)
    subst actual
    exact ⟨prefixEq, valid, count, tags, ran, checked⟩
  · cases next

def publish (ctx : Canonical.Context) (x : Request) (b : Prepared) (seen : Run b) :
    Option Publication.Result := do
  let timed := configure ctx seen.timed.trace
  let .ok reply ← PinnedValidation.validatePrepared timed.pin.files.builtin.publicFiles.nfa b
    (beforeValidation seen.timed.worker) | none
  let bytes := Canonical.output timed x b reply
  return ⟨x,b,reply,Emit.play timed.io (Publication.script timed.options reply bytes)⟩

def run (image : Image) (ctx : Canonical.Context) (x : Request)
    (events : List Clock.Event) : Option Publication.Result := do
  let b ← prepared ctx x
  let seen ← inspect image b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat events
  publish ctx x b seen

theorem publish_exact {ctx : Canonical.Context} {image : Image} {x : Request} {b : Prepared}
    {events : List Clock.Event} {seen : Run b}
    (admitted : decode ctx.pin.mir = some image)
    (observed : inspect image b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat events = some seen) :
    publish ctx x b seen = some (Command.recorded (configure ctx seen.timed.trace) x b) := by
  obtain ⟨_, _, _, _, ran, checked⟩ := inspect_exact admitted observed
  have driver : RustSearchDriver.run b.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
      seen.timed.trace.clock = some seen.timed.worker := (RelationEvidence.check_sound checked).2.1
  have validated := validation_projects b.profile seen.timed.worker (fun word found =>
    (RelationEvidence.found_least checked found).1)
  have check := PinnedValidation.validate_prepared_exact (SourceMatch.Fix04.ProcessPin.nfa_bound ctx.pin.loaded)
    b (beforeValidation seen.timed.worker)
  rw [validated] at check
  unfold publish
  simp only [configure, check, Bind.bind, Option.bind_some, Command.recorded, Command.computed,
    Command.bodyBytes, RelationModel.evaluate, driver]
  rfl

/-- The same event-derived process result is admitted by the ordinary
command contract and has its exact verdict, least witness, direction,
delivered bytes and CI policy. Clock, frontend and service limits are
separate premises. The input event list may contain an unread suffix. -/
theorem process_complete {ctx : Canonical.Context} {image : Image} {x : Request} {b : Prepared}
    {events : List Clock.Event} {seen : Run b} {q : RegexScalarCodec.QueryInput}
    {svc : Startup.Services} {flags : List String} {fs : MatchRelG3ConfigFile.Services I S}
    {o : MatchRelG3CliEndpoint.Options} {parser : Trust.Parser.Program} {compiler : Trust.Compiler.Program}
    (admitted : decode ctx.pin.mir = some image)
    (parsed : Trust.Parser.decode ctx.pin.mir = some parser)
    (compiled : Trust.Compiler.decode ctx.pin.mir = some compiler) (width : InRange x)
    (observed : inspect image b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat events = some seen)
    (entry : Command.Entry (configure ctx seen.timed.trace) svc flags fs o x)
    (fmt : MatchRelG3CliEndpoint.Format I S)
    (read : RelationModel.parse ctx.cfg.policy x = .ok q)
    (built : RegexAbsenceCertificate.prepare ctx.first q = some b)
    (same : ctx.second = ctx.first)
    (safe : Resource.prepareCheck ctx.cfg.cap.toNat b = true)
    (sent : ∀ bytes, ctx.io (Emit.body ctx.options.json) bytes = .delivered) :
    ∃ r, run image ctx x events = some r ∧
      Process.fromCapture (configure ctx seen.timed.trace) svc (flags ++ Startup.suffix x) fs fmt =
        some (.analyzed r) ∧
      Qualified (configure ctx seen.timed.trace) x q b r ∧
      RelationEvidence.check (inputFor b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat seen.timed.trace.clock)
        seen.rows = some seen.timed.worker ∧
      r.reply = RustNfaBackend.project b.profile seen.timed.worker := by
  let timed := configure ctx seen.timed.trace
  have room := Resource.prepare_check_implies_room timed b safe
  have ready : prepared ctx x = some b := (prepared_exact ctx x parsed compiled width).trans
    (Canonical.prepared_execution (ctx := ctx) same read built room).1
  have executed := Command.invoke_exact entry fmt same read built room
  have qualified := (canonical_process_source_iff entry fmt same read built room (sent _) _).mp executed
  obtain ⟨_, _, _, _, _, checked⟩ := inspect_exact admitted observed
  have driver : RustSearchDriver.run b.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
      seen.timed.trace.clock = some seen.timed.worker := (RelationEvidence.check_sound checked).2.1
  refine ⟨Command.recorded timed x b, ?_, ?_, qualified, checked, ?_⟩
  · rw [run, ready]
    simp only [Bind.bind, Option.bind_some, observed]
    exact publish_exact admitted observed
  · exact (Process.from_capture_exact (ctx := timed) admitted _ _ _ _).trans executed
  · simp [Command.recorded, Command.computed, timed, configure, RelationModel.evaluate, driver]

end RegexRel.SourceRelation.Checked.Observed
