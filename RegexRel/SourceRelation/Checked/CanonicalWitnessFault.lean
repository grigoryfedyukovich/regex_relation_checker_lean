module

public import RegexRel.SourceRelation.Checked.CanonicalFailures

/-! A testable internal-error continuation with an explicit witness fault.
The worker and checked draft constructor still run on the selected graphs.
Only the witness string is replaced. The failed validator reaches its
start read and stderr writer without a validation elapsed or render call. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.CanonicalWitnessFault

open SourceMatch
open Resource.LiveStorage (Policy)
open RelationEvidence
open MatchRelG3CliEndpoint (Format)
open MatchRelG3ConfigFile (Services)

structure Program (pin : Canonical.Capture) where
  entry : CanonicalEntry.Program pin
  dispatch : DispatchRoute.Image pin.mir entry.command.cli
  validator : OriginalValidation.Image pin.mir

def load (entry : CanonicalEntry.Program pin) : Option (Program pin) := do
  return ⟨entry, ← DispatchRoute.decode pin.mir entry.command.cli,
    ← OriginalValidation.decode pin.mir⟩

structure SearchClock where
  frontend : Clock.Prefix
  polls : List Clock.Poll

def SearchClock.observation (t : SearchClock) :=
  Clock.supply t.frontend.searchOrigin t.polls

/-- The trace stops at the validation origin. The failed validation does
not read an elapsed clock or render a successful report. -/
def read (events : List Clock.Event) : Option SearchClock := do
  guard (decide ((events.map Clock.Event.ticks).Pairwise (· ≤ ·)))
  let (frontend, afterPrefix) ← Clock.readPrefix events
  let (polls, afterPolls) := Clock.readPolls afterPrefix
  let (_, afterWorker) ← Clock.readEvent .foundEnd afterPolls
  let (_, afterExtract) ← Clock.readSpan .extractStart .extractEnd afterWorker
  let (_, rest) ← Clock.readEvent .validateStart afterExtract
  guard rest.isEmpty
  return ⟨frontend,polls⟩

structure Fault where
  sourceWord : String
  rejectedWord : String
  message : String

def findFault (p : Program pin) (policy : Policy) (l : SourceDelivery.Launch)
    (events : List Clock.Event) (alter : String → String) : Option Fault := do
  let ctx := SourceDelivery.base pin Emit.good l
  let x := l.val.fields.request
  let (_, built, _) ← QualifiedProcess.automatic ctx p.entry.command.pipeline policy x
  let time ← read events
  let cap := ctx.cfg.cap.toNat
  let deadline := ctx.cfg.deadline.toNat
  let report ← Pipeline.workers p.entry.command.pipeline built.query built.profile cap deadline time.observation
  guard (report.after.observations == time.polls.length)
  let rows ← RelationEvidence.emit (inputFor built cap deadline time.observation)
  let polls := time.polls.map fun poll => (poll.site, Clock.millis time.frontend.searchOrigin poll.ticks)
  guard (rows.filterMap Observed.pollOf == polls)
  let code := p.dispatch.receiver.calls
  let calls ← CanonicalEntry.dispatch p.entry p.dispatch l
  guard (decide (calls.1.arguments = CallRoute.operands x))
  let draft ← CallRoute.draft code (WitnessReplay.allowance cap) report
  let original ← draft.witness
  let changed := alter original
  let validated ← OriginalValidation.execute p.validator built {draft with witness := some changed}
  let .error _ := validated.result | none
  let returned ← CallRoute.unwind code x validated.result
  let .invalidWitness invalid ← CallRoute.resume code returned | none
  let message ← validated.diagnostic
  return ⟨original,invalid,message⟩

def Fault.frame (f : Fault) (argv : List String) : ByteArray :=
  TextOut.diagnosticBytes (MatchRelG3Diagnostic.debugArgs argv) (.internal f.message)

def Fault.trace (f : Fault) (program : Delivery.Program cli)
    (argv : List String) (io : Emit.Service) : Emit.Trace :=
  Emit.play io (Delivery.invalid program (MatchRelG3Diagnostic.debugArgs argv) f.message)

def run (p : Program pin) (svc : Startup.Services) (argv : List String) (fs : Services I S)
    (fmt : Format I S) (policy : Policy) (events : List Clock.Event)
    (alter : String → String) (io : Emit.Service) : Option (Fault × Emit.Trace) := do
  let .ok l ← CanonicalEntry.run p.entry svc argv fs fmt | none
  let fault ← findFault p policy l events alter
  return (fault,fault.trace p.entry.command.delivery argv io)

theorem seen (program : Delivery.Program cli) (argv : List String) (io : Emit.Service) (f : Fault) :
    Delivery.seen (f.trace program argv io) = Delivery.commit false 3 (f.frame argv)
      (io .diagnostic (f.frame argv)) :=
  Delivery.invalid_committed program _ _ io

theorem order (program : Delivery.Program cli) (argv : List String) (io : Emit.Service) (f : Fault) :
    (f.trace program argv io).events =
      [(.analyze,.delivered),(.debugArgs,.delivered),(.write .diagnostic (f.frame argv),
        io .diagnostic (f.frame argv))] := by
  unfold Fault.trace
  rw [Delivery.invalid,program.checked]
  change (Emit.play io (.step .analyze fun _ => .step .debugArgs fun _ =>
    Emit.reject 3 (f.frame argv))).events = _
  cases r : io .diagnostic (f.frame argv) <;>
    simp [Emit.play,Emit.response,Emit.reject,Emit.Trace.push,Emit.Receipt.fault,r]

theorem issued {p : Program pin} {svc : Startup.Services} {argv : List String}
    {fs : Services I S} {fmt : Format I S} {policy : Policy} {events : List Clock.Event}
    {alter : String → String} {io : Emit.Service} {f : Fault} {trace : Emit.Trace}
    (ok : run p svc argv fs fmt policy events alter io = some (f,trace)) :
    ∃ l, CanonicalEntry.run p.entry svc argv fs fmt = some (.ok l) ∧
      findFault p policy l events alter = some f ∧
      Delivery.seen trace = Delivery.commit false 3 (f.frame argv) (io .diagnostic (f.frame argv)) := by
  obtain ⟨entry,start,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases entry with
  | error => contradiction
  | ok l =>
    obtain ⟨out,failed,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    exact ⟨l,start,failed,seen ..⟩

end RegexRel.SourceRelation.Checked.CanonicalWitnessFault
