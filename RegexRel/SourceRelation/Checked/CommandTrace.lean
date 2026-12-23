module

public import RegexRel.SourceRelation.Checked.BudgetedOutput
public import RegexRel.SourceRelation.Checked.Entry
public import RegexRel.SourceRelation.Checked.ClockSites
public import RegexRel.SourceRelation.Checked.RenderSites
public import RegexRel.SourceRelation.Checked.Delivery

/-! Produce a process and certificate together. The producer calls the
owned workers. Its evidence file records the independently replayable
FIFO steps and binds the actual clock sites. The consumer uses no worker. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.RenderSites

/-- The 4.1 reference formatter is used for the legacy comparison lemmas.
Its timing-slot controls are abstract. Fix 04 publication consumes the
separate append and show-statistics branches from the checked image. -/
def Program04.reference (p : Program04) : Program :=
  ⟨p.selector,p.choose,p.json,{ p.text with
    stats := canonical.text.stats
    unknown := canonical.text.unknown
    placeholder := canonical.text.placeholder
    backwards := canonical.text.backwards }⟩

theorem Image04.reference_exact {cli : String} (im : Image04 cli) :
    im.program.reference = canonical := by
  rw [im.exactCode]
  rfl

end RegexRel.SourceRelation.Checked.RenderSites

namespace RegexRel.SourceRelation.Checked.CommandTrace

open SourceMatch RelationEvidence
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open RelationModel (Request)
open Resource.LiveStorage (Policy)

structure Program (pin : Canonical.Capture) where
  cli : String
  identical : pin.files.builtin.publicFiles.cli = cli.toUTF8
  pipeline : Pipeline.Program pin.mir
  entry : Entry.Program
  loaded : Entry.decode cli = some entry
  clock : ClockSites.Program
  sites : ClockSites.decode pin.mir cli = some clock
  render : RenderSites.Program
  physical : RenderSites.Image04 cli
  text : render = RenderSites.canonical
  delivery : Delivery.Program cli

def load (pin : Canonical.Capture) (cli : String) : Option (Program pin) := do
  if h : pin.files.builtin.publicFiles.cli = cli.toUTF8 then
    let pipeline ← Pipeline.load pin.mir
    let delivery ← Delivery.decode cli
    match a : Entry.decode cli with
    | none => none
    | some entry =>
      match c : ClockSites.decode pin.mir cli with
      | none => none
      | some clock =>
        let actual ← RenderSites.decode04 cli
        return ⟨cli,h,pipeline,entry,a,clock,c,actual.program.reference,actual,
          actual.reference_exact,delivery⟩
  else none

variable {ctx : Canonical.Context} {program : Program ctx.pin}
  {p : Policy} {x : Request} {q : QueryInput} {b : Prepared}
  {context : Context} {file : ByteArray} {events : List Clock.Event} {out : MatchCLI.Process}
  {raw : List ClockSites.Reading} {seen : Observed.Run b}

/-- The worker supplies the report. Its observation count, origin, terminal
read and every poll site are cross-checked before any output is issued. -/
def observe (ctx : Canonical.Context) (program : Program ctx.pin) (b : Prepared)
    (events : List Clock.Event) : Option (Observed.Run b) := do
  let cap := ctx.cfg.cap.toNat
  let deadline := ctx.cfg.deadline.toNat
  let timed ← Clock.run events (Pipeline.workers program.pipeline b.query b.profile cap deadline)
  let i := inputFor b cap deadline timed.trace.clock
  let rows ← RelationEvidence.emit i
  if rows.filterMap Observed.pollOf = Observed.pollsOf timed.trace then
    let _ ← RelationEvidence.check i rows
    return ⟨timed,rows⟩
  else none

theorem observe_exact (planned : BudgetedOutput.plan ctx program.pipeline p x = some (q,b)) :
    observe ctx program b events =
      Observed.inspect program.pipeline.base.image b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat events := by
  have safe := (QualifiedProcess.prepared (BudgetedOutput.ready planned)).2.2.1
  have eq : Pipeline.workers program.pipeline b.query b.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat =
      Checked.execute program.pipeline.base.image b.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat :=
    funext fun _ => Pipeline.workers_agree _ _ _ _ _ safe
  simp only [observe,Observed.inspect,eq]

structure Packet where
  file : ByteArray
  clock : Clock.Trace
  frame : ByteArray
  result : Publication.Result

def Packet.proposed (packet : Packet) (opts : Publication.Options) : MatchCLI.Process :=
  ⟨Publication.code opts packet.result.reply,packet.frame,ByteArray.empty⟩

def issue (ctx : Canonical.Context) (program : Program ctx.pin) (context : Context)
    (b : Prepared) (seen : Observed.Run b) : Option Packet := do
  let cap := ctx.cfg.cap.toNat
  let deadline := ctx.cfg.deadline.toNat
  let env ← ClockSites.configure program.clock ctx context.request seen.timed.trace
  let .ok reply ← WitnessReplay.validateRun program.pipeline.validator b cap seen.timed.worker | none
  let bytes ← RenderSites.checkedFrame program.render ctx.cfg.policy cap deadline env.options
    context.request b reply 0 (MatchJSON.sum env.options.phases 0)
  let trace := Emit.play ctx.io (Delivery.script program.delivery env.options reply bytes)
  return ⟨BudgetedOutput.bytes ctx context b seen,seen.timed.trace,bytes,⟨context.request,b,reply,trace⟩⟩

def packet (ctx : Canonical.Context) (context : Context) (b : Prepared) (seen : Observed.Run b) : Packet :=
  let env := Observed.configure ctx seen.timed.trace
  let reply := RustNfaBackend.project b.profile seen.timed.worker
  let bytes := Canonical.output env context.request b reply
  ⟨BudgetedOutput.bytes ctx context b seen,seen.timed.trace,bytes,
    ⟨context.request,b,reply,Emit.play ctx.io (Publication.script env.options reply bytes)⟩⟩

theorem issue_exact
    (ran : Observed.inspect program.pipeline.base.image b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
      events = some seen) :
    issue ctx program context b seen = some (packet ctx context b seen) := by
  obtain ⟨_,valid,_,_,executed,_⟩ := Observed.inspect_exact program.pipeline.base.worker ran
  have configured := ClockSites.configure_exact program.sites ctx context.request seen.timed.trace valid
  have verified := WitnessReplay.validate_run_projects program.pipeline.validator b
    program.pipeline.base.worker ctx.accepted.2.2 executed
  let env := Observed.configure ctx seen.timed.trace
  have rendered := RenderSites.checked_frame_exact program.text ctx.cfg.policy ctx.cfg.cap.toNat
    ctx.cfg.deadline.toNat env.options context.request b (RustNfaBackend.project b.profile seen.timed.worker)
    0 (MatchJSON.sum env.options.phases 0) (Clock.valid_clock _ valid).2
  dsimp only [env] at rendered
  simp only [issue,configured,Bind.bind,Option.bind_some,verified,rendered,Delivery.script_exact]
  rfl

/-- Reject incomplete clock consumption and oversized evidence before
running the final service. The frame capacity comes from the inputs. -/
def produce (ctx : Canonical.Context) (program : Program ctx.pin) (p : Policy) (context : Context)
    (events : List Clock.Event) : Option Packet := do
  let (_,b) ← BudgetedOutput.plan ctx program.pipeline p context.request
  let seen ← observe ctx program b events
  if seen.timed.remaining = [] ∧ seen.rows.length ≤ context.limits.records ∧
      (BudgetedOutput.bytes ctx context b seen).size ≤ context.limits.bytes then
    issue ctx program context b seen
  else none

variable {pk : Packet}

theorem produce_iff :
    produce ctx program p context events = some pk ↔
    ∃ input, ∃ graph : Prepared, ∃ actual : Observed.Run graph,
      BudgetedOutput.plan ctx program.pipeline p context.request = some (input,graph) ∧
      Observed.inspect program.pipeline.base.image graph ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
        events = some actual ∧ actual.timed.remaining = [] ∧ BudgetedOutput.Fits ctx context graph actual ∧
      pk = packet ctx context graph actual := by
  unfold produce
  constructor
  · intro ok
    obtain ⟨⟨a,g⟩,planned,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨run,ran,ok⟩ := Option.bind_eq_some_iff.mp ok
    rw [observe_exact (program := program) planned] at ran
    split at ok
    · rename_i limits
      exact ⟨a,g,run,planned,ran,limits.1,limits.2,Option.some.inj (ok.symm.trans (issue_exact ran))⟩
    · contradiction
  · rintro ⟨a,g,actual,planned,ran,done,fit,rfl⟩
    simp only [planned,Bind.bind,Option.bind_some,observe_exact (program := program) planned,ran,
      done,fit.1,fit.2,and_self,↓reduceIte]
    exact issue_exact ran

theorem issued (policy : context.policy = ctx.cfg.policy)
    (b : Prepared) (seen : Observed.Run b) :
    (packet ctx context b seen).proposed ctx.options =
      BudgetedOutput.process ctx context b seen := by
  simp only [Packet.proposed,packet,BudgetedOutput.process,policy]
  rfl

/-- Actual clock records include the origin field. The producer and reader
check these fields separately and then share only the raw inputs. -/
def run (ctx : Canonical.Context) (program : Program ctx.pin) (p : Policy)
    (context : Context) (raw : List ClockSites.Reading) : Option Packet := do
  let events ← ClockSites.decodeEvents program.clock context.request ctx.options.json raw
  produce ctx program p context events

def verify (ctx : Canonical.Context) (program : Program ctx.pin) (p : Policy)
    (context : Context) (raw : List ClockSites.Reading) (file : ByteArray) :
    Option MatchCLI.Process := do
  let events ← ClockSites.decodeEvents program.clock context.request ctx.options.json raw
  BudgetedOutput.inspect ctx program.pipeline p context events file

theorem producer_consumer (policy : context.policy = ctx.cfg.policy)
    (sizing : context.byteSize = Wire.measured) :
    verify ctx program p context raw file = some out ↔
      ∃ result, run ctx program p context raw = some result ∧
        file = result.file ∧ out = result.proposed ctx.options := by
  unfold verify run
  constructor
  · intro ok
    obtain ⟨ev,decoded,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨a,g,actual,made,ran,done,fit,bytes,answer⟩ := BudgetedOutput.extract ok
    refine ⟨packet ctx context g actual,Option.bind_eq_some_iff.mpr
      ⟨ev,decoded,produce_iff.mpr ⟨a,g,actual,made,ran,done,fit,rfl⟩⟩,bytes,?_⟩
    exact answer.trans (issued policy g actual).symm
  · rintro ⟨result,ok,bytes,answer⟩
    obtain ⟨ev,decoded,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨a,g,actual,made,ran,done,fit,rfl⟩ := produce_iff.mp ok
    apply Option.bind_eq_some_iff.mpr
    refine ⟨ev,decoded,?_⟩
    rw [bytes,answer,issued policy]
    exact BudgetedOutput.complete sizing made ran done fit

theorem unique (policy : context.policy = ctx.cfg.policy)
    (sizing : context.byteSize = Wire.measured) {other : ByteArray} {y : MatchCLI.Process}
    (left : verify ctx program p context raw file = some out)
    (right : verify ctx program p context raw other = some y) : file = other ∧ out = y := by
  obtain ⟨a,l,h,g⟩ := (producer_consumer policy sizing).mp left
  obtain ⟨b,r,h',g'⟩ := (producer_consumer policy sizing).mp right
  cases l.symm.trans r
  exact ⟨h.trans h'.symm,g.trans g'.symm⟩

/-- The exact service outcome for the frame actually attempted suffices.
No universal successful-write hypothesis is used for this equivalence. -/
theorem delivered_iff (ok : run ctx program p context raw = some pk) :
    Emit.observe pk.result.trace = some (pk.proposed ctx.options) ↔
      (ctx.io (Emit.body ctx.options.json) pk.frame).fault = none ∧
      (ctx.io (Emit.body ctx.options.json) pk.frame).bytes pk.frame = pk.frame := by
  obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨a,g,actual,_,_,_,_,rfl⟩ := produce_iff.mp made
  let env := Observed.configure ctx actual.timed.trace
  let reply := RustNfaBackend.project g.profile actual.timed.worker
  have h := Delivery.delivered_iff program.delivery env.options reply
    (Canonical.output env context.request g reply) ctx.io
  rw [Delivery.script_exact] at h
  exact h

theorem clock_exact (ok : run ctx program p context raw = some pk) :
    raw = ClockSites.readings pk.clock ∧ pk.clock.valid = true ∧
    MatchJSON.Fits128 pk.clock.phases pk.clock.rendering := by
  obtain ⟨ev,decoded,made⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨a,g,actual,_,ran,done,_,rfl⟩ := produce_iff.mp made
  obtain ⟨consumed,valid,_⟩ := Observed.inspect_exact program.pipeline.base.worker ran
  rw [done,List.append_nil] at consumed
  rw [consumed] at decoded
  exact ⟨(ClockSites.decodeEvents_trace program.sites _ _ _ _ valid).mp decoded,
    valid,(Clock.valid_clock _ valid).2⟩

theorem raw_unique {other : List ClockSites.Reading}
    (a : run ctx program p context raw = some pk)
    (b : run ctx program p context other = some pk) : raw = other :=
  (clock_exact a).1.trans (clock_exact b).1.symm

/-- A receipt alone contains enough information to compare the language
decision, both output channels and the checked capacity for its frame. -/
theorem publication_bound (policy : context.policy = ctx.cfg.policy)
    (ok : run ctx program p context raw = some pk) :
    ∃ input graph, BudgetedOutput.plan ctx program.pipeline p context.request = some (input,graph) ∧
      pk.result.built = graph ∧ pk.result.request = context.request ∧
      BudgetedOutput.Covered ctx p context.request input graph pk.frame.size pk.result.reply := by
  obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨a,g,actual,planned,ran,_,_,rfl⟩ := produce_iff.mp made
  have fit := BudgetedOutput.covers policy planned ran
  simp only [BudgetedOutput.process,policy] at fit
  exact ⟨a,g,planned,rfl,rfl,fit⟩

theorem recorded (planned : BudgetedOutput.plan ctx program.pipeline p context.request = some (q,b))
    (ran : Observed.inspect program.pipeline.base.image b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
      events = some seen) :
    Observed.run program.pipeline.base.image (QualifiedProcess.allocate ctx q) context.request events =
      some (packet ctx context b seen).result := by
  let env := QualifiedProcess.allocate ctx q
  have ready := BudgetedOutput.ready planned
  obtain ⟨parsed,built,_,covered,_⟩ := QualifiedProcess.prepared ready
  have prep : Observed.prepared env context.request = some b :=
    (Observed.prepared_exact env _ program.pipeline.base.frontend.grammar.parsed
      program.pipeline.base.frontend.compiled covered.source).trans
      (Canonical.prepared_execution (ctx := env) rfl parsed built (QualifiedProcess.room ready)).1
  have run' : Observed.inspect program.pipeline.base.image b env.cfg.cap.toNat env.cfg.deadline.toNat
      events = some seen := ran
  have pub := Observed.publish_exact (ctx := env) (x := context.request) program.pipeline.base.worker run'
  have driver := (RelationEvidence.check_sound
    (Observed.inspect_exact program.pipeline.base.worker ran).2.2.2.2.2).2.1
  change RustSearchDriver.run b.profile env.cfg.cap.toNat env.cfg.deadline.toNat
    seen.timed.trace.clock = some seen.timed.worker at driver
  change Observed.run _ env _ _ = _
  simp only [Observed.run,prep,Bind.bind,Option.bind_some,run',pub,
    Command.recorded,Command.computed,Command.bodyBytes,RelationModel.evaluate,Observed.configure,driver]
  rfl

/-! Candidate guard for compact output. The pinned implementation is still
represented by Publication.frame. This change is exercised separately. -/
namespace Guard

open RustNfaBackend (BackendReport)

def frame (p : RegexSourceLanguage.Policy) (cap deadline : Nat) (opts : Publication.Options)
    (x : Request) (b : Prepared) (r : BackendReport) : ByteArray :=
  if opts.json || opts.stats || r.verdict.isNone then
    Publication.frame p cap deadline opts x b r
  else (String.ofList (Rendering.heading x r)).toUTF8

variable {pol : RegexSourceLanguage.Policy} {cap deadline : Nat} {opts : Publication.Options}
  {r : BackendReport}

theorem preserved (showing : opts.json || opts.stats || r.verdict.isNone) :
    frame pol cap deadline opts x b r = Publication.frame pol cap deadline opts x b r :=
  ite_eq_left showing

theorem compact (text : opts.json = false) (plain : opts.stats = false)
    (known : r.verdict.isSome = true) :
    frame pol cap deadline opts x b r = (String.ofList (Rendering.heading x r)).toUTF8 := by
  have done : r.verdict.isNone = false := by cases v : r.verdict <;> simp_all
  simp [frame,text,plain,done]

theorem unchanged_iff (text : opts.json = false) (plain : opts.stats = false)
    (known : r.verdict.isSome = true) :
    Publication.frame pol cap deadline opts x b r = frame pol cap deadline opts x b r ↔
    MatchText.Absent MatchText.slot (Rendering.heading x r) := by
  rw [compact text plain known,Publication.frame,Rendering.bytes,text,plain]
  simp only [Bool.false_eq_true,↓reduceIte]
  apply (MatchCLI.utf_inj _ _).trans
  exact Rendering.compact _ _ _ _ _ _ known

end Guard
end RegexRel.SourceRelation.Checked.CommandTrace
