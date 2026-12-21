module

public import RegexRel.SourceRelation.Checked.PinDelta
public import RegexRel.RelationEvidence.ProcessAgreement

/-! Stop both executions at the validated report, before formatting or
writing. The producer executes the two workers. The receiver consumes
bounded rows with the independent checker. Both recover the same draft
even if the selected renderer or output device subsequently fails. -/
@[expose] public section
namespace RegexRel.SourceRelation.Checked.RouteEnvelope

open SourceMatch RelationEvidence
open Resource.LiveStorage (Policy)
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open CommandTrace (Program Packet)

structure Draft where
  file : ByteArray
  clock : Clock.Trace
  request : RelationModel.Request
  built : Prepared
  reply : RustNfaBackend.BackendReport

def erase (pk : Packet) : Draft :=
  ⟨pk.file,pk.clock,pk.result.request,pk.result.built,pk.result.reply⟩

def summarize (ctx : Canonical.Context) (c : Context) (b : Prepared) (s : Observed.Run b) : Draft :=
  ⟨BudgetedOutput.bytes ctx c b s,s.timed.trace,c.request,b,
    RustNfaBackend.project b.profile s.timed.worker⟩

variable {ctx : Canonical.Context} {pg : Program ctx.pin} {p : Policy} {c : Context}
    {raw : List ClockSites.Reading} {file : ByteArray} {events : List Clock.Event}
    {q : QueryInput} {b : Prepared} {s : Observed.Run b} {d : Draft}

/-- Validate on the actual operands and keep the generated file. -/
def finish (ctx : Canonical.Context) (pg : Program ctx.pin) (c : Context) (b : Prepared)
    (s : Observed.Run b) : Option Draft := do
  if s.timed.remaining = [] ∧ s.rows.length ≤ c.limits.records ∧
      (BudgetedOutput.bytes ctx c b s).size ≤ c.limits.bytes then
    let .ok r ← WitnessReplay.validateRun pg.pipeline.validator b ctx.cfg.cap.toNat s.timed.worker
      | none
    return ⟨BudgetedOutput.bytes ctx c b s,s.timed.trace,c.request,b,r⟩
  else none

theorem finish_iff (ran : Observed.inspect pg.pipeline.base.image b ctx.cfg.cap.toNat
    ctx.cfg.deadline.toNat events = some s) :
    finish ctx pg c b s = some d ↔ s.timed.remaining = [] ∧ BudgetedOutput.Fits ctx c b s ∧
      d = summarize ctx c b s := by
  have executed := (Observed.inspect_exact pg.pipeline.base.worker ran).2.2.2.2.1
  have validated := WitnessReplay.validate_run_projects pg.pipeline.validator b
    pg.pipeline.base.worker ctx.accepted.2.2 executed
  unfold finish
  split
  · rename_i h
    simp only [validated,Bind.bind,Option.bind_some,pure,Option.some.injEq]
    exact ⟨fun e => ⟨h.1,h.2,e.symm⟩,fun e => e.2.2.symm⟩
  · rename_i h
    exact ⟨fun e => (nomatch e),fun e => (h ⟨e.1,e.2.1⟩).elim⟩

def produce (ctx : Canonical.Context) (pg : Program ctx.pin) (p : Policy) (c : Context)
    (raw : List ClockSites.Reading) : Option Draft := do
  let events ← ClockSites.decodeEvents pg.clock c.request ctx.options.json raw
  let (_,b) ← BudgetedOutput.plan ctx pg.pipeline p c.request
  let seen ← CommandTrace.observe ctx pg b events
  finish ctx pg c b seen

theorem produce_iff :
    produce ctx pg p c raw = some d ↔
      ∃ pk, CommandTrace.run ctx pg p c raw = some pk ∧ d = erase pk := by
  constructor
  · intro ok
    obtain ⟨ev,clock,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨q,b⟩,plan,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨seen,ran,last⟩ := Option.bind_eq_some_iff.mp ok
    rw [CommandTrace.observe_exact (program := pg) plan] at ran
    obtain ⟨done,fit,rfl⟩ := (finish_iff (pg := pg) ran).mp last
    exact ⟨CommandTrace.packet ctx c b seen,Option.bind_eq_some_iff.mpr
      ⟨ev,clock,CommandTrace.produce_iff.mpr ⟨q,b,seen,plan,ran,done,fit,rfl⟩⟩,rfl⟩
  · rintro ⟨pk,ok,rfl⟩
    obtain ⟨ev,clock,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨q,b,seen,plan,ran,done,fit,rfl⟩ := CommandTrace.produce_iff.mp ok
    simp only [produce,clock,Bind.bind,Option.bind_some,plan,
      CommandTrace.observe_exact (program := pg) plan,ran]
    exact (finish_iff (pg := pg) ran).mpr ⟨done,fit,rfl⟩

/-- Only local checker operations enter the reader. Require exhaustion
of both the byte file and the separately supplied observations. -/
def recover (ctx : Canonical.Context) (c : Context) (b : Prepared) (events : List Clock.Event)
    (file : ByteArray) : Option (Observed.Run b) := do
  let cap := ctx.cfg.cap.toNat
  let dl := ctx.cfg.deadline.toNat
  let record ← SourceProcess.readTrace c b cap dl events file
  let timed ← checkTimed c b cap dl events record
  if timed.remaining = [] then some ⟨timed,record.payload⟩ else none

theorem recover_sound (pg : Program ctx.pin) (ok : recover ctx c b events file = some s) :
    Observed.inspect pg.pipeline.base.image b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat events =
      some s ∧ s.timed.remaining = [] ∧ BudgetedOutput.Fits ctx c b s ∧
      file = BudgetedOutput.bytes ctx c b s := by
  obtain ⟨record,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨timed,checked,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · rename_i done
    cases ok
    have ran := ((timed_iff_inspected pg.pipeline.base.worker).mp checked).2
    have eventsEq := (Observed.inspect_exact pg.pipeline.base.worker ran).1
    dsimp only at eventsEq
    rw [done,List.append_nil] at eventsEq
    rw [eventsEq,SourceProcess.readTrace_events] at read
    exact ⟨ran,done,(BudgetedOutput.wire_iff (program := pg.pipeline) (ctx := ctx) ran).mp
      (SourceProcess.checked_file read checked)⟩
  · contradiction

theorem recover_complete (sizing : c.byteSize = Wire.measured)
    (plan : BudgetedOutput.plan ctx pg.pipeline p c.request = some (q,b))
    (ran : Observed.inspect pg.pipeline.base.image b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
      events = some s) (done : s.timed.remaining = []) (fit : BudgetedOutput.Fits ctx c b s) :
    recover ctx c b events (BudgetedOutput.bytes ctx c b s) = some s := by
  have ok := BudgetedOutput.complete sizing plan ran done fit
  unfold BudgetedOutput.read at ok
  obtain ⟨⟨query,graph⟩,h,consume⟩ := Option.bind_eq_some_iff.mp ok
  cases h.symm.trans plan
  obtain ⟨record,read,next⟩ := Option.bind_eq_some_iff.mp consume
  obtain ⟨timed,checked,last⟩ := Option.bind_eq_some_iff.mp next
  have seen := ((timed_iff_inspected pg.pipeline.base.worker).mp checked).2
  cases ran.symm.trans seen
  change timed.remaining = [] at done
  simp only [recover,read,Bind.bind,Option.bind_some,checked,done,↓reduceIte]

def inspect (ctx : Canonical.Context) (pg : Program ctx.pin) (p : Policy) (c : Context)
    (raw : List ClockSites.Reading) (file : ByteArray) : Option Draft := do
  let events ← ClockSites.decodeEvents pg.clock c.request ctx.options.json raw
  let (_,b) ← BudgetedOutput.plan ctx pg.pipeline p c.request
  let seen ← recover ctx c b events file
  return ⟨file,seen.timed.trace,c.request,b,RustNfaBackend.project b.profile seen.timed.worker⟩

theorem inspect_iff (sizing : c.byteSize = Wire.measured) :
    inspect ctx pg p c raw file = some d ↔ produce ctx pg p c raw = some d ∧ file = d.file := by
  constructor
  · intro ok
    obtain ⟨ev,decoded,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨q,b⟩,plan,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨seen,got,last⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ran,done,fit,wire⟩ := recover_sound pg got
    cases last
    subst file
    exact ⟨produce_iff.mpr ⟨CommandTrace.packet ctx c b seen,
      Option.bind_eq_some_iff.mpr ⟨_,decoded,CommandTrace.produce_iff.mpr
        ⟨q,b,seen,plan,ran,done,fit,rfl⟩⟩,rfl⟩,rfl⟩
  · rintro ⟨ok,rfl⟩
    obtain ⟨pk,run,rfl⟩ := produce_iff.mp ok
    obtain ⟨ev,decoded,ok⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨q,b,seen,plan,ran,done,fit,rfl⟩ := CommandTrace.produce_iff.mp ok
    have read := recover_complete (pg := pg) sizing plan ran done fit
    simp only [inspect,decoded,Bind.bind,Option.bind_some,plan,erase,CommandTrace.packet,read]
    rfl

open SourceDelivery (Launch Authority session evidence)

abbrev env (pin : Canonical.Capture) (l : Launch) := SourceDelivery.base pin Emit.good l

def generate {pin : Canonical.Capture} (pg : Program pin) (p : Policy) (a : Authority)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (raw : List ClockSites.Reading) : Option (Launch × Draft) := do
  let l ← session pg svc argv fs
  let d ← produce (env pin l) pg p (evidence a l.val) raw
  return (l,d)

def read {pin : Canonical.Capture} (pg : Program pin) (p : Policy) (a : Authority)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (raw : List ClockSites.Reading) (file : ByteArray) : Option (Launch × Draft) := do
  let l ← session pg svc argv fs
  let d ← inspect (env pin l) pg p (evidence a l.val) raw file
  return (l,d)

section
variable {pin : Canonical.Capture} {image : Program pin} {a : Authority} {svc : Startup.Services}
    {argv : List String} {fs : MatchRelG3ConfigFile.Services I S} {l : Launch}

theorem generate_iff :
    generate image p a svc argv fs raw = some (l,d) ↔
      session image svc argv fs = some l ∧
      ∃ pk, SourceDelivery.run image p a svc argv fs Emit.good raw = some pk ∧ d = erase pk := by
  constructor
  · intro ok
    obtain ⟨start,h,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨data,made,last⟩ := Option.bind_eq_some_iff.mp ok
    change some (start,data) = some (l,d) at last
    cases last
    obtain ⟨pk,ran,eq⟩ := produce_iff.mp made
    exact ⟨h,pk,Option.bind_eq_some_iff.mpr ⟨_,h,ran⟩,eq⟩
  · rintro ⟨start,pk,ran,rfl⟩
    obtain ⟨_,h,run⟩ := Option.bind_eq_some_iff.mp ran
    cases h.symm.trans start
    exact Option.bind_eq_some_iff.mpr ⟨l,start,Option.bind_eq_some_iff.mpr
      ⟨_,produce_iff.mpr ⟨pk,run,rfl⟩,rfl⟩⟩

theorem read_iff :
    read image p a svc argv fs raw file = some (l,d) ↔
    generate image p a svc argv fs raw = some (l,d) ∧ file = d.file := by
  constructor
  · intro ok
    obtain ⟨start,h,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨data,made,last⟩ := Option.bind_eq_some_iff.mp ok
    change some (start,data) = some (l,d) at last
    cases last
    obtain ⟨ran,bytes⟩ := (inspect_iff (ctx := env pin l) (pg := image)
      (c := evidence a l.val) rfl).mp made
    exact ⟨Option.bind_eq_some_iff.mpr ⟨_,h,Option.bind_eq_some_iff.mpr ⟨_,ran,rfl⟩⟩,bytes⟩
  · rintro ⟨ok,bytes⟩
    obtain ⟨start,h,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨data,made,last⟩ := Option.bind_eq_some_iff.mp ok
    change some (start,data) = some (l,d) at last
    cases last
    refine Option.bind_eq_some_iff.mpr ⟨_,h,Option.bind_eq_some_iff.mpr ⟨_,?_,rfl⟩⟩
    exact (inspect_iff (ctx := env pin l) (pg := image) (c := evidence a l.val)
      (file := file) (raw := raw) (p := p) rfl).mpr ⟨made,bytes⟩

theorem valid (ok : generate image p a svc argv fs raw = some (l,d)) :
    raw = ClockSites.readings d.clock ∧ d.clock.valid = true ∧
      MatchJSON.Fits128 d.clock.phases d.clock.rendering := by
  obtain ⟨start,pk,ran,rfl⟩ := generate_iff.mp ok
  obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp ran
  exact CommandTrace.clock_exact made

theorem account (clap : ∀ fields, Flags.recognize argv = some fields → svc.parseFrom argv = some fields)
    (fmt : MatchRelG3CliEndpoint.Format I S)
    (ok : generate image p a svc argv fs raw = some (l,d)) :
    ∃ pk, d = erase pk ∧ SourceDelivery.Account image p a svc argv fs fmt Emit.good raw
      d.file (pk.proposed (env pin l).options) l pk := by
  obtain ⟨start,pk,ran,rfl⟩ := generate_iff.mp ok
  have checked : SourceDelivery.verify image p a svc argv fs Emit.good raw pk.file =
      some (pk.proposed (env pin l).options) :=
    SourceDelivery.producer_consumer.mpr ⟨pk,l,start,ran,rfl,rfl⟩
  obtain ⟨launch,actual,bound⟩ := SourceDelivery.canonical_process_complete clap fmt
    (fun _ _ => rfl) checked
  cases bound.1.symm.trans start
  cases bound.2.1.symm.trans ran
  exact ⟨pk,rfl,bound⟩
end
end RegexRel.SourceRelation.Checked.RouteEnvelope
