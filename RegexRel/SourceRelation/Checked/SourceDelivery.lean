module

public import RegexRel.SourceRelation.Checked.CommandTrace

/-! Ordinary relation commands from argument vectors through delivered
frames. Only the evidence format and resource contracts are chosen by the
caller. Options and policy come from the launch. Durations come from the
labelled reads, including the rendering interval. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.SourceDelivery

open SourceMatch RelationEvidence
open Resource.LiveStorage (Policy)
open RegexAbsenceCertificate (Prepared)

structure Authority where
  grammarRevision : Nat
  pins : Schema.PinBinding
  limits : Schema.Limits

def evidence (a : Authority) (l : Entry.Launch) : Context :=
  ⟨l.fields.request,l.cfg.policy,a.grammarRevision,a.pins,a.limits,Wire.measured⟩

abbrev Launch := {l : Entry.Launch // canonical.admitted l.cfg}

def session {pin : Canonical.Capture} (pg : CommandTrace.Program pin)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S) :
    Option Launch :=
  match h : Entry.derive pg.entry svc argv fs with
  | none => none
  | some l => some ⟨l,Entry.route pg.loaded h⟩

abbrev base (pin : Canonical.Capture) (io : Emit.Service) (l : Launch) :=
  Entry.context pin io l.val l.property

def run {pin : Canonical.Capture} (pg : CommandTrace.Program pin) (p : Policy) (a : Authority)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (io : Emit.Service) (raw : List ClockSites.Reading) : Option CommandTrace.Packet := do
  let l ← session pg svc argv fs
  CommandTrace.run (base pin io l) pg p (evidence a l.val) raw

def verify {pin : Canonical.Capture} (pg : CommandTrace.Program pin) (p : Policy) (a : Authority)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (io : Emit.Service) (raw : List ClockSites.Reading) (file : ByteArray) :
    Option MatchCLI.Process := do
  let l ← session pg svc argv fs
  CommandTrace.verify (base pin io l) pg p (evidence a l.val) raw file

variable {pin : Canonical.Capture} {pg : CommandTrace.Program pin} {p : Policy}
  {svc : Startup.Services} {argv : List String} {fs : MatchRelG3ConfigFile.Services I S}
  {io : Emit.Service} {raw : List ClockSites.Reading} {file : ByteArray} {out : MatchCLI.Process}
  {a : Authority} {l : Launch} {pk : CommandTrace.Packet}

theorem session_sound (ok : session pg svc argv fs = some l) :
    Entry.derive pg.entry svc argv fs = some l.val := by
  unfold session at ok
  split at ok
  · contradiction
  · rename_i d h
    cases ok
    exact h

theorem entry (io : Emit.Service) (ok : session pg svc argv fs = some l) :
    Entry.check pg.entry (base pin io l) svc argv fs l.val.fields.request = true :=
  Entry.context_check pin io l.property (session_sound ok)

theorem producer_consumer :
    verify pg p a svc argv fs io raw file = some out ↔
      ∃ actual start, session pg svc argv fs = some start ∧
      run pg p a svc argv fs io raw = some actual ∧ file = actual.file ∧
      out = actual.proposed (base pin io start).options := by
  constructor
  · intro ok
    obtain ⟨start,launch,checked⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨pk,made,wire,answer⟩ := (CommandTrace.producer_consumer (ctx := base pin io start) (context := evidence a start.val) (program := pg) rfl rfl).mp checked
    exact ⟨pk,start,launch,Option.bind_eq_some_iff.mpr ⟨start,launch,made⟩,wire,answer⟩
  · rintro ⟨actual,start,launch,ran,wire,answer⟩
    obtain ⟨b,h,made⟩ := Option.bind_eq_some_iff.mp ran
    cases h.symm.trans launch
    refine Option.bind_eq_some_iff.mpr ⟨start,launch,?_⟩
    apply (CommandTrace.producer_consumer (ctx := base pin io start) (context := evidence a start.val)
      (program := pg) (p := p) (raw := raw) (file := file) (out := out) rfl rfl).mpr
    exact ⟨actual,made,wire,answer⟩

theorem unique {other : ByteArray} {y : MatchCLI.Process}
    (left : verify pg p a svc argv fs io raw file = some out)
    (right : verify pg p a svc argv fs io raw other = some y) : file = other ∧ out = y := by
  obtain ⟨s,start,ok⟩ := Option.bind_eq_some_iff.mp left
  obtain ⟨s',start',ok'⟩ := Option.bind_eq_some_iff.mp right
  cases start.symm.trans start'
  exact CommandTrace.unique (ctx := base pin io s) (context := evidence a s.val) (program := pg) rfl rfl ok ok'

theorem delivered_iff (accepted : verify pg p a svc argv fs io raw file = some out)
    (made : run pg p a svc argv fs io raw = some pk) (start : session pg svc argv fs = some l) :
    Emit.observe pk.result.trace = some out ↔
      (io (Emit.body l.val.fields.options.json) pk.frame).fault = none ∧
      (io (Emit.body l.val.fields.options.json) pk.frame).bytes pk.frame = pk.frame := by
  obtain ⟨s,launched,check⟩ := Option.bind_eq_some_iff.mp accepted
  cases launched.symm.trans start
  obtain ⟨packet,ran,_,rfl⟩ := (CommandTrace.producer_consumer (ctx := base pin io l) (context := evidence a l.val) (program := pg) rfl rfl).mp check
  have h : run pg p a svc argv fs io raw = some packet := Option.bind_eq_some_iff.mpr ⟨_,launched,ran⟩
  cases h.symm.trans made
  exact CommandTrace.delivered_iff ran

/-- The very same successful packet is observed by the processor with its
automatically selected arena. No alternative file can explain this run. -/
theorem execution {ctx : Canonical.Context} {program : CommandTrace.Program ctx.pin}
    {c : Context} {ev : List Clock.Event} {q : RegexScalarCodec.QueryInput} {b : Prepared}
    (ok : CommandTrace.run ctx program p c raw = some pk)
    (decoded : ClockSites.decodeEvents program.clock c.request ctx.options.json raw = some ev)
    (planned : BudgetedOutput.plan ctx program.pipeline p c.request = some (q,b)) :
    ev = pk.clock.events ∧
    Observed.run program.pipeline.base.image (QualifiedProcess.allocate ctx q) c.request ev =
      some pk.result := by
  obtain ⟨_,h,made⟩ := Option.bind_eq_some_iff.mp ok
  cases h.symm.trans decoded
  obtain ⟨_,_,actual,plan,ran,done,_,rfl⟩ := CommandTrace.produce_iff.mp made
  cases plan.symm.trans planned
  have events := (Observed.inspect_exact program.pipeline.base.worker ran).1
  rw [done,List.append_nil] at events
  exact ⟨events,CommandTrace.recorded (context := c) (program := program) planned ran⟩

/-- Joint specification. Clocks, capacities, worker result, decision and
published bytes are tied to one choice of launch, prepared graph and
execution. The diagnostics service uses a different entry point. -/
def Account {pin : Canonical.Capture} (pg : CommandTrace.Program pin) (p : Policy) (a : Authority)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : MatchRelG3CliEndpoint.Format I S) (io : Emit.Service) (raw : List ClockSites.Reading)
    (file : ByteArray) (out : MatchCLI.Process) (l : Launch) (pk : CommandTrace.Packet) : Prop :=
  let ctx := base pin io l
  let c := evidence a l.val
  let x := c.request
  let cap := ctx.cfg.cap.toNat
  let deadline := ctx.cfg.deadline.toNat
  session pg svc argv fs = some l ∧ run pg p a svc argv fs io raw = some pk ∧
  file = pk.file ∧ out = pk.proposed ctx.options ∧
  raw = ClockSites.readings pk.clock ∧ pk.clock.valid = true ∧
  MatchJSON.Fits128 pk.clock.phases pk.clock.rendering ∧
  ∃ q, ∃ b : Prepared, ∃ timed : Clock.Result b.query,
    let allocated := QualifiedProcess.allocate ctx q
    let env := Observed.configure allocated pk.clock
    BudgetedOutput.plan ctx pg.pipeline p x = some (q,b) ∧
    pk.result.request = x ∧ pk.result.built = b ∧
    BudgetedOutput.Covered ctx p x q b pk.frame.size pk.result.reply ∧
    RelationModel.parse ctx.cfg.policy x = .ok q ∧
    RegexAbsenceCertificate.prepare allocated.first q = some b ∧
    Resource.prepareCheck cap b = true ∧ timed.trace = pk.clock ∧
    Wire.readFile c (inputFor b cap deadline pk.clock.clock) file = some timed.worker ∧
    execute pg.pipeline.base.image b.profile cap deadline pk.clock.clock = some timed.worker ∧
    Observed.run pg.pipeline.base.image allocated x pk.clock.events = some pk.result ∧
    Process.fromCapture env svc argv fs fmt = some (.analyzed pk.result) ∧
    QualifiedProcess.Certified env pg.pipeline p x q b (BudgetedOutput.budget ctx p x q b)
      timed.worker ∧
    Qualified env x q b pk.result ∧ pk.result.reply = RustNfaBackend.project b.profile timed.worker ∧
    Emit.observe pk.result.trace = some out ∧
    (RustSearchResources.Definitive timed.worker ↔
      RelationModel.Fit b.profile cap deadline pk.clock.clock) ∧
    (Stop.timedOut timed.worker.reason = true →
      0 < timed.worker.after.observations ∧
      (∀ k, k < timed.worker.after.observations - 1 → pk.clock.clock k < deadline) ∧
      deadline ≤ pk.clock.clock (timed.worker.after.observations - 1) ∧
      pk.result.reply.verdict = none ∧ ¬RelationModel.Fit b.profile cap deadline pk.clock.clock) ∧
    (∀ parent rest, timed.worker.reason = .stateLimit parent rest →
      timed.worker.after.store.nodes.length = cap ∧ timed.worker.after.store.visited.length = cap + 1 ∧
      (∀ k, k < timed.worker.after.observations → pk.clock.clock k < deadline) ∧
      pk.result.reply.verdict = none ∧ ¬RelationModel.Fit b.profile cap deadline pk.clock.clock)

theorem canonical_process_complete
    (clap : ∀ fields, Flags.recognize argv = some fields → svc.parseFrom argv = some fields)
    (fmt : MatchRelG3CliEndpoint.Format I S)
    (sent : ∀ json bytes, io (Emit.body json) bytes = .delivered)
    (accepted : verify pg p a svc argv fs io raw file = some out) :
    ∃ launch packet, Account pg p a svc argv fs fmt io raw file out launch packet := by
  obtain ⟨l,start,check⟩ := Option.bind_eq_some_iff.mp accepted
  let ctx := base pin io l
  let c := evidence a l.val
  obtain ⟨exe,xs,o,args,src,read,silent,effective,settings⟩ :=
    Entry.sound pg.loaded clap (entry io start)
  subst argv
  obtain ⟨pk,made,wire,answer⟩ := (CommandTrace.producer_consumer (ctx := ctx)
    (context := c) (program := pg) (p := p) (raw := raw) (file := file) (out := out) rfl rfl).mp check
  obtain ⟨origin,valid,width⟩ := CommandTrace.clock_exact made
  obtain ⟨q,b,plan,graph,request,covered⟩ := CommandTrace.publication_bound rfl made
  obtain ⟨events,decoded,ins⟩ := Option.bind_eq_some_iff.mp check
  obtain ⟨ev,recorded⟩ := execution made decoded plan
  obtain ⟨u,g,choose,verified⟩ := BudgetedOutput.read_iff.mp ins
  cases choose.symm.trans plan
  let allocated := QualifiedProcess.allocate ctx q
  obtain ⟨query,built,timed,r,parsed,prepared,safe,time,_,rawFile,ran,observed,invoked,cert,
      qualified,projected,delivered,fit,late,full⟩ :=
    QualifiedProcess.inspect_sound (ctx := allocated) (context := c) (program := pg.pipeline)
      (p := p) (budget := BudgetedOutput.budget ctx p c.request q b)
      (svc := svc) (exe := exe) (xs := xs) (fs := fs) (o := o)
      rfl rfl verified src read silent effective settings fmt rfl (sent _)
  obtain ⟨pa,pb,_⟩ := QualifiedProcess.prepared (BudgetedOutput.ready plan)
  cases pa.symm.trans parsed
  cases pb.symm.trans prepared
  cases observed.symm.trans recorded
  have equality := ClockSites.events_injective (time.symm.trans ev)
  rw [equality] at rawFile ran invoked cert qualified fit late full
  rw [ev] at recorded
  exact ⟨l,pk,start,Option.bind_eq_some_iff.mpr ⟨l,start,made⟩,wire,answer,origin,valid,width,
    q,b,timed,plan,request,graph,covered,pa,pb,safe,equality,rawFile,ran,recorded,invoked,cert,
    qualified,projected,delivered,fit,late,full⟩

open MatchJSON (Text lit quoted)
open MatchCLI (utf)

/-- Each format refers to the worker's own report, including the precise
condition under which an emitted compact heading loses witness bytes. -/
def Formats (env : Canonical.Context) (r : Publication.Result) (bytes : ByteArray) : Prop :=
  let opts := env.options
  let settings := Rendering.settings env.cfg.policy env.cfg.cap.toNat env.cfg.deadline.toNat
  let heading := Rendering.heading r.request r.reply
  (opts.json = true → ∀ word, r.reply.witness = some word →
    ∃ pre post : Text, bytes = utf (pre ++
      (lit "\n  \"witness\": {\n    \"value\": " ++ (quoted word ++ post)))) ∧
  (opts.json = false → (opts.stats || r.reply.verdict.isNone) = true →
    bytes = utf ((heading ++ Rendering.statistics settings r.built r.reply) ++
      (MatchText.timing opts.phases opts.rendering ++ ['\n']))) ∧
  (opts.json = false → opts.stats = false → r.reply.verdict.isSome = true →
    (r.reply.witness = none → bytes = utf heading) ∧
    (∀ word, r.reply.witness = some word →
      (bytes = utf heading ↔ MatchText.Absent MatchText.slot word.toList)))

theorem formats {ctx : Canonical.Context} {program : CommandTrace.Program ctx.pin}
    {c : Context} (made : CommandTrace.run ctx program p c raw = some pk) :
    let env := Observed.configure ctx pk.clock
    pk.frame = Canonical.output env pk.result.request pk.result.built pk.result.reply ∧
    Formats env pk.result pk.frame := by
  have frame :
      let env := Observed.configure ctx pk.clock
      RenderSites.frame program.render env.cfg.policy env.cfg.cap.toNat env.cfg.deadline.toNat
        env.options pk.result.request pk.result.built pk.result.reply = some pk.frame := by
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := CommandTrace.produce_iff.mp ok
    exact RenderSites.frame_exact program.text _ _ _ _ _ _ _
  dsimp only at frame
  refine ⟨Option.some.inj (frame.symm.trans (RenderSites.frame_exact program.text _ _ _ _ _ _ _)),
    ?_,?_,?_⟩
  · intro json word found
    obtain ⟨pre,post,h⟩ := RenderSites.json_witness_bytes program.text ctx.cfg.policy
      ctx.cfg.cap.toNat ctx.cfg.deadline.toNat (Observed.configure ctx pk.clock).options
      pk.result.request pk.result.built pk.result.reply word json found
    exact ⟨pre,post,Option.some.inj (frame.symm.trans h)⟩
  · intro text detailed
    exact Option.some.inj (frame.symm.trans
      (RenderSites.detailed_frame program.text _ _ _ _ _ _ _ text detailed))
  · intro text compact known
    constructor
    · intro absent
      exact Option.some.inj (frame.symm.trans
        (RenderSites.compact_no_witness program.text _ _ _ _ _ _ _ text compact known absent))
    · intro word found
      have iff := RenderSites.compact_witness_iff program.text ctx.cfg.policy
        ctx.cfg.cap.toNat ctx.cfg.deadline.toNat (Observed.configure ctx pk.clock).options
        pk.result.request pk.result.built pk.result.reply word text compact known found
      change RenderSites.frame program.render ctx.cfg.policy ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
        (Observed.configure ctx pk.clock).options pk.result.request pk.result.built pk.result.reply =
          some pk.frame at frame
      rw [frame,Option.some.injEq] at iff
      exact iff

theorem output_channels
    (accepted : verify pg p a svc argv fs io raw file = some out)
    (made : run pg p a svc argv fs io raw = some pk)
    (start : session pg svc argv fs = some l) :
    let env := Observed.configure (base pin io l) pk.clock
    out.code = MatchCLI.exitCode env.options.ci (Publication.status pk.result.reply.verdict) ∧
    out.err = ByteArray.empty ∧ out.out = pk.frame ∧
    out.out = Canonical.output env pk.result.request pk.result.built pk.result.reply ∧
    Formats env pk.result out.out := by
  obtain ⟨result,launch,h,ran,_,answer⟩ := producer_consumer.mp accepted
  cases ran.symm.trans made
  cases h.symm.trans start
  obtain ⟨_,began,ok⟩ := Option.bind_eq_some_iff.mp made
  cases began.symm.trans start
  rw [answer]
  exact ⟨rfl,rfl,rfl,formats ok⟩

end RegexRel.SourceRelation.Checked.SourceDelivery
