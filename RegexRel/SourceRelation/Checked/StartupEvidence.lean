module

public import RegexRel.SourceRelation.Checked.DiagnosticRoute

/-! Validate no-evidence outcomes with the selected argv, failure origin,
ordered write/action receipts, streams and stop. The same raw reading
sequence must supply the checked parser and renderer reads. File bytes,
Clap, configuration services, clock samples, and device behavior are
external. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.StartupEvidence

open SourceMatch DiagnosticRoute
open MatchRelG3CliEndpoint (Options Format)
open MatchRelG3RawNfa (NativeConfig)

structure Program {pin : Canonical.Capture} (pg : GuardedProcess.Program pin) where
  original : DiagnosticRoute.Program pg.image.cli pin.mir
  candidate : DiagnosticRoute.Program pg.candidate.cli pin.mir
  frontend : FailureTrace.Program pin
  entered : FailureTrace.load pg.image = some frontend
  serializers : HeaderRoute.serializers pin.mir = true

def load {pin : Canonical.Capture} (pg : GuardedProcess.Program pin) : Option (Program pg) := do
  let original ← DiagnosticRoute.decode pg.image.cli pin.mir
  let candidate ← DiagnosticRoute.decode pg.candidate.cli pin.mir
  match h : FailureTrace.load pg.image with
  | none => none
  | some frontend =>
    if checked : HeaderRoute.serializers pin.mir = true then
      some ⟨original,candidate,frontend,h,checked⟩
    else none

structure Invocation where
  argv : List String
  benchmark : Option String
  deriving DecidableEq

inductive Mode where
  | benchmark (path : String)
  | configuration (invoked : Invocation)
  | missingCommand (invoked : Invocation)
  | printOnly (invoked : Invocation)
  | headerAbort (invoked : Invocation)
  | syntax (invoked : Invocation) (side : Side)
  | unsupported (invoked : Invocation) (side : Side) (json stats : Bool)
  deriving DecidableEq

inductive Action where
  | write (site : Emit.Site) (frame : ByteArray)
  | analyze
  | debugArgs
  | render (json : Bool)
  | policy (rule : MatchCLI.Rule) (status : MatchCLI.Status)
  deriving DecidableEq

def action : Emit.Action → Action
  | .write site frame => .write site frame
  | .analyze => .analyze
  | .debugArgs => .debugArgs
  | .render json => .render json
  | .policy rule status => .policy rule status

structure Claim where
  origin : Mode
  calls : List (Action × Emit.Receipt)
  observed : Delivery.Seen
  evidence : Option ByteArray
  deriving DecidableEq

def claim (origin : Mode) (trace : Emit.Trace) : Claim :=
  ⟨origin,trace.events.map (fun (a,r) => (action a,r)),Delivery.seen trace,none⟩

structure Services (I J S : Type) where
  argv : Startup.Services
  files : BinaryReads J
  config : MatchRelG3ConfigFile.Services I S
  format : Format I S
  parsedMissing : List String → Option ClapFields

deriving instance DecidableEq for MatchRelG3CliEndpoint.Flags, Options, Startup.Parsed

def parseMissing (services : Services I J S) (selected : List String) : Option Options := do
  let options ← recognizeMissing selected
  let actual ← services.parsedMissing selected
  guard (!actual.hasCommand && !actual.hasDraw)
  -- The projection is a service, but the options are read again from argv.
  guard (decide (actual.options = options))
  return options

theorem parse_missing_iff (services : Services I J S) (argv : List String) (o : Options) :
    parseMissing services argv = some o ↔
      recognizeMissing argv = some o ∧ services.parsedMissing argv = some ⟨o,false,false⟩ := by
  cases h : recognizeMissing argv with
  | none => simp [parseMissing,h]
  | some x =>
    cases actual : services.parsedMissing argv with
    | none => simp [parseMissing,h,actual]
    | some result =>
      obtain ⟨options,command,draw⟩ := result
      cases command <;> cases draw <;>
        simp [parseMissing,h,actual,guard,ClapFields.mk.injEq]; grind

def guardedBody {pin : Canonical.Capture} (pg : GuardedProcess.Program pin)
    (sites : FailureTrace.Program pin) (q : FailureTrace.Plan) : Emit.Script :=
  match q.failure with
  | .input _ _ => q.script sites
  | .unsupported side error =>
    if q.options.json || q.options.stats then q.script sites else
      let bytes := MatchCLI.utf (Diagnostics.unsupportedHeading side error)
      .step .analyze fun _ =>
        GuardSites.returned pg.render.tail q.options .unsupported
          (UInt8.ofNat q.start.cfg.ciExit.toInt.toNat) bytes

theorem guarded_formats {pin : Canonical.Capture} (pg : GuardedProcess.Program pin)
    (sites : FailureTrace.Program pin) (q : FailureTrace.Plan) (side : Side)
    (error : MatchRelA4Unsupported.FrontendError) (h : q.failure = .unsupported side error)
    (showTiming : (q.options.json || q.options.stats) = true) :
    guardedBody pg sites q = q.script sites := by
  simp [guardedBody,h,showTiming]

theorem guarded_compact {pin : Canonical.Capture} (pg : GuardedProcess.Program pin)
    (sites : FailureTrace.Program pin) (q : FailureTrace.Plan) (side : Side)
    (error : MatchRelA4Unsupported.FrontendError) (h : q.failure = .unsupported side error)
    (json : q.options.json = false) (stats : q.options.stats = false) :
    guardedBody pg sites q =
      Emit.Script.step .analyze (fun _ =>
        Emit.Script.step (.render false) (fun _ =>
          Emit.Script.step (.write .text (MatchCLI.utf (Diagnostics.unsupportedHeading side error))) (fun _ =>
            Emit.Script.step (.policy q.options.ci.rule .unsupported)
              (fun _ => .exit (Diagnostics.unsupportedCode q.start.cfg q.options))))) := by
  simp only [guardedBody,h,json,stats,Bool.false_or,Bool.false_eq_true,↓reduceIte,
    GuardSites.canonical_program pg.decoded,GuardSites.canonical,GuardSites.returned,
    GuardSites.select_exact,GuardSites.exit_exact,Emit.body,Diagnostics.unsupportedCode]

def frontPlan {pin : Canonical.Capture} (pg : GuardedProcess.Program pin) (p : Program pg)
    (fields : Startup.Parsed) (cfg : NativeConfig) (raw : List ClockSites.Reading) :
    Option FailureTrace.Plan :=
  if FailureTrace.wide fields.request then do
    let ci ← HeaderRoute.select pg.image.entry fields cfg
    let failure ← FailureTrace.parse p.frontend cfg fields.request
    let elapsed ← FailureTrace.read p.frontend fields.options.json failure raw
    return ⟨⟨fields,cfg,ci⟩,failure,elapsed⟩
  else none

theorem front_plan_iff {pin : Canonical.Capture} {pg : GuardedProcess.Program pin} (p : Program pg)
    {fields : Startup.Parsed} {cfg : NativeConfig} {raw : List ClockSites.Reading}
    {q : FailureTrace.Plan} :
    frontPlan pg p fields cfg raw = some q ↔
      ∃ ci, HeaderRoute.select pg.image.entry fields cfg = some ci ∧
        q.start = ⟨fields,cfg,ci⟩ ∧ Observed.InRange fields.request ∧
        Diagnostics.FirstFailure cfg fields.request q.failure ∧
        FailureTrace.ObservedTime q.failure raw q.elapsed := by
  constructor
  · intro h
    unfold frontPlan at h
    split at h
    · rename_i supported
      have width := (FailureTrace.wide_iff _).mp supported
      obtain ⟨ci,selected,next⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨failure,rejected,endOf⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨elapsed,sampled,final⟩ := Option.bind_eq_some_iff.mp endOf
      cases final
      exact ⟨ci,selected,rfl,width,(FailureTrace.parse_iff p.frontend _ _ _ width).mp rejected,
        (FailureTrace.read_iff p.frontend _).mp sampled⟩
    · contradiction
  · rintro ⟨ci,selected,equal,width,first,time⟩
    obtain ⟨start,failure,elapsed⟩ := q
    change start = _ at equal
    subst start
    simp only [frontPlan,selected,Bind.bind,Option.bind_some,
      (FailureTrace.wide_iff _).mpr width,↓reduceIte,
      (FailureTrace.parse_iff p.frontend _ _ _ width).mpr first,
      (FailureTrace.read_iff p.frontend _).mpr time]
    rfl

def frontMode (invoked : Invocation) (q : FailureTrace.Plan) : Mode :=
  match q.failure with
  | .input side _ => .syntax invoked side
  | .unsupported side _ => .unsupported invoked side q.options.json q.options.stats

def runSelected {pin : Canonical.Capture} {pg : GuardedProcess.Program pin}
    (p : Program pg) (services : Services I J S) (invoked : Invocation)
    (io : Emit.Service) (raw : List ClockSites.Reading) : Option (Mode × Emit.Trace) := do
  let fields := services.argv.parseFrom invoked.argv
  let options ← match fields with
    | none => parseMissing services invoked.argv
    | some fields => do
      guard (decide (FailureTrace.recognize invoked.argv = some fields))
      pure fields.options
  let startup ← StartupRoute.startup p.candidate.startup.code pg.image.entry.stores options
    services.config services.format
  match startup with
  | .error e =>
    guard raw.isEmpty
    return (.configuration invoked,Emit.play io (Emit.reject e.code e.err))
  | .ok (cfg,header) =>
    let finished := fun script =>
      Emit.play io (Delivery.withHeader pg.image.delivery options.printConfig header (fun _ => script))
    match fields with
    | none =>
      guard raw.isEmpty
      let origin := if options.printConfig then .printOnly invoked else .missingCommand invoked
      return (origin,finished (missingBody p.candidate.code options.printConfig))
    | some fields =>
      if options.printConfig && (io .header header).fault.isSome then do
        guard raw.isEmpty
        return (.headerAbort invoked,finished .unavailable)
      else
        let q ← frontPlan pg p fields cfg raw
        return (frontMode invoked q,finished (guardedBody pg p.frontend q))

def withSelected {pin : Canonical.Capture} {pg : GuardedProcess.Program pin}
    (p : Program pg) (services : Services I J S) (invoked : Invocation)
    (io : Emit.Service) (raw : List ClockSites.Reading) : Option Claim :=
  (runSelected p services invoked io raw).map fun (origin,trace) => claim origin trace

theorem startup_exact {pin : Canonical.Capture} {pg : GuardedProcess.Program pin}
    (p : Program pg) (services : Services I J S) (options : Options) :
    StartupRoute.startup p.candidate.startup.code pg.image.entry.stores options
      services.config services.format =
      some (Config.startup (Startup.configInput options) services.config services.format) :=
  (StartupRoute.paired_startup pg p.original.startup p.candidate.startup options
    services.config services.format).trans
    (StartupRoute.startup_exact p.original.startup pg.image.loaded options services.config services.format)

theorem selected_frontend {pin : Canonical.Capture} {pg : GuardedProcess.Program pin}
    (p : Program pg) (services : Services I J S) (invoked : Invocation) (io : Emit.Service)
    {fields : Startup.Parsed} {cfg : NativeConfig} {header : ByteArray}
    {raw : List ClockSites.Reading} {q : FailureTrace.Plan}
    (clap : services.argv.parseFrom invoked.argv = some fields)
    (recognized : FailureTrace.recognize invoked.argv = some fields)
    (start : Config.startup (Startup.configInput fields.options) services.config services.format =
      .ok (cfg,header))
    (returns : (fields.options.printConfig && (io .header header).fault.isSome) = false)
    (planned : frontPlan pg p fields cfg raw = some q) :
    withSelected p services invoked io raw = some (claim (frontMode invoked q)
      (Emit.play io (Delivery.withHeader pg.image.delivery fields.options.printConfig header
        (fun _ => guardedBody pg p.frontend q)))) := by
  have returned : ¬ (fields.options.printConfig = true ∧ (io .header header).fault.isSome = true) :=
    fun yes => (Bool.eq_false_iff.mp returns) (by simp [yes.1,yes.2])
  simp [withSelected,runSelected,clap,recognized,guard,startup_exact,start,returned,planned]

def observe {pin : Canonical.Capture} {pg : GuardedProcess.Program pin}
    (p : Program pg) (services : Services I J S) (args : List String)
    (io : Emit.Service) (raw : List ClockSites.Reading) : Option Claim := do
  guard (Entry.native args)
  let rewritten := Argv.rewrite args
  let path := Argv.pathToProbe rewritten
  match DiagnosticRoute.expand p.candidate.benchmark services.argv.isFile services.files args with
  | .error message =>
    guard raw.isEmpty
    let path ← path
    return claim (.benchmark path) (Emit.play io (Delivery.fileError pg.image.delivery message))
  | .ok none => withSelected p services ⟨rewritten,none⟩ io raw
  | .ok (some replacement) =>
    let path ← path
    withSelected p services ⟨replacement,some path⟩ io raw

def check {pin : Canonical.Capture} {pg : GuardedProcess.Program pin}
    (p : Program pg) (services : Services I J S) (args : List String)
    (io : Emit.Service) (raw : List ClockSites.Reading) (reported : Claim) : Bool :=
  decide (observe p services args io raw = some reported)

theorem check_iff {pin : Canonical.Capture} {pg : GuardedProcess.Program pin}
    (p : Program pg) (services : Services I J S) (args : List String)
    (io : Emit.Service) (raw : List ClockSites.Reading) (reported : Claim) :
    check p services args io raw reported = true ↔
      Argv.Native args ∧
      ((∃ path message, Argv.pathToProbe (Argv.rewrite args) = some path ∧
        DiagnosticRoute.expand p.candidate.benchmark services.argv.isFile services.files args = .error message ∧
        raw = [] ∧ reported = claim (.benchmark path) (Emit.play io (Delivery.fileError pg.image.delivery message))) ∨
      (DiagnosticRoute.expand p.candidate.benchmark services.argv.isFile services.files args = .ok none ∧
        withSelected p services ⟨Argv.rewrite args,none⟩ io raw = some reported) ∨
      (∃ path replacement, Argv.pathToProbe (Argv.rewrite args) = some path ∧
        DiagnosticRoute.expand p.candidate.benchmark services.argv.isFile services.files args =
          .ok (some replacement) ∧
        withSelected p services ⟨replacement,some path⟩ io raw = some reported)) := by
  simp only [check,decide_eq_true_eq,observe,Bind.bind]
  by_cases native : Argv.Native args
  · have admittedGuard := (Entry.native_iff _).mpr native
    simp only [native,true_and,guard,admittedGuard,↓reduceIte]
    cases expansion : DiagnosticRoute.expand p.candidate.benchmark services.argv.isFile services.files args with
    | error message =>
      cases raw <;> cases path : Argv.pathToProbe (Argv.rewrite args) <;>
        simp [eq_comm]
    | ok selected =>
      cases selected with
      | none => simp
      | some replacement =>
        cases path : Argv.pathToProbe (Argv.rewrite args) <;> simp
  · have deny : Entry.native args = false := Bool.eq_false_iff.mpr fun h => native ((Entry.native_iff _).mp h)
    simp [guard,deny,native]

theorem selected_no_file {pin : Canonical.Capture} {pg : GuardedProcess.Program pin}
    (p : Program pg) (services : Services I J S) (invoked : Invocation) (io : Emit.Service)
    (raw : List ClockSites.Reading) {reported : Claim}
    (h : withSelected p services invoked io raw = some reported) : reported.evidence = none := by
  obtain ⟨⟨origin,trace⟩, _, produced⟩ := Option.map_eq_some_iff.mp h
  cases produced
  rfl

theorem check_no_file {pin : Canonical.Capture} {pg : GuardedProcess.Program pin}
    (p : Program pg) (services : Services I J S) (args : List String) (io : Emit.Service)
    (raw : List ClockSites.Reading) {reported : Claim}
    (h : check p services args io raw reported = true) : reported.evidence = none := by
  obtain ⟨_,⟨_,_,_,_,_,rfl⟩ | ⟨_,selected⟩ | ⟨_,_,_,_,selected⟩⟩ := (check_iff p ..).mp h
  · rfl
  · exact selected_no_file p services _ io raw selected
  · exact selected_no_file p services _ io raw selected

theorem unique {pin : Canonical.Capture} {pg : GuardedProcess.Program pin}
    (p : Program pg) (services : Services I J S) (args : List String) (io : Emit.Service)
    (raw : List ClockSites.Reading) {before after : Claim}
    (first : check p services args io raw before = true) (second : check p services args io raw after = true) :
    before = after :=
  Option.some.inj ((of_decide_eq_true first).symm.trans (of_decide_eq_true second))

/-- A byte-level benchmark refusal cannot also produce an expanded
successful receipt, even under a different clock or output service. -/
theorem benchmark_excludes_receipt {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
    (route : IntegratedRoute.Program pg) {svc : Startup.Services} {files : BinaryReads J}
    {args : List String} {message : String}
    (bad : DiagnosticRoute.expand route.candidate svc.isFile files args = .error message)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) (io : Emit.Service)
    (raw : List ClockSites.Reading) (file : ByteArray) (seen : Delivery.Seen) :
    PublicationRoute.check route target early a limits svc (reads files) args fs fmt io raw file seen =
      false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨argv,replacement,_⟩ := (PublicationRoute.check_iff route).mp accepted
  have selected : DiagnosticRoute.expand route.candidate svc.isFile files args = .ok (some argv) :=
    (PublicationRoute.expanded_args_iff ..).mp replacement
  rw [bad] at selected
  contradiction

/-- For an admitted header-free invocation, a parser refusal excludes a
search certificate independently of the report receipt. The selected
argv can be the replacement vector with its file probe disabled. -/
theorem frontend_excludes_receipt {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
    (p : Program pg.guarded) {fields : Startup.Parsed} {cfg : NativeConfig}
    {raw : List ClockSites.Reading} {q : FailureTrace.Plan}
    (made : frontPlan pg.guarded p fields cfg raw = some q)
    {svc : Startup.Services} {argv : List String} {fs : MatchRelG3ConfigFile.Services I S}
    (ready : FailureTrace.Ready svc argv fs q.start)
    (clap : ∀ fields, Flags.recognize argv = some fields → svc.parseFrom argv = some fields)
    (earlyClap : FailureTrace.Clap svc argv) (fmt : Format I S)
    (io other : Emit.Service) (events : List ClockSites.Reading) :
    CheckedReceipts.check pg policy fees heap stack limits svc argv fs other events file seen = false := by
  obtain ⟨_,_,same,_,first,clock⟩ := (front_plan_iff p).mp made
  have rejected : Diagnostics.FirstFailure q.start.cfg q.request q.failure := by
    simpa only [FailureTrace.Plan.request,same] using first
  have bad : CheckedReceipts.diagnostic pg svc argv fs io raw (q.write.seen io) = true :=
    (CheckedReceipts.diagnostic_iff _).mpr ⟨⟨p.frontend,p.entered⟩,q,⟨ready,rejected,clock⟩,rfl⟩
  exact CheckedReceipts.no_certificate clap earlyClap fmt bad other events

theorem frontend_excludes_header_receipt {pin : Canonical.Capture} {pg : GuardedProcess.Program pin}
    (p : Program pg) {l : HeaderRoute.Launch} {raw : List ClockSites.Reading}
    {q : FailureTrace.Plan}
    (made : frontPlan pg p l.route.val.fields l.route.val.cfg raw = some q)
    (aligned : q.start = l.route.val)
    {svc : Startup.Services} {argv : List String} {fs : MatchRelG3ConfigFile.Services I S}
    {fmt : Format I S}
    (started : HeaderRoute.start pg.image svc argv fs fmt = some (.ok l))
    (io other : Emit.Service) (returned : (io .header l.header).fault = none)
    (events : List ClockSites.Reading) (file : ByteArray) (seen : Delivery.Seen) :
    HeaderRoute.check pg policy limits svc argv fs fmt other events (some file) seen = false := by
  obtain ⟨_,_,same,width,first,clock⟩ := (front_plan_iff p).mp made
  have inRange : Observed.InRange q.request := by
    simpa only [FailureTrace.Plan.request,same] using width
  have rejected : Diagnostics.FirstFailure q.start.cfg q.request q.failure := by
    simpa only [FailureTrace.Plan.request,same] using first
  have early := (HeaderRoute.early_iff p.frontend).mpr ⟨aligned,inRange,rejected,clock⟩
  let result : HeaderRoute.Result := ⟨none,Emit.play io (Delivery.withHeader pg.image.delivery true l.header
    (fun _ => q.script p.frontend))⟩
  have ran : HeaderRoute.diagnostic pg svc argv fs fmt io raw = some result := by
    simp [HeaderRoute.diagnostic,started,returned,p.entered,early,result]
  exact HeaderRoute.diagnostic_rejects_file ran other events file seen

end RegexRel.SourceRelation.Checked.StartupEvidence
