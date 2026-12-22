module

public import RegexRel.SourceRelation.Checked.CanonicalEntry
public import RegexRel.SourceRelation.Checked.FailureTrace
public import RegexRel.SourceRelation.Checked.FailureDispatch

/-! Early ordinary exits use the same checked entry as successful commands.
The parser result and reached clock sites determine the diagnostic. Stream
receipts determine the prefix on the selected channel and whether execution
returns to policy. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.CanonicalFailures

open SourceMatch
open MatchRelG3CliEndpoint (Format)
open MatchRelG3ConfigFile (Services)
open FailureTrace (Plan)

structure Program (pin : Canonical.Capture) where
  entry : CanonicalEntry.Program pin
  failure : FailureTrace.Program pin
  sameCommand : failure.cmd = entry.command

theorem loaded_command {command : CommandTrace.Program pin}
    {failure : FailureTrace.Program pin} (loaded : FailureTrace.load command = some failure) :
    failure.cmd = command := by
  unfold FailureTrace.load at loaded
  split at loaded
  · contradiction
  · split at loaded
    · contradiction
    · split at loaded
      · cases loaded
        rfl
      · contradiction

def load (entry : CanonicalEntry.Program pin) : Option (Program pin) :=
  match h : FailureTrace.load entry.command with
  | none => none
  | some failed => some ⟨entry,failed,loaded_command h⟩

/-- The label is determined by parsing. Write receipts affect only
the trace, including whether the returned exit code is observed. -/
inductive Exit where
  | configuration (trace : Emit.Trace)
  | frontend (plan : Plan) (trace : Emit.Trace)

def Exit.trace : Exit → Emit.Trace
  | .configuration trace | .frontend _ trace => trace

def frontend (p : Program pin) (l : SourceDelivery.Launch)
    (raw : List ClockSites.Reading) : Option Plan := do
  guard (FailureTrace.wide l.val.fields.request)
  let failure ← FailureTrace.parse p.failure l.val.cfg l.val.fields.request
  let elapsed ← FailureTrace.read p.failure l.val.fields.options.json failure raw
  return ⟨l.val,failure,elapsed⟩

theorem frontend_iff (p : Program pin) (l : SourceDelivery.Launch)
    (raw : List ClockSites.Reading) (q : Plan) :
    frontend p l raw = some q ↔
      Observed.InRange l.val.fields.request ∧ q.start = l.val ∧
      Diagnostics.FirstFailure l.val.cfg l.val.fields.request q.failure ∧
      FailureTrace.ObservedTime q.failure raw q.elapsed := by
  unfold frontend
  constructor
  · intro h
    obtain ⟨_,guarded,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨failure,parsed,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨elapsed,timed,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have width : Observed.InRange l.val.fields.request :=
      (FailureTrace.wide_iff _).mp (by simpa [guard] using guarded)
    exact ⟨width,rfl,(FailureTrace.parse_iff _ _ _ _ width).mp parsed,
      (FailureTrace.read_iff ..).mp timed⟩
  · rintro ⟨width,same,parsed,timed⟩
    obtain ⟨start,failure,elapsed⟩ := q
    change start = l.val at same
    subst start
    simp [guard,(FailureTrace.wide_iff _).mpr width,
      (FailureTrace.parse_iff _ _ _ _ width).mpr parsed,(FailureTrace.read_iff ..).mpr timed]

def run (p : Program pin) (svc : Startup.Services) (argv : List String)
    (fs : Services I S) (fmt : Format I S) (io : Emit.Service)
    (raw : List ClockSites.Reading) : Option Exit := do
  match ← CanonicalEntry.run p.entry svc argv fs fmt with
  | .error refused =>
    guard raw.isEmpty
    return .configuration (Emit.play io (Emit.reject refused.code refused.err))
  | .ok l =>
    let q ← frontend p l raw
    return .frontend q (Emit.play io (q.script p.failure))

variable {p : Program pin} {svc : Startup.Services} {argv : List String} {fs : Services I S}
    {fmt : Format I S} {io : Emit.Service} {raw : List ClockSites.Reading}
    {q : Plan} {trace : Emit.Trace}

theorem config_iff :
    run p svc argv fs fmt io raw = some (.configuration trace) ↔
      raw = [] ∧ ∃ refused, CanonicalEntry.run p.entry svc argv fs fmt = some (.error refused) ∧
        trace = Emit.play io (Emit.reject refused.code refused.err) := by
  cases start : CanonicalEntry.run p.entry svc argv fs fmt with
  | none => simp [run,start]
  | some startResult =>
    cases startResult with
    | error refused => cases raw <;> simp [run,start,guard,eq_comm]
    | ok l =>
      cases pass : frontend p l raw <;>
        simp [run,start,pass]

theorem run_iff :
    run p svc argv fs fmt io raw = some (.frontend q trace) ↔
      ∃ l, CanonicalEntry.run p.entry svc argv fs fmt = some (.ok l) ∧
        Observed.InRange l.val.fields.request ∧ q.start = l.val ∧
        Diagnostics.FirstFailure l.val.cfg l.val.fields.request q.failure ∧
        FailureTrace.ObservedTime q.failure raw q.elapsed ∧ trace = (q.produce io).trace := by
  cases start : CanonicalEntry.run p.entry svc argv fs fmt with
  | none => simp [run,start]
  | some startResult =>
    cases startResult with
    | error refused => cases raw <;> simp [run,start,guard]
    | ok l =>
      simp only [run,start,Bind.bind,Option.bind_some,Option.some.injEq,Except.ok.injEq,exists_eq_left']
      constructor
      · intro h
        obtain ⟨got,parsed,out⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨same,emitted⟩ := Exit.frontend.inj (Option.some.inj out)
        subst got
        obtain ⟨w,s,f,t⟩ := (frontend_iff ..).mp parsed
        exact ⟨w,s,f,t,emitted.symm.trans (Plan.script_exact ..)⟩
      · rintro ⟨w,s,f,t,rfl⟩
        exact Option.bind_eq_some_iff.mpr ⟨q,(frontend_iff ..).mpr ⟨w,s,f,t⟩,
          congrArg (fun output => some (Exit.frontend q output)) (Plan.script_exact ..)⟩

theorem config_source (h : run p svc argv fs fmt io raw = some (.configuration trace)) :
    raw = [] ∧ ∃ refused, Startup.start svc argv fs fmt = some (.error refused) ∧
      Delivery.seen trace = Delivery.commit false refused.code refused.err (io .diagnostic refused.err) := by
  obtain ⟨empty,refused,start,rfl⟩ := config_iff.mp h
  obtain ⟨fields,ordinary,_,failed⟩ := CanonicalEntry.run_error_iff.mp start
  exact ⟨empty,refused,by simp [Startup.start,ordinary.decoded,failed,Except.map],
    Delivery.rejection _ _ _⟩

theorem source (h : run p svc argv fs fmt io raw = some (.frontend q trace)) :
    Startup.start svc argv fs fmt = some (.ok (q.start.fields,q.start.cfg,ByteArray.empty)) ∧
    Diagnostics.FirstFailure q.start.cfg q.request q.failure ∧
    Delivery.readTime q.failure (raw.map ClockSites.Reading.event) = some q.elapsed ∧
    Delivery.seen trace = q.write.seen io := by
  obtain ⟨l,start,_,same,parsed,timed,rfl⟩ := run_iff.mp h
  have got := (CanonicalEntry.source (io := io) start).1
  rw [← same] at got parsed
  exact ⟨got,parsed,Delivery.read_time_iff.mpr timed.erase,by
    rw [FailureTrace.write_seen,← FailureTrace.Plan.script_exact q p.failure]
    rw [Plan.script,FailureTrace.send_exact]
    exact Delivery.diagnostic_seen ..⟩

/-- The failure script is the continuation of the original main launch.
The file expansion branch is ruled out by the checked probe on the argv. -/
theorem frontend_launch (h : run p svc argv fs fmt io raw = some (.frontend q trace))
    (benchmark : FailureRoute.Program p.entry.command.cli) (files : FailureRoute.Reads J) :
    Emit.play io (FailureRoute.launch benchmark p.entry.command.delivery svc files argv fs fmt
      (fun fields cfg => FailureTrace.send p.failure cfg fields.request q.options q.failure)) = trace := by
  obtain ⟨l,start,_,same,_,_,rfl⟩ := run_iff.mp h
  have ordinary := (CanonicalEntry.run_ok_iff.mp start).1
  have quiet := (CanonicalEntry.run_ok_iff.mp start).2.2.1
  have started := (CanonicalEntry.source (io := io) start).1
  rw [FailureRoute.launch_unexpanded _ _ _ _ _ _ _ _ ordinary.no_expansion,started]
  change Emit.play io (Delivery.withHeader p.entry.command.delivery l.val.fields.options.printConfig
      .empty (fun _ => FailureTrace.send p.failure l.val.cfg l.val.fields.request q.options q.failure)) = _
  rw [← same] at quiet ⊢
  rw [Delivery.withHeader,ite_eq_right (by simp [quiet])]
  exact Plan.script_exact q p.failure io

theorem config_launch (h : run p svc argv fs fmt io raw = some (.configuration trace))
    (benchmark : FailureRoute.Program p.entry.command.cli) (files : FailureRoute.Reads J)
    (next : Delivery.Continue) :
    Emit.play io (FailureRoute.launch benchmark p.entry.command.delivery svc files argv fs fmt next) = trace := by
  obtain ⟨_,refused,start,rfl⟩ := config_iff.mp h
  obtain ⟨fields,ordinary,_,failed⟩ := CanonicalEntry.run_error_iff.mp start
  simp [FailureRoute.launch_unexpanded _ _ _ _ _ _ _ _ ordinary.no_expansion,
    Startup.start,ordinary.decoded,failed,Except.map]

theorem startup_has_no_frontend
    (early : run p svc argv fs fmt io raw = some (.configuration trace)) :
    ∀ q other, run p svc argv fs fmt io raw ≠ some (.frontend q other) := by
  intro q other later
  rw [early] at later
  cases Option.some.inj later

theorem frontend_receipts
    (first : run p svc argv fs fmt io raw = some (.frontend q trace))
    (second : run p svc argv fs fmt otherIO raw = some (.frontend q otherTrace)) :
    Delivery.seen trace = Delivery.seen otherTrace ↔
      Delivery.count q.write.frame.size (io q.write.site q.write.frame) =
        Delivery.count q.write.frame.size (otherIO q.write.site q.write.frame) ∧
      (io q.write.site q.write.frame).fault = (otherIO q.write.site q.write.frame).fault := by
  rw [(source first).2.2.2,(source second).2.2.2]
  exact q.write.receipts io otherIO

theorem frontend_full (h : run p svc argv fs fmt io raw = some (.frontend q trace)) :
    Emit.observe trace = some ⟨q.write.code,
      if q.write.stdout then q.write.frame else ByteArray.empty,
      if q.write.stdout then ByteArray.empty else q.write.frame⟩ ↔
      (io q.write.site q.write.frame).fault = none ∧
      Delivery.count q.write.frame.size (io q.write.site q.write.frame) = q.write.frame.size := by
  rw [← Delivery.seen_process,(source h).2.2.2]
  exact q.write.returned io

theorem frontend_abort (h : run p svc argv fs fmt io raw = some (.frontend q trace))
    (fault : io q.write.site q.write.frame = .abort why count) :
    trace.stop = .abort why ∧ Emit.observe trace = none ∧
      Emit.stream .stdout trace.events =
        (if q.write.stdout then q.write.frame.extract 0 count else ByteArray.empty) ∧
      Emit.stream .stderr trace.events =
        (if q.write.stdout then ByteArray.empty else q.write.frame.extract 0 count) := by
  have committed := (source h).2.2.2
  rw [FailureTrace.Write.seen,fault] at committed
  have stop := congrArg Delivery.Seen.stop committed
  refine ⟨stop,Emit.abort_no_exit _ stop,?_,?_⟩
  · exact congrArg Delivery.Seen.out committed
  · exact congrArg Delivery.Seen.err committed

theorem frontend_short (h : run p svc argv fs fmt io raw = some (.frontend q trace))
    (short : io q.write.site q.write.frame = .short count) (missing : count < q.write.frame.size) :
    trace.stop = .exit q.write.code ∧
    Emit.observe trace ≠ some ⟨q.write.code,
      if q.write.stdout then q.write.frame else ByteArray.empty,
      if q.write.stdout then ByteArray.empty else q.write.frame⟩ := by
  have commit := (source h).2.2.2
  rw [FailureTrace.Write.seen,short] at commit
  refine ⟨congrArg Delivery.Seen.stop commit,fun delivered => ?_⟩
  have full := ((frontend_full h).mp delivered).2
  rw [short,Delivery.count,Nat.min_eq_left (Nat.le_of_lt missing)] at full
  exact missing.ne full

/-- Syntax takes the stderr route. Unsupported analysis returns a report,
so it uses the selected stdout writer and reaches policy if that writer returns. -/
theorem frontend_order (h : run p svc argv fs fmt io raw = some (.frontend q trace)) :
    trace.events = match q.failure with
      | .input _ _ => [(.analyze,.delivered),(.write .diagnostic q.write.frame,io .diagnostic q.write.frame)]
      | .unsupported _ _ =>
        [(.analyze,.delivered),(.render q.options.json,.delivered),
          (.write (Emit.body q.options.json) q.write.frame,io (Emit.body q.options.json) q.write.frame)] ++
          (if (io (Emit.body q.options.json) q.write.frame).fault.isNone
           then [(.policy q.options.ci.rule .unsupported,.delivered)] else []) := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := run_iff.mp h
  cases f : q.failure with
  | input side error =>
    cases receipt : io .diagnostic (Diagnostics.malformedBytes error) <;>
      simp [Plan.produce,Diagnostics.publication,Emit.reject,Emit.play,Emit.response,Emit.Trace.push,
        Emit.Receipt.fault,Plan.write,f,receipt]
  | unsupported side error =>
    cases receipt : io (Emit.body q.options.json)
        (Diagnostics.unsupportedBytes q.start.cfg q.request side error q.options) <;>
      simp [Plan.produce,Diagnostics.publication,Emit.play,Emit.response,Emit.Trace.push,
        Emit.Receipt.fault,Plan.write,f,receipt]

def side : FrontendFailure → Side
  | .input side _ | .unsupported side _ => side

/-- The caller may compare a diagnostic label and visible streams after
execution. These claims play no role in selecting the diagnostic. -/
def verifyFrontend (p : Program pin) (svc : Startup.Services) (argv : List String)
    (fs : Services I S) (fmt : Format I S) (io : Emit.Service)
    (raw : List ClockSites.Reading) (expected : Side) (visible : Delivery.Seen) : Bool :=
  match run p svc argv fs fmt io raw with
  | some (.frontend q trace) => decide (side q.failure = expected ∧ Delivery.seen trace = visible)
  | _ => false

theorem verify_frontend_iff (expected : Side) (visible : Delivery.Seen) :
    verifyFrontend p svc argv fs fmt io raw expected visible = true ↔
      ∃ q trace, run p svc argv fs fmt io raw = some (.frontend q trace) ∧
        side q.failure = expected ∧ q.write.seen io = visible := by
  cases h : run p svc argv fs fmt io raw with
  | none => simp [verifyFrontend,h]
  | some result =>
    cases result with
    | configuration => simp [verifyFrontend,h]
    | frontend q trace => simp [verifyFrontend,h,(source h).2.2.2]

theorem inconsistent_side (h : verifyFrontend p svc argv fs fmt io raw expected visible = true)
    (wrong : other ≠ expected) :
    verifyFrontend p svc argv fs fmt io raw other visible = false := by
  refine Bool.eq_false_iff.mpr fun bad => ?_
  obtain ⟨q,t,ran,s,_⟩ := (verify_frontend_iff ..).mp h
  obtain ⟨q',t',ran',s',_⟩ := (verify_frontend_iff ..).mp bad
  obtain ⟨rfl,rfl⟩ := Exit.frontend.inj (Option.some.inj (ran.symm.trans ran'))
  exact wrong (s'.symm.trans s)

end RegexRel.SourceRelation.Checked.CanonicalFailures
