module
public import RegexRel.SourceMatch.Fix04.Route

public import RegexRel.SourceMatch.Trust.Ownership
public import RegexRel.SourceMatch.Trust.Frontend
public import RegexRel.SourceRelation.Checked.Flags
public import RegexRel.RelationEvidence.Release

/-! Recover a checked delivery from the original request, raw certificate
bytes and one whole clock trace. A supplied row count or graph never
directs a read. The trusted record budget is decremented before the next
local step. External arguments, clock capture and successful delivery
remain explicit contracts in the process theorem. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.SourceProcess

open RelationEvidence
open RustSearchMachine (Query)
open RustSearchDriver (Report)
open RegexAbsenceCertificate (Prepared)
open SourceMatch

variable {q : Query}

/-- A streaming prefix comparison that retains the rows needed to bind
the observed poll sites. The terminal row consumes all remaining bytes. -/
def collect (i : Input q) : Nat → Cursor q → Wire.Bytes → Option (List Row)
  | 0, _, _ => none
  | budget + 1, current, bytes => do
    let here := recordStep i current
    let rest ← Wire.remove (Wire.row here) bytes
    match ← RelationEvidence.next i current with
    | .inl result =>
      if 0 < budget ∧ rest = Wire.row (terminal i result)
      then some [here, terminal i result] else none
    | .inr after => return here :: (← collect i budget after rest)

variable {i : Input q} {budget : Nat} {current : Cursor q} {bytes : Wire.Bytes}
  {rows : List Row} {report : Report q}

theorem collect_sound (read : collect i budget current bytes = some rows) :
    bytes = rows.flatMap Wire.row ∧ rows.length ≤ budget ∧
    ∃ r, verify i rows current = some r := by
  induction budget generalizing current bytes rows with
  | zero => cases read
  | succ n ih =>
    rw [collect] at read
    obtain ⟨later, consumed, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨step, advanced, read⟩ := Option.bind_eq_some_iff.mp read
    rw [Wire.remove_iff] at consumed
    cases step with
    | inl r =>
      change (if 0 < n ∧ later = Wire.row (terminal i r) then
        some [recordStep i current, terminal i r] else none) = some rows at read
      split at read
      · rename_i endRow
        cases read
        exact ⟨by simp [consumed, endRow.2], Nat.succ_le_succ endRow.1, r,
          by simp [verify, advanced]⟩
      · cases read
    | inr after =>
      obtain ⟨tail, accepted, pair⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨encoded, fits, r, verified⟩ := ih (current := after) (bytes := later) accepted
      cases pair
      exact ⟨by simp [consumed, encoded], Nat.succ_le_succ fits, r,
        by simp [verify, advanced, verified]⟩

theorem collect_complete (verified : verify i rows current = some report)
    (fits : rows.length ≤ budget) :
    collect i budget current (rows.flatMap Wire.row) = some rows := by
  induction rows generalizing budget current with
  | nil => cases verified
  | cons row tail ih =>
    cases budget with
    | zero => simp at fits
    | succ n =>
      have small : tail.length ≤ n := Nat.le_of_succ_le_succ fits
      rw [verify] at verified
      split at verified
      · rename_i head
        subst row
        have eq : Wire.remove (Wire.row (recordStep i current))
            ((recordStep i current :: tail).flatMap Wire.row) = some (tail.flatMap Wire.row) :=
          Wire.remove_iff.mpr (by simp)
        simp only [collect, eq]
        cases h : RelationEvidence.next i current with
        | none => simp [h] at verified
        | some step =>
          cases step with
          | inl stop =>
            simp [h] at verified
            obtain ⟨rfl, rfl⟩ := verified
            have pos : 0 < n := small
            simp [pos]
          | inr after =>
            simp [h] at verified
            simp [ih verified small]
      · cases verified

def recover (context : Context) (i : Input q) (file : ByteArray) :
    Option (Schema.Envelope (List Row)) := do
  if file.size ≤ context.limits.bytes ∧ 0 < i.cap then
    let trust := expected context i
    let rest ← Wire.remove (Wire.header trust.header) file.data.toList
    let cursor ← first i
    let rows ← collect i context.limits.records cursor rest
    return Schema.wrap trust rows
  else none

variable {context : Context} {file : ByteArray} {record : Schema.Envelope (List Row)}

theorem recover_sound (ok : recover context i file = some record) :
    file.data.toList = Wire.encode record.header record.payload ∧
    ∃ r, Wire.readFile context i file = some r ∧ check i record.payload = some r := by
  unfold recover at ok
  split at ok
  · rename_i limits
    obtain ⟨tail, consumed, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨cursor, started, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rs, received, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨encoding, fits, r, verified⟩ := collect_sound received
    cases ok
    have encoded : file.data.toList = Wire.encode (expected context i).header rs := by
      rw [Wire.remove_iff.mp consumed, encoding]; rfl
    have accepts : check i rs = some r := by simp [check,limits.2,started,verified]
    exact ⟨encoded,r,Wire.file_exact.mpr ⟨limits.1, rs, fits, encoded, accepts⟩,accepts⟩
  · cases ok

theorem recover_complete (ok : Wire.readFile context i file = some report) :
    ∃ record, recover context i file = some record ∧ check i record.payload = some report := by
  obtain ⟨size, rs, fits, encoded, checked⟩ := Wire.file_exact.mp ok
  refine ⟨Schema.wrap (expected context i) rs, ?_, checked⟩
  have pos := (check_sound checked).1
  simp only [check,pos,↓reduceIte] at checked
  obtain ⟨cursor,started,verified⟩ := Option.bind_eq_some_iff.mp checked
  have read : Wire.remove (Wire.header (expected context i).header) file.data.toList =
      some (rs.flatMap Wire.row) := Wire.remove_iff.mpr encoded
  simp [recover,size,pos,read,started,collect_complete verified fits]

def readTrace (context : Context) (b : Prepared) (cap deadline : Nat)
    (events : List Clock.Event) (file : ByteArray) : Option (Schema.Envelope (List Row)) := do
  let (front,rest) ← Clock.readPrefix events
  let (polls,_) := Clock.readPolls rest
  recover context (inputFor b cap deadline (Clock.supply front.searchOrigin polls)) file

def inspect (ctx : Canonical.Context) (context : Context)
    (front : Trust.Frontend.Image ctx.pin.mir) (events : List Clock.Event) (file : ByteArray) :
    Option MatchCLI.Process := do
  let (_,b) ← Trust.Frontend.checked front ctx.cfg ctx.first context.request
  let cap := ctx.cfg.cap.toNat
  let deadline := ctx.cfg.deadline.toNat
  let record ← readTrace context b cap deadline events file
  let timed ← checkTimed context b cap deadline events record
  if timed.remaining = [] then
    let opts := {ctx.options with phases := timed.trace.phases, rendering := timed.trace.rendering}
    let reply := RustNfaBackend.project b.profile timed.worker
    let bytes := Publication.frame context.policy cap deadline opts context.request b reply
    return ⟨Publication.code opts reply, bytes, ByteArray.empty⟩
  else none

variable {ctx : Canonical.Context} {front : Trust.Frontend.Image ctx.pin.mir}
  {events : List Clock.Event} {out : MatchCLI.Process}

theorem readTrace_events (context : Context) (b : Prepared) (cap deadline : Nat)
    (trace : Clock.Trace) (file : ByteArray) :
    readTrace context b cap deadline trace.events file =
      recover context (inputFor b cap deadline trace.clock) file := by
  have read : Clock.readPrefix trace.events =
      some (trace.frontend, trace.polls.map Clock.Poll.event ++ trace.terminal.events) := by
    rw [Clock.Trace.events,List.append_assoc,Clock.readPrefix_events]
  have polls := Clock.readPolls_events trace.polls trace.terminal []
  simp only [List.append_nil] at polls
  simp only [readTrace,read,Bind.bind,Option.bind,polls]
  rfl

/-- Binding from the reconstructed record to the actual file, with total
consumption of all external events. -/
theorem inspected (ok : inspect ctx context front events file = some out) :
    let cap := ctx.cfg.cap.toNat
    let deadline := ctx.cfg.deadline.toNat
    ∃ query, ∃ b : Prepared, ∃ record, ∃ timed : Clock.Result b.query,
      Trust.Frontend.checked front ctx.cfg ctx.first context.request = some (query,b) ∧
      recover context (inputFor b cap deadline timed.trace.clock) file = some record ∧
      checkTimed context b cap deadline events record = some timed ∧
      events = timed.trace.events ∧ timed.remaining = [] ∧
      checkDelivery context ctx.options b cap deadline events record = some out := by
  unfold inspect at ok
  obtain ⟨⟨query,b⟩,prepared,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨record,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨timed,accepted,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · rename_i done
    have all := (timed_sound accepted).1
    rw [done,List.append_nil] at all
    rw [all,readTrace_events] at read
    refine ⟨query,b,record,timed,prepared,read,accepted,all,done,?_⟩
    simp only [checkDelivery,accepted,Bind.bind,Option.bind_some]
    exact ok
  · cases ok

theorem inspect_complete {query : RegexScalarCodec.QueryInput} {b : Prepared}
    {timed : Clock.Result b.query}
    (prepared : Trust.Frontend.checked front ctx.cfg ctx.first context.request = some (query,b))
    (read : recover context (inputFor b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat timed.trace.clock)
      file = some record)
    (accepted : checkTimed context b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat events record = some timed)
    (done : timed.remaining = []) :
    inspect ctx context front events file =
      checkDelivery context ctx.options b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat events record := by
  have all := (timed_sound accepted).1
  rw [done,List.append_nil] at all
  have encoded : readTrace context b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat events file =
      some record := by rw [all,readTrace_events,read]
  simp only [inspect,checkDelivery,prepared,Bind.bind,Option.bind_some,encoded,accepted,done,↓reduceIte]

/-- A single successful read verifies the actual bytes against the
independent bounded reader. -/
theorem checked_file {b : Prepared} {cap deadline : Nat} {timed : Clock.Result b.query}
    (read : recover context (inputFor b cap deadline timed.trace.clock) file = some record)
    (accepted : checkTimed context b cap deadline events record = some timed) :
    Wire.readFile context (inputFor b cap deadline timed.trace.clock) file = some timed.worker := by
  obtain ⟨_, r, raw, checked⟩ := recover_sound read
  have same := (bound_exact.mp (timed_sound accepted).2.2.2).2
  rw [Option.some.inj (checked.symm.trans same)] at raw
  exact raw

/-- For fixed external events and request there is only one accepted
wire image, even if two publications happen to be indistinguishable. -/
theorem unique_file {other : ByteArray} {second : MatchCLI.Process}
    (left : inspect ctx context front events file = some out)
    (right : inspect ctx context front events other = some second) :
    file = other ∧ out = second := by
  obtain ⟨x,b,a,t,hx,ha,ht,_,_,_⟩ := inspected left
  obtain ⟨y,c,d,u,hy,hd,hu,_,_,_⟩ := inspected right
  cases Option.some.inj (hx.symm.trans hy)
  have sameClock : t.trace.clock = u.trace.clock := by
    have e1 := (timed_sound ht).1
    have e2 := (timed_sound hu).1
    have clock : ∀ (v : Clock.Result b.query), events = v.trace.events ++ v.remaining →
        (Clock.readPrefix events).map (fun (z,p) =>
          Clock.supply z.searchOrigin (Clock.readPolls p).1) = some v.trace.clock := by
      intro v e
      have eq : Clock.readPrefix events = some (v.trace.frontend,
          v.trace.polls.map Clock.Poll.event ++ v.trace.terminal.events ++ v.remaining) := by
        rw [e,Clock.Trace.events,List.append_assoc,List.append_assoc,Clock.readPrefix_events,List.append_assoc]
      rw [eq,Option.map_some]
      simp only [Clock.readPolls_events]
      rfl
    exact Option.some.inj ((clock t e1).symm.trans (clock u e2))
  have one := checked_file ha ht
  have two := checked_file hd hu
  rw [sameClock] at one
  have raw : file.data.toList = other.data.toList := by
    unfold Wire.readFile at one two
    split at one <;> try contradiction
    split at two <;> try contradiction
    exact (Wire.unique_bytes one two).1
  have eq : file = other := by
    cases file; cases other; congr 1
    exact Array.toList_inj.mp raw
  subst other
  exact ⟨rfl, Option.some.inj (left.symm.trans right)⟩

/-- Connect the byte reader, the actual flag order, and the event-derived
process. There is no parse, prepared graph, guessed verdict, row list,
per-phase duration, worker result or arithmetic room premise. The trusted
context fixes the source pins and grammar revision. -/
theorem inspect_sound {image : Image} {svc : Startup.Services} {exe : String} {xs : List String}
    {fs : MatchRelG3ConfigFile.Services I S} {o : MatchRelG3CliEndpoint.Options}
    (admitted : decode ctx.pin.mir = some image)
    (width : Observed.InRange context.request)
    (policy : context.policy = ctx.cfg.policy) (sizing : context.byteSize = Wire.measured)
    (accepted : inspect ctx context front events file = some out)
    (src : Flags.Admitted svc ((exe :: xs) ++ Startup.suffix context.request))
    (read : Flags.recognize ((exe :: xs) ++ Startup.suffix context.request) = some ⟨o,context.request⟩)
    (silent : o.printConfig = false)
    (effective : ∃ raw, (Config.load fs o.explicit).result = .ok raw ∧
      ctx.cfg.values = Config.writes o.flags raw ∧ RegexConfig.ValidConfig ctx.cfg.values)
    (settings : Startup.Settings ctx.options o ctx.cfg)
    (fmt : MatchRelG3CliEndpoint.Format I S) (same : ctx.second = ctx.first)
    (sent : ∀ bytes, ctx.io (Emit.body ctx.options.json) bytes = .delivered) :
    let cap := ctx.cfg.cap.toNat
    let deadline := ctx.cfg.deadline.toNat
    ∃ query, ∃ b : Prepared, ∃ timed : Clock.Result b.query, ∃ r : Publication.Result,
      let env := Observed.configure ctx timed.trace
      RelationModel.parse ctx.cfg.policy context.request = .ok query ∧
      RegexAbsenceCertificate.prepare ctx.first query = some b ∧
      Resource.prepareCheck cap b = true ∧
      events = timed.trace.events ∧ timed.trace.valid = true ∧
      Wire.readFile context (inputFor b cap deadline timed.trace.clock) file = some timed.worker ∧
      execute image b.profile cap deadline timed.trace.clock = some timed.worker ∧
      Observed.run image ctx context.request events = some r ∧
      Process.fromCapture env svc ((exe :: xs) ++ Startup.suffix context.request) fs fmt =
        some (.analyzed r) ∧
      Qualified env context.request query b r ∧
      r.reply = RustNfaBackend.project b.profile timed.worker ∧
      Emit.observe r.trace = some out ∧
      (RustSearchResources.Definitive timed.worker ↔
        RelationModel.Fit b.profile cap deadline timed.trace.clock) ∧
      (Stop.timedOut timed.worker.reason = true →
        0 < timed.worker.after.observations ∧
        (∀ k, k < timed.worker.after.observations - 1 → timed.trace.clock k < deadline) ∧
        deadline ≤ timed.trace.clock (timed.worker.after.observations - 1) ∧
        r.reply.verdict = none ∧ ¬RelationModel.Fit b.profile cap deadline timed.trace.clock) ∧
      (∀ parent rest, timed.worker.reason = .stateLimit parent rest →
        timed.worker.after.store.nodes.length = cap ∧ timed.worker.after.store.visited.length = cap + 1 ∧
        (∀ k, k < timed.worker.after.observations → timed.trace.clock k < deadline) ∧
        r.reply.verdict = none ∧ ¬RelationModel.Fit b.profile cap deadline timed.trace.clock) := by
  obtain ⟨query,b,record,timed,prepared,received,verified,consumed,_,delivered⟩ := inspected accepted
  obtain ⟨parsed,built,safe⟩ := (Trust.Frontend.checked_iff _ _ _ _ _ _ width).mp prepared
  have raw := checked_file received verified
  obtain ⟨ran,fit⟩ := Wire.file_refines admitted raw
  obtain ⟨ys,_,entry,reorder⟩ :=
    Flags.to_entry (ctx := Observed.configure ctx timed.trace) src read silent effective settings
  obtain ⟨r,observed,invoked,qualified,projected,agrees,_,late,full⟩ :=
    certified_process (ctx := ctx) admitted front.grammar.parsed front.compiled
      width policy sizing verified entry fmt parsed built same safe sent
  refine ⟨query,b,timed,r,parsed,built,safe,consumed,(timed_sound verified).2.1,
    raw,ran,observed,?_,qualified,projected,agrees.symm.trans delivered,fit,late,full⟩
  have transfer := Process.from_capture_exact (I := I) (S := S) (ctx := Observed.configure ctx timed.trace) admitted
  rw [transfer,reorder fmt,← transfer]
  exact invoked

/-! A direct runner for the source analysis. The independent evidence
reader above does not invoke this runner. Only the unary branch needs the
extra register projection. The shared preflight supplies its width proof. -/
structure Program (mir : String) where
  frontend : Trust.Frontend.Image mir
  image : Image
  worker : Checked.decode mir = some image
  frame : Trust.StorageFrames.Program
  storage : Trust.StorageFrames.checkedDecode mir = some frame

def load (mir : String) : Option (Program mir) := do
  let frontend ← Trust.Frontend.decode mir
  match h : Checked.decode mir with
  | none => none
  | some image =>
    match g : Trust.StorageFrames.checkedDecode mir with
    | none => none
    | some frame => some ⟨frontend,image,h,frame,g⟩

variable {mir : String}

def workers (p : Program mir) : Workers
  | .single _ => Trust.Ownership.execute p.frame p.image
  | .product .. => execute p.image

theorem workers_agree (p : Program mir) (b : Prepared) (cap deadline : Nat)
    (clock : RustSearchExpand.ObservationSupply) (safe : Resource.prepareCheck cap b = true) :
    workers p b.query b.profile cap deadline clock = execute p.image b.profile cap deadline clock := by
  cases b with
  | mk q profile =>
    cases q with
    | single g =>
      have width := (Resource.prepare_check_width cap ⟨.single g,profile⟩ safe).2
      exact (Trust.Ownership.execute_exact p.worker p.storage profile cap deadline clock
        width.positive width.transitions).trans (execute_exact p.worker profile cap deadline clock).symm
    | product => rfl

/-- Decode the selected receiver. The capture and route in the canonical
context have already passed the pin and domain checks. -/
def analyze (ctx : Canonical.Context) (p : Program ctx.pin.mir) (x : RelationModel.Request) :
    Option AnalysisReturn := do
  let selector ← SourceBridgeSelector.decode SourceMatch.Fix04.runner
  let route ← selector.resolve ctx.route
  if route ≠ canonical then none else
    match ← Trust.Frontend.read p.frontend ctx.cfg x with
    | .error error => return .frontend error
    | .ok query =>
      let b ← Trust.Frontend.build p.frontend ctx.first query
      if Resource.prepareCheck ctx.cfg.cap.toNat b then finish (workers p) ctx b else none

variable {p : Program ctx.pin.mir} {x : RelationModel.Request}
  {query : RegexScalarCodec.QueryInput} {b : Prepared}

theorem dispatch (p : Program ctx.pin.mir) (x : RelationModel.Request) :
    analyze ctx p x = (do
      match ← Trust.Frontend.read p.frontend ctx.cfg x with
      | .error error => return .frontend error
      | .ok query =>
        let b ← Trust.Frontend.build p.frontend ctx.first query
        if Resource.prepareCheck ctx.cfg.cap.toNat b then finish (workers p) ctx b else none) := by
  have selected := (SourceBridgeSelector.selector_resolves ctx.route).mpr ctx.accepted.1
  simp only [analyze,SourceBridgeSelector.checked_selector,Bind.bind,Option.bind,selected,
    ne_eq,not_true_eq_false,↓reduceIte]

theorem frontend_error {error : FrontendFailure}
    (failed : Trust.Frontend.read p.frontend ctx.cfg x = some (.error error)) :
    analyze ctx p x = some (.frontend error) := by
  rw [dispatch,failed]; rfl

theorem prepared_run
    (accepted : Trust.Frontend.checked p.frontend ctx.cfg ctx.first x = some (query,b)) :
    analyze ctx p x = finish (Process.workers p.image) ctx b := by
  unfold Trust.Frontend.checked at accepted
  obtain ⟨res,got,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  cases res with
  | error => contradiction
  | ok input =>
    obtain ⟨graph,built,accepted⟩ := Option.bind_eq_some_iff.mp accepted
    split at accepted
    · rename_i safe
      cases accepted
      rw [dispatch,got]
      simp only [Bind.bind,Option.bind,built,safe,↓reduceIte,finish,Process.workers,
        workers_agree p b _ _ _ safe]
    · contradiction

/-- Preflight and a positive canonical route suffice to supply a worker
trace, its first deadline site, validation and all four language results. -/
theorem from_text (width : Observed.InRange x) (same : ctx.second = ctx.first)
    (accepted : Trust.Frontend.checked p.frontend ctx.cfg ctx.first x = some (query,b)) :
    ∃ report, analyze ctx p x = some (.success report) ∧
      AnalysisResult (Process.workers p.image) ctx x query b report := by
  obtain ⟨parsed,built,safe⟩ := (Trust.Frontend.checked_iff _ _ _ _ _ _ width).mp accepted
  have wide : 1 ≤ ctx.cfg.policy.wordMax := by
    change 1 ≤ MatchRelG3CliEndpoint.wordMax
    decide
  obtain ⟨report,assured⟩ := canonical_analysis_complete (worker_refines p.worker) ctx x same wide
    (MatchRelG3CliEndpoint.unsigned_bound ctx.cfg.repeatLimit) parsed built
    (Resource.prepare_check_implies_room ctx b safe)
  obtain ⟨actual,_,ran,_,_,validated⟩ := assured.execution
  refine ⟨report,?_,assured⟩
  rw [prepared_run accepted]
  simp only [finish,Process.workers,ran,Bind.bind,Option.bind,validated]; rfl

theorem success_iff (width : Observed.InRange x) (same : ctx.second = ctx.first)
    (report : RustNfaBackend.BackendReport) :
    analyze ctx p x = some (.success report) ↔
      ∃ query b, Trust.Frontend.checked p.frontend ctx.cfg ctx.first x = some (query,b) ∧
        AnalysisResult (Process.workers p.image) ctx x query b report := by
  constructor
  · intro returned
    have prepared : ∃ q b, Trust.Frontend.checked p.frontend ctx.cfg ctx.first x = some (q,b) := by
      rw [dispatch] at returned
      obtain ⟨result,got,returned⟩ := Option.bind_eq_some_iff.mp returned
      cases result with
      | error => cases returned
      | ok a =>
        obtain ⟨graph,built,returned⟩ := Option.bind_eq_some_iff.mp returned
        split at returned
        · rename_i safe
          exact ⟨a,graph,by simp [Trust.Frontend.checked,got,built,safe]⟩
        · contradiction
    obtain ⟨input,graph,ready⟩ := prepared
    obtain ⟨r,h,proof⟩ := from_text width same ready
    cases h.symm.trans returned
    exact ⟨input,graph,ready,proof⟩
  · rintro ⟨input,graph,ready,expected⟩
    obtain ⟨r,h,proof⟩ := from_text width same ready
    cases proof.returned.symm.trans expected.returned
    exact h

/-- Without a startup or write premise, a successful byte inspection
already fixes the direct runner's report. The worker and validator receive
the same prepared graphs, and the input clock is replaced by observed
polls. The independence assertion concerns executable calls only. -/
theorem inspected_analysis (width : Observed.InRange context.request)
    (same : ctx.second = ctx.first)
    (accepted : inspect ctx context p.frontend events file = some out) :
    let cap := ctx.cfg.cap.toNat
    let deadline := ctx.cfg.deadline.toNat
    ∃ input, ∃ graph : Prepared, ∃ timed : Clock.Result graph.query,
      let env := Observed.configure ctx timed.trace
      let reply := RustNfaBackend.project graph.profile timed.worker
      events = timed.trace.events ∧
      Wire.readFile context (inputFor graph cap deadline timed.trace.clock) file = some timed.worker ∧
      workers p graph.query graph.profile cap deadline timed.trace.clock = some timed.worker ∧
      PinnedValidation.validatePrepared ctx.pin.files.builtin.publicFiles.nfa graph
        (beforeValidation timed.worker) = some (.ok reply) ∧
      analyze env p context.request = some (.success reply) ∧
      AnalysisResult (Process.workers p.image) env context.request input graph reply ∧
      out = ⟨Publication.code env.options reply,
        Publication.frame context.policy cap deadline env.options context.request graph reply,
        ByteArray.empty⟩ := by
  obtain ⟨input,graph,record,timed,ready,received,verified,all,_,delivered⟩ := inspected accepted
  have raw := checked_file received verified
  have ran := (Wire.file_refines p.worker raw).1
  change execute p.image graph.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat timed.trace.clock =
    some timed.worker at ran
  have safe := ((Trust.Frontend.checked_iff _ _ _ _ _ _ width).mp ready).2.2
  have checked := (bound_exact.mp (timed_sound verified).2.2.2).2
  have projected := validation_projects graph.profile timed.worker (fun word found =>
    (RelationEvidence.found_least checked found).1)
  have validated := PinnedValidation.validate_prepared_exact (SourceMatch.Fix04.ProcessPin.nfa_bound ctx.pin.loaded)
    graph (beforeValidation timed.worker)
  rw [projected] at validated
  let env := Observed.configure ctx timed.trace
  have result : analyze env p context.request =
      some (.success (RustNfaBackend.project graph.profile timed.worker)) := by
    rw [prepared_run (ctx := env) (p := p) ready]
    simp only [env,finish,Process.workers,Observed.configure,ran,Bind.bind,Option.bind,validated]
    rfl
  obtain ⟨actual,h,proof⟩ := from_text (ctx := env) (p := p) width same ready
  cases h.symm.trans result
  refine ⟨input,graph,timed,all,raw,(workers_agree p graph _ _ _ safe).trans ran,
    validated,result,proof,?_⟩
  simp only [checkDelivery, verified, Bind.bind, Option.bind_some] at delivered
  exact (Option.some.inj delivered).symm

end RegexRel.SourceRelation.Checked.SourceProcess
