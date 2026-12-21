module

public import RegexRel.SourceRelation.Checked.Pipeline
public import RegexRel.SourceRelation.Checked.ResourcePlan
public import RegexRel.SourceRelation.Checked.FrontendStorage
public import RegexRel.SourceRelation.Checked.SearchStorage

/-! A sufficient input check for analysis payload in bytes. The parser
runs before the graphs are built. Search and validation then share the
remaining allowance after reserving both ASTs and both graphs. Rejection
is failure to certify a run. An admitted run can still return UNKNOWN. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.QualifiedProcess

open SourceMatch RelationEvidence
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open RelationModel (Request)
open RustNfaArena (Resources)
open Resource.LiveStorage (Policy)

def need (p : Policy) (rs : Resources) (x : Request) (q : QueryInput) (b : Prepared) (cap : Nat) :=
  ResourcePlan.peak (FrontendStorage.peak rs x q) (FrontendStorage.retained rs q)
    (SearchStorage.peak p b.query cap)

def allowed (p : Policy) (rs : Resources) (x : Request) (q : QueryInput) (b : Prepared)
    (cap budget : Nat) : Bool :=
  FrontendStorage.guard rs x q budget && decide (FrontendStorage.retained rs q ≤ budget) &&
    SearchStorage.check p b cap (budget - FrontendStorage.retained rs q)

variable {p : Policy} {rs : Resources} {x : Request} {q : QueryInput} {b : Prepared}
  {cap budget : Nat}

theorem allowed_iff :
    allowed p rs x q b cap budget = true ↔
    FrontendStorage.static rs x q = true ∧ Resource.prepareCheck cap b = true ∧
      SearchStorage.adequate p = true ∧ SearchStorage.peak p b.query cap ≤ MatchRelG3CliEndpoint.wordMax ∧
      budget < 2^64 ∧ need p rs x q b cap ≤ budget := by
  simp only [allowed,Bool.and_eq_true,FrontendStorage.guard_iff,decide_eq_true_eq,
    SearchStorage.check_iff,need,ResourcePlan.covers]
  constructor
  · rintro ⟨⟨⟨a,e,f⟩,g⟩,b,c,d,h⟩
    exact ⟨a,b,c,d,e,f,g,h⟩
  · rintro ⟨a,b,c,d,e,f,g,h⟩
    exact ⟨⟨⟨a,e,f⟩,g⟩,b,c,d,h⟩

theorem least (ok : allowed p rs x q b cap budget = true) (n : Nat) :
    allowed p rs x q b cap n = true ↔ n < 2^64 ∧ need p rs x q b cap ≤ n := by
  obtain ⟨a,b,c,d,_,_⟩ := allowed_iff.mp ok
  simp only [allowed_iff,a,b,c,d,true_and]

theorem one_short (ok : allowed p rs x q b cap budget = true)
    (pos : 0 < need p rs x q b cap) :
    allowed p rs x q b cap (need p rs x q b cap - 1) = false := by
  rw [Bool.eq_false_iff,ne_eq,least ok]
  omega

variable {ctx : Canonical.Context} {program : Pipeline.Program ctx.pin.mir}

/-- No graph, witness, output, poll stream or capacity usage is supplied by the file. -/
def preflight (ctx : Canonical.Context) (program : Pipeline.Program ctx.pin.mir)
    (p : Policy) (x : Request) (budget : Nat) : Option (QueryInput × Prepared) := do
  let .ok q ← Trust.ClassEscape.read program.parser ctx.cfg x | none
  if FrontendStorage.guard ctx.first x q budget then
    let b ← Trust.Frontend.build program.base.frontend ctx.first q
    if allowed p ctx.first x q b ctx.cfg.cap.toNat budget then some (q,b) else none
  else none

theorem preflight_iff :
    preflight ctx program p x budget = some (q,b) ↔
      Trust.Frontend.checked program.base.frontend ctx.cfg ctx.first x = some (q,b) ∧
      allowed p ctx.first x q b ctx.cfg.cap.toNat budget = true := by
  unfold preflight Trust.Frontend.checked
  rw [Trust.ClassEscape.read_exact _ _ _ _ program.same]
  constructor
  · intro ok
    obtain ⟨result,parsed,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases result with
    | error => contradiction
    | ok input =>
      dsimp only at ok
      split at ok
      · obtain ⟨built,got,ok⟩ := Option.bind_eq_some_iff.mp ok
        split at ok
        · rename_i h
          cases ok
          exact ⟨by simp [parsed,got,(allowed_iff.mp h).2.1],h⟩
        · contradiction
      · contradiction
  · rintro ⟨ok,h⟩
    obtain ⟨result,parsed,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases result with
    | error => contradiction
    | ok input =>
      obtain ⟨built,got,ok⟩ := Option.bind_eq_some_iff.mp ok
      split at ok
      · cases ok
        have guard := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1 |>.1
        simp [parsed,guard,got,h]
      · contradiction

theorem budget_range (ok : preflight ctx program p x budget = some (q,b)) (n : Nat) :
    preflight ctx program p x n = some (q,b) ↔
      n < 2^64 ∧ need p ctx.first x q b ctx.cfg.cap.toNat ≤ n := by
  obtain ⟨ready,covered⟩ := preflight_iff.mp ok
  rw [preflight_iff,least covered, and_iff_right ready]

theorem prepared (ok : preflight ctx program p x budget = some (q,b)) :
    RelationModel.parse ctx.cfg.policy x = .ok q ∧ RegexAbsenceCertificate.prepare ctx.first q = some b ∧
    Resource.prepareCheck ctx.cfg.cap.toNat b = true ∧
    FrontendStorage.Covered ctx.first x q b budget ∧
    SearchStorage.check p b ctx.cfg.cap.toNat (budget - FrontendStorage.retained ctx.first q) = true := by
  obtain ⟨ready,passed⟩ := preflight_iff.mp ok
  have width := FrontendStorage.inRange (allowed_iff.mp passed).1
  obtain ⟨parsed,built,safe⟩ := (Trust.Frontend.checked_iff _ _ _ _ _ _ width).mp ready
  obtain ⟨first,last⟩ := (Bool.and_eq_true _ _).mp passed
  obtain ⟨graph,found,proof⟩ :=
    FrontendStorage.sound (cfg := ctx.cfg) parsed ((Bool.and_eq_true _ _).mp first).1
  cases built.symm.trans found
  exact ⟨parsed,built,safe,proof,last⟩

theorem overlap (ok : preflight ctx program p x budget = some (q,b))
    (scratch : Nat) (fit : scratch ≤ SearchStorage.peak p b.query ctx.cfg.cap.toNat) :
    FrontendStorage.resident q b + scratch ≤ budget ∧
    (BitVec.ofNat 64 (FrontendStorage.resident q b) + BitVec.ofNat 64 scratch).toNat =
      FrontendStorage.resident q b + scratch := by
  have proof := (prepared ok).2.2.2.1
  have limit := (budget_range ok budget).mp ok
  have size := (ResourcePlan.two_phases limit.2 (Nat.le_refl _) proof.live fit).2
  refine ⟨size,?_⟩
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show FrontendStorage.resident q b < 2^64 by omega),
    Nat.mod_eq_of_lt (show scratch < 2^64 by omega),Nat.mod_eq_of_lt (size.trans_lt limit.1)]

theorem room (ok : preflight ctx program p x budget = some (q,b)) : Canonical.Room ctx b :=
  Resource.prepare_check_implies_room ctx b (prepared ok).2.2.1

structure Certified (ctx : Canonical.Context) (program : Pipeline.Program ctx.pin.mir)
    (p : Policy) (x : Request) (q : QueryInput) (b : Prepared) (budget : Nat)
    (worker : RustSearchDriver.Report b.query) : Prop where
  front : FrontendStorage.Covered ctx.first x q b budget
  counts : Canonical.Room ctx b
  trace : SearchStorage.Certificate p b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
    (budget - FrontendStorage.retained ctx.first q) ctx.clock worker
  live : FrontendStorage.resident q b + SearchStorage.peak p b.query ctx.cfg.cap.toNat ≤ budget
  executed : Pipeline.workers program b.query b.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
    ctx.clock = some worker
  validated : WitnessReplay.validateRun program.validator b ctx.cfg.cap.toNat worker =
    some (.ok (RustNfaBackend.project b.profile worker))
  analysis : Pipeline.analyze ctx program x = some (.success (RustNfaBackend.project b.profile worker))
  meaning : AnalysisResult (Process.workers program.base.image) ctx x q b
    (RustNfaBackend.project b.profile worker)

theorem certify (ok : preflight ctx program p x budget = some (q,b))
    (same : ctx.second = ctx.first) :
    ∃ worker, Checked.execute program.base.image b.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
      ctx.clock = some worker ∧ Certified ctx program p x q b budget worker := by
  obtain ⟨_,_,safe,front,passed⟩ := prepared ok
  obtain ⟨w,ran,trace⟩ := SearchStorage.checked_run program.base.worker _ _ _ ctx.cfg.deadline.toNat
    _ ctx.clock passed
  have valid := WitnessReplay.validate_run_projects program.validator b program.base.worker
    ctx.accepted.2.2 ran
  have checked := (preflight_iff.mp ok).1
  have success : Pipeline.analyze ctx program x = some (.success (RustNfaBackend.project b.profile w)) := by
    rw [Pipeline.analyze_exact,SourceProcess.prepared_run checked,← Pipeline.finish_exact ctx program b safe]
    simp only [Pipeline.finish,Pipeline.workers_agree program b _ _ _ safe,ran,Bind.bind,Option.bind,valid]
    rfl
  obtain ⟨report,returned,proof⟩ := Pipeline.from_text (p := program) front.source same checked
  cases returned.symm.trans success
  exact ⟨w,ran,front,room ok,trace,(overlap ok _ le_rfl).1,
    (Pipeline.workers_agree program b _ _ _ safe).trans ran,valid,success,proof⟩

/-- An extra mechanical check ties the last debit to both exits of the
admitted wrapper. Ordinary cleanup is an explicit library contract. -/
theorem settled (ok : preflight ctx program p x budget = some (q,b))
    (release : FrontendStorage.releaseGuard ctx.pin.mir (FrontendStorage.binary x) = true) :
    FrontendStorage.Epilogues ctx.pin.mir (FrontendStorage.binary x)
        ((FrontendStorage.charges q b.query).map Prod.fst) ∧
      ((FrontendStorage.charges q b.query).map Prod.fst).Nodup ∧
      FrontendStorage.Settles (FrontendStorage.charges q b.query) (FrontendStorage.resident q b) :=
  FrontendStorage.after_validation (prepared ok).2.2.2.1 release

variable {context : Context} {events : List Clock.Event} {file : ByteArray} {out : MatchCLI.Process}

/-- Only the trees determine the graph slot ceilings. This operation leaves
the source pin, route, configuration, clock, options and service unchanged. -/
abbrev allocate (ctx : Canonical.Context) (q : QueryInput) : Canonical.Context :=
  {ctx with first := FrontendStorage.reserve q, second := FrontendStorage.reserve q}

/-- Plan the common arena and analysis payload from the original operands.
The two external slot fields of the context are never read. -/
def automatic (ctx : Canonical.Context) (program : Pipeline.Program ctx.pin.mir)
    (p : Policy) (x : Request) : Option (QueryInput × Prepared × Nat) := do
  let .ok input ← Trust.ClassEscape.read program.parser ctx.cfg x | none
  let rs := FrontendStorage.reserve input
  if FrontendStorage.static rs x input then
    let graph ← Trust.Frontend.build program.base.frontend rs input
    let n := need p rs x input graph ctx.cfg.cap.toNat
    if allowed p rs x input graph ctx.cfg.cap.toNat n then some (input,graph,n) else none
  else none

theorem automatic_iff :
    automatic ctx program p x = some (q,b,budget) ↔
      preflight (allocate ctx q) program p x budget = some (q,b) ∧
        budget = need p (FrontendStorage.reserve q) x q b ctx.cfg.cap.toNat := by
  unfold automatic
  constructor
  · intro ok
    obtain ⟨result,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases result with
    | error => contradiction
    | ok a =>
      dsimp only at ok
      split at ok
      · obtain ⟨g,built,ok⟩ := Option.bind_eq_some_iff.mp ok
        split at ok
        · rename_i h
          cases ok
          have guard := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1 |>.1
          refine ⟨?_,rfl⟩
          simp only [preflight,allocate,read,Bind.bind,Option.bind,guard,↓reduceIte,built,h]
        · contradiction
      · contradiction
  · rintro ⟨ok,rfl⟩
    obtain ⟨ready,admitted⟩ := preflight_iff.mp ok
    obtain ⟨stat,_,_⟩ := allowed_iff.mp admitted
    obtain ⟨parsed,built,_⟩ := prepared ok
    have read := (Trust.ClassEscape.read_exact program.parser ctx.cfg x program.base.frontend
      program.same).trans ((Trust.Frontend.read_iff _ _ _ q (FrontendStorage.inRange stat)).mpr parsed)
    have graph := (Trust.Frontend.build_exact program.base.frontend (FrontendStorage.reserve q) q).trans built
    simp only [read,Bind.bind,Option.bind,stat,↓reduceIte,graph,admitted]

theorem automatic_run (ok : automatic ctx program p x = some (q,b,budget)) :
    let env := allocate ctx q
    (∀ n, preflight env program p x n = some (q,b) ↔ n < 2^64 ∧ budget ≤ n) ∧
    (∀ rs, FrontendStorage.layouts rs q = true →
      env.first.stateSlots ≤ rs.stateSlots ∧ env.first.edgeSlots ≤ rs.edgeSlots) ∧
    ∃ worker, Certified env program p x q b budget worker := by
  obtain ⟨ready,rfl⟩ := automatic_iff.mp ok
  obtain ⟨w,_,result⟩ := certify ready rfl
  exact ⟨budget_range ready,fun _ fits => (FrontendStorage.reserve_minimal fits).2,w,result⟩

/-- With the same parsed input and prepared graph, failure at a smaller
allowance leaves the actual admitted analysis unchanged. -/
theorem below_budget (ok : automatic ctx program p x = some (q,b,budget)) {n : Nat}
    (short : n < budget) :
    preflight (allocate ctx q) program p x n = none ∧
      ∃ report, Pipeline.analyze (allocate ctx q) program x = some (.success report) := by
  obtain ⟨threshold,_,w,proof⟩ := automatic_run ok
  refine ⟨?_,_,proof.analysis⟩
  cases h : preflight (allocate ctx q) program p x n with
  | none => rfl
  | some pair =>
    obtain ⟨a,g⟩ := pair
    have left := (preflight_iff.mp (automatic_iff.mp ok).1).1
    cases left.symm.trans (preflight_iff.mp h).1
    exact (Nat.not_le_of_lt short ((threshold n).mp h).2).elim


def consume (ctx : Canonical.Context) (context : Context) (b : Prepared)
    (events : List Clock.Event) (file : ByteArray) : Option MatchCLI.Process := do
  let cap := ctx.cfg.cap.toNat
  let deadline := ctx.cfg.deadline.toNat
  let record ← SourceProcess.readTrace context b cap deadline events file
  let timed ← checkTimed context b cap deadline events record
  if timed.remaining = [] then
    let opts := {ctx.options with phases := timed.trace.phases, rendering := timed.trace.rendering}
    let reply := RustNfaBackend.project b.profile timed.worker
    let bytes := Publication.frame context.policy cap deadline opts context.request b reply
    return ⟨Publication.code opts reply, bytes, ByteArray.empty⟩
  else none

/-- The independent consumer parses once, checks the allowance, then reads
the bounded file and consumes the complete event stream. -/
def inspect (ctx : Canonical.Context) (context : Context)
    (program : Pipeline.Program ctx.pin.mir) (p : Policy) (budget : Nat)
    (events : List Clock.Event) (file : ByteArray) :
    Option MatchCLI.Process := do
  let (_,b) ← preflight ctx program p context.request budget
  consume ctx context b events file

theorem inspect_iff :
    inspect ctx context program p budget events file = some out ↔
      (∃ q b, preflight ctx program p context.request budget = some (q,b)) ∧
      SourceProcess.inspect ctx context program.base.frontend events file = some out := by
  cases h : preflight ctx program p context.request budget with
  | none => simp [inspect,h]
  | some pair =>
    obtain ⟨a,g⟩ := pair
    have ready := (preflight_iff.mp h).1
    simp only [inspect,consume,SourceProcess.inspect,h,ready]
    exact (and_iff_right ⟨a,g,rfl⟩).symm

theorem refusal (h : preflight ctx program p context.request budget = none) :
    inspect ctx context program p budget events file = none := by
  simp [inspect,h]

theorem inspected (accepted : inspect ctx context program p budget events file = some out)
    (same : ctx.second = ctx.first) :
    let cap := ctx.cfg.cap.toNat
    let deadline := ctx.cfg.deadline.toNat
    ∃ input, ∃ graph : Prepared, ∃ timed : Clock.Result graph.query,
      let env := Observed.configure ctx timed.trace
      let reply := RustNfaBackend.project graph.profile timed.worker
      events = timed.trace.events ∧ timed.remaining = [] ∧
      preflight ctx program p context.request budget = some (input,graph) ∧
      Wire.readFile context (inputFor graph cap deadline timed.trace.clock) file = some timed.worker ∧
      Certified env program p context.request input graph budget timed.worker ∧
      out = ⟨Publication.code env.options reply,
        Publication.frame context.policy cap deadline env.options context.request graph reply,
        ByteArray.empty⟩ := by
  obtain ⟨⟨q,b,ok⟩,read⟩ := inspect_iff.mp accepted
  obtain ⟨a,g,record,timed,ready,received,verified,all,done,delivered⟩ := SourceProcess.inspected read
  cases (preflight_iff.mp ok).1.symm.trans ready
  have raw := SourceProcess.checked_file received verified
  have ran := (Wire.file_refines program.base.worker raw).1
  let env := Observed.configure ctx timed.trace
  obtain ⟨worker,actual,cert⟩ := certify (ctx := env) (program := program) ok same
  cases actual.symm.trans ran
  refine ⟨q,b,timed,all,done,ok,raw,cert,?_⟩
  simp only [checkDelivery, verified, Bind.bind, Option.bind_some] at delivered
  exact (Option.some.inj delivered).symm

theorem unique_file {other : ByteArray} {second : MatchCLI.Process} {p' : Policy} {n : Nat}
    (a : inspect ctx context program p budget events file = some out)
    (b : inspect ctx context program p' n events other = some second) :
    file = other ∧ out = second :=
  SourceProcess.unique_file (inspect_iff.mp a).2 (inspect_iff.mp b).2

/-- Original flags and successful delivery connect the independent
resource check to the same event-derived process and exact stop. -/
theorem inspect_sound {svc : Startup.Services} {exe : String} {xs : List String}
    {fs : MatchRelG3ConfigFile.Services I S} {o : MatchRelG3CliEndpoint.Options}
    (policy : context.policy = ctx.cfg.policy) (sizing : context.byteSize = Wire.measured)
    (accepted : inspect ctx context program p budget events file = some out)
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
      execute program.base.image b.profile cap deadline timed.trace.clock = some timed.worker ∧
      Observed.run program.base.image ctx context.request events = some r ∧
      Process.fromCapture env svc ((exe :: xs) ++ Startup.suffix context.request) fs fmt =
        some (.analyzed r) ∧
      Certified env program p context.request query b budget timed.worker ∧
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
  obtain ⟨⟨a,g,ok⟩,ins⟩ := inspect_iff.mp accepted
  obtain ⟨pa,pg,_,covered,_⟩ := prepared ok
  obtain ⟨query,b,timed,r,parsed,built,safe,ev,valid,raw,ran,observed,invoked,
    result,projected,delivered,fit,late,full⟩ :=
    SourceProcess.inspect_sound program.base.worker covered.source policy sizing ins
      src read silent effective settings fmt same sent
  cases pa.symm.trans parsed
  cases pg.symm.trans built
  let env := Observed.configure ctx timed.trace
  obtain ⟨worker,actual,cert⟩ := certify (ctx := env) (program := program) ok same
  cases actual.symm.trans ran
  exact ⟨a,g,timed,r,pa,pg,safe,ev,valid,raw,ran,observed,invoked,cert,result,projected,
    delivered,fit,late,full⟩

/-- A validated witness is the only variable-length report field. -/
def reportBytes (r : RustNfaBackend.BackendReport) : Nat :=
  match r.witness with
  | none => 0
  | some word => word.utf8ByteSize

theorem report_bound {worker : RustSearchDriver.Report b.query}
    (cert : Certified ctx program p x q b budget worker) :
    reportBytes (RustNfaBackend.project b.profile worker) ≤ WitnessReplay.allowance ctx.cfg.cap.toNat := by
  obtain ⟨_,_,_,_,trace⟩ := cert.trace.trace
  unfold RustNfaBackend.project
  cases h : worker.reason with
  | found w => exact (WitnessReplay.found_materializes trace w h).2.1
  | _ => exact Nat.zero_le _

/-- Reserve the witness buffer and allow simultaneous old and fresh output
buffers. The limit can be set in advance. The actual frame length is checked
after rendering. Formatter internals and output transport remain external. -/
def publication (p : Policy) (rs : Resources) (x : Request) (q : QueryInput) (b : Prepared)
    (cap limit : Nat) : Nat :=
  ResourcePlan.peak (need p rs x q b cap)
    (FrontendStorage.retained rs q + p.vector.frozen 1 (WitnessReplay.allowance cap))
    (p.vector.resizing 1 limit)

def inspectOutput (ctx : Canonical.Context) (context : Context) (program : Pipeline.Program ctx.pin.mir)
    (p : Policy) (budget limit : Nat) (events : List Clock.Event) (file : ByteArray) :
    Option MatchCLI.Process := do
  let (q,b) ← preflight ctx program p context.request budget
  if publication p ctx.first context.request q b ctx.cfg.cap.toNat limit ≤ budget then
    let result ← consume ctx context b events file
    if result.out.size ≤ limit then some result else none
  else none

variable {limit : Nat}

theorem output_iff :
    inspectOutput ctx context program p budget limit events file = some out ↔
      inspect ctx context program p budget events file = some out ∧ out.out.size ≤ limit ∧
      ∃ q b, preflight ctx program p context.request budget = some (q,b) ∧
        publication p ctx.first context.request q b ctx.cfg.cap.toNat limit ≤ budget := by
  unfold inspectOutput
  constructor
  · intro ok
    obtain ⟨⟨a,g⟩,ready,ok⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at ok
    split at ok
    · rename_i fit
      obtain ⟨r,ran,ok⟩ := Option.bind_eq_some_iff.mp ok
      split at ok
      · rename_i bound
        cases ok
        exact ⟨by simp [inspect,ready,ran],bound,a,g,ready,fit⟩
      · contradiction
    · contradiction
  · rintro ⟨ran,bound,a,g,ready,fit⟩
    simp [inspect,ready] at ran
    simp [ready,fit,ran,bound]

theorem live_payload_sound (same : ctx.second = ctx.first)
    (ok : inspectOutput ctx context program p budget limit events file = some out) :
    ∃ input, ∃ graph : Prepared, ∃ timed : Clock.Result graph.query,
      let env := Observed.configure ctx timed.trace
      let report := RustNfaBackend.project graph.profile timed.worker
      events = timed.trace.events ∧ timed.remaining = [] ∧
      Certified env program p context.request input graph budget timed.worker ∧
      out.out = Publication.frame context.policy ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
        env.options context.request graph report ∧
      out.out.size ≤ limit ∧ budget < 2^64 ∧
      ∀ witness old fresh : Nat, witness ≤ p.vector.slots (reportBytes report) →
        old ≤ p.vector.slots out.out.size → fresh ≤ p.vector.slots out.out.size →
        FrontendStorage.resident input graph + witness + (old + fresh) ≤ budget := by
  obtain ⟨ran,bound,a,g,ready,fit⟩ := output_iff.mp ok
  obtain ⟨q,b,timed,all,done,accepted,_,cert,returned⟩ := inspected ran same
  cases ready.symm.trans accepted
  refine ⟨a,g,timed,all,done,cert,congrArg MatchCLI.Process.out returned,bound,
    cert.front.width,?_⟩
  intro witness old fresh w o n
  have mono : Monotone p.vector.slots := fun _ _ h =>
    Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
  have wfit := w.trans (mono (report_bound cert))
  have copy := Resource.LiveStorage.Growth.relocation_fits p.vector 1 limit old fresh
    (o.trans (mono bound)) (n.trans (mono bound))
  have keep := cert.front.live
  have total := (max_le_iff.mp fit).2
  simp only [Resource.LiveStorage.Growth.frozen,one_mul] at total
  simp only [one_mul] at copy
  exact (Nat.add_le_add (Nat.add_le_add keep wfit) copy).trans total

end RegexRel.SourceRelation.Checked.QualifiedProcess
