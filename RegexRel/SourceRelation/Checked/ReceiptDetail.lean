module

public import RegexRel.SourceRelation.Checked.IntegratedRoute

/-! Read evidence once. A malformed record has no result. An accepted record
reports a classified conclusion, including precise information for the two
kinds of timeout and the position of the first refused insertion.

The caller supplies no witness, poll index, phase, counter or cost estimate
to this projection. The observable claim is still compared byte for byte. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.ReceiptDetail

open SourceMatch RelationEvidence
open Decisions (Session classify Claim)
open RustSearchMachine (Query)
open RustSearchDriver (Report)
open MeteredRoute (Price)
open RouteEnvelope (env)
open BudgetedHeaders (Limit Ran)
open HeaderRoute (Launch)
open IntegratedRoute (Program)
open MatchRelG3CliEndpoint (Format)

set_option maxHeartbeats 450000
set_option maxRecDepth 16384

structure Detail where
  phase : Phase
  polls : Nat
  nodes : Nat
  visited : Nat
  generated : Nat
  lastMs : Option Nat
  deriving DecidableEq

def late : Phase → Bool
  | .lateHead _ | .lateEdge .. => true
  | _ => false

def full : Phase → Bool
  | .refusal .. => true
  | _ => false

def detail {q : Query} (i : Input q) (r : Report q) : Detail :=
  let n := r.after.observations
  ⟨(terminal i r).phase,n,r.after.store.nodes.length,r.after.store.visited.length,
   r.after.generated,if n = 0 then none else some (i.clock (n-1))⟩

variable {s : Decisions.Source} {file : ByteArray}

def extract (e : Session s file) := detail (s.input e.graph) e.result

theorem expired_iff (e : Session s file) :
    late (extract e).phase = true ↔ Outcome.Late e := by
  have eq : late (extract e).phase = Stop.timedOut e.result.reason := by
    cases h : e.result.reason <;> simp [extract,detail,terminal,snapshot,h,late,Stop.timedOut]
  rw [eq]
  constructor
  · intro h
    exact ⟨h,(StopEvidence.file_first_late e.accepted h).2⟩
  · exact fun h => h.1

theorem capacity_iff (e : Session s file) :
    full (extract e).phase = true ↔ Outcome.Capacity e := by
  have eq : full (extract e).phase = true ↔
      ∃ parent later, e.result.reason = .stateLimit parent later := by
    cases h : e.result.reason <;> simp [extract,detail,terminal,snapshot,h,full]
  rw [eq]
  constructor
  · rintro ⟨parent,later,stop⟩
    obtain ⟨_,early,cut⟩ := StopEvidence.file_capacity e.accepted stop
    exact ⟨early,parent,later,stop,cut⟩
  · rintro ⟨_,parent,later,h,_⟩
    exact ⟨parent,later,h⟩

theorem first_late (e : Session s file) (expiry : late (extract e).phase = true) :
    0 < (extract e).polls ∧
    (extract e).lastMs = some (s.clock ((extract e).polls - 1)) ∧
    (∀ n, n+1 < (extract e).polls → s.clock n < s.deadline) ∧
    s.deadline ≤ s.clock ((extract e).polls-1) := by
  obtain ⟨_,_,z,_,_,_,after,early,stopped⟩ := (expired_iff e).mp expiry
  simp only [extract,detail,after,Nat.add_sub_cancel,Nat.add_one_ne_zero,ite_false]
  exact ⟨Nat.zero_lt_succ _,rfl,fun n h => early n (Nat.lt_of_succ_lt_succ h),stopped⟩

theorem pending_key (e : Session s file) (refusal : full (extract e).phase = true) :
    (extract e).nodes = s.cap ∧ (extract e).visited = s.cap+1 ∧
    (∀ n, n < (extract e).polls → s.clock n < s.deadline) ∧
    ∃ parent later, (extract e).phase = .refusal parent later ∧
      ∃ key, e.result.after.store.visited = RustSearchStorage.allocatedKeys e.result.after.store ++ [key] ∧
      key ∉ RustSearchStorage.allocatedKeys e.result.after.store := by
  obtain ⟨early,parent,later,stop,_,_,st,_,_,key,_,_,_,fresh,keys,count,refused,visited,_⟩ :=
    (capacity_iff e).mp refusal
  refine ⟨?_,visited,early,parent,later,?_,key,?_⟩
  · change e.result.after.store.nodes.length = s.cap
    rw [refused]
    exact count
  · simp [extract,detail,terminal,snapshot,stop]
  · rw [refused]
    change st.store.visited ++ [key] = RustSearchStorage.allocatedKeys st.store ++ [key] ∧
      key ∉ RustSearchStorage.allocatedKeys st.store
    rw [← keys]
    exact ⟨rfl,fresh⟩

theorem decision_iff (e : Session s file) (answer : Claim) :
    classify (extract e).phase = some answer ↔ Outcome.Decided e answer := by
  change classify e.phase = _ ↔ _
  rw [← e.returned,Outcome.decided_iff]

theorem stopped_iff (e : Session s file) :
    classify (extract e).phase = none ↔
      late (extract e).phase = true ∨ full (extract e).phase = true := by
  rw [expired_iff,capacity_iff]
  change classify e.phase = _ ↔ _
  rw [← e.returned,Outcome.stop_iff]
  refine ⟨And.right,?_⟩
  intro h
  refine ⟨?_,h⟩
  rcases h with lateStop | ⟨_,_,_,reason,_⟩
  · exact (StopEvidence.file_first_late e.accepted lateStop.1).1
  · exact (StopEvidence.file_capacity e.accepted reason).1

/-- No accepted record can hide a missing direction or leave a nonterminal
phase at the end of the byte stream. -/
theorem total (e : Session s file) :
    (∃ word tag, (extract e).phase = .found word (some tag)) ∨
    (extract e).phase = .exhausted ∨ late (extract e).phase = true ∨ full (extract e).phase = true := by
  cases h : classify (extract e).phase with
  | none => exact .inr (.inr ((stopped_iff e).mp h))
  | some a =>
    have done := Decisions.classify_iff.mp h
    cases a with
    | exhausted => exact .inr (.inl done)
    | found w t => exact .inl ⟨w,t,done⟩

theorem exclusive (e : Session s file) :
    late (extract e).phase = true → full (extract e).phase = false := by
  intro h
  exact Bool.eq_false_iff.mpr fun k =>
    Outcome.incompatible e ((expired_iff e).mp h) ((capacity_iff e).mp k)

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
    {a : Limit} {early : Bool} {target : String} {svc : Startup.Services} {argv : List String}
    {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S} {limits : Schema.Limits}
    {io : Emit.Service} {raw : List ClockSites.Reading} {claim : Delivery.Seen}
    {p : Price} {l : Launch} {pk : CommandTrace.Packet} {answer : Detail}

def replay (pg : CheckedReceipts.Program pin) (limits : Schema.Limits) (l : Launch) (p : Price)
    (raw : List ClockSites.Reading) (file : ByteArray) : Option (Observed.Run p.graphs) := do
  let ctx := env pin l.route
  let c := SourceDelivery.evidence (PinDelta.authority limits) l.route.val
  let ev ← ClockSites.decodeEvents pg.guarded.image.clock c.request ctx.options.json raw
  RouteEnvelope.recover ctx c p.graphs ev file

def summary (l : Launch) (p : Price) (run : Observed.Run p.graphs) :=
  detail (inputFor p.graphs l.route.val.cfg.cap.toNat l.route.val.cfg.deadline.toNat
    run.timed.trace.clock) run.timed.worker

def packet (pin : Canonical.Capture) (limits : Schema.Limits) (l : Launch) (p : Price)
    (run : Observed.Run p.graphs) :=
  CommandTrace.packet (env pin l.route) (SourceDelivery.evidence (PinDelta.authority limits) l.route.val)
    p.graphs run

def draft (l : Launch) (p : Price) (file : ByteArray) (run : Observed.Run p.graphs) : RouteEnvelope.Draft :=
  ⟨file,run.timed.trace,l.route.val.fields.request,p.graphs,
    RustNfaBackend.project p.graphs.profile run.timed.worker⟩

theorem draft_eq (price : MeteredRoute.quote pg l a.fees = some p) :
    HeaderRoute.readDraft pg.guarded NativeStorage.policy limits l raw file =
      (replay pg limits l p raw file).map (draft l p file) := by
  have h := (MeteredRoute.quote_iff.mp price).1
  let c := SourceDelivery.evidence (PinDelta.authority limits) l.route.val
  change BudgetedOutput.plan _ _ _ c.request = _ at h
  unfold HeaderRoute.readDraft RouteEnvelope.inspect replay
  dsimp only [c] at h
  dsimp only
  cases ClockSites.decodeEvents pg.guarded.image.clock (SourceDelivery.evidence
      (PinDelta.authority limits) l.route.val).request (env pin l.route).options.json raw with
  | none => rfl
  | some ev =>
    simp only [Bind.bind,Option.bind_some,h]
    cases RouteEnvelope.recover (env pin l.route) (SourceDelivery.evidence
      (PinDelta.authority limits) l.route.val) p.graphs ev file <;> rfl

/-- Retain the exact local result before publication removes the store. -/
def review (pg : CheckedReceipts.Program pin) (early : Bool) (a : Limit) (limits : Schema.Limits)
    (l : Launch) (p : Price) (io : Emit.Service) (raw : List ClockSites.Reading)
    (file : ByteArray) (claim : Delivery.Seen) : Option Detail := do
  guard (MeteredRoute.permits (env pin l.route) early a l p)
  if early && (io .header l.header).fault.isSome then none else
    let run ← replay pg limits l p raw file
    let output ← GuardedProcess.issue pg.guarded l.route (draft l p file run) io
    if IntegratedRoute.result early l io output = claim then
      some (summary l p run)
    else none

theorem accepted_iff (price : MeteredRoute.quote pg l a.fees = some p) :
    (review pg early a limits l p io raw file claim).isSome = true ↔
    IntegratedRoute.inspect pg early a limits l p io raw file claim = true := by
  unfold review IntegratedRoute.inspect IntegratedRoute.read
  rw [draft_eq (limits := limits) (raw := raw) (file := file) price]
  cases h : MeteredRoute.permits (env pin l.route) early a l p with
  | false => simp [guard]
  | true =>
    by_cases fault : (early && (io .header l.header).fault.isSome) = true
    · simp [guard,fault]
    · cases got : replay pg limits l p raw file with
      | none => simp [guard,fault]
      | some run =>
        cases issue : GuardedProcess.issue pg.guarded l.route (draft l p file run) io with
        | none => simp [guard,fault,issue]
        | some out =>
          by_cases same : IntegratedRoute.result early l io out = claim <;> simp [guard,fault,issue,same]
def check (program : Program pg) (target : String) (early : Bool) (a : Limit) (limits : Schema.Limits)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : Format I S) (io : Emit.Service) (raw : List ClockSites.Reading) (file : ByteArray)
    (claim : Delivery.Seen) : Option Detail := do
  let (l,p) ← IntegratedRoute.preflight program target early a.fees svc argv fs fmt
  review pg early a limits l p io raw file claim

theorem check_iff (program : Program pg) :
    (check program target early a limits svc argv fs fmt io raw file claim).isSome = true ↔
    IntegratedRoute.check program target early a limits svc argv fs fmt io raw file claim = true := by
  unfold check IntegratedRoute.check
  cases h : IntegratedRoute.preflight program target early a.fees svc argv fs fmt with
  | none => simp
  | some pair =>
    obtain ⟨l,p⟩ := pair
    exact accepted_iff ((IntegratedRoute.preflight_iff program).mp h).2.2

theorem summary_source (ok : review pg early a limits l p io raw file claim = some answer) :
    ∃ run, replay pg limits l p raw file = some run ∧ answer = summary l p run := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
  split at h
  · contradiction
  · obtain ⟨run,got,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · exact ⟨run,got,(Option.some.inj h).symm⟩
    · contradiction
theorem certified (price : MeteredRoute.quote pg l a.fees = some p)
    {run : Observed.Run p.graphs} (ok : replay pg limits l p raw file = some run) :
    let pkt := packet pin limits l p run
    let src := decisionSource (PinDelta.authority limits) l.route pkt p.input
    Ran pg limits l raw pkt ∧ file = pkt.file ∧
    ∃ e : Session src file, e.parsed = p.input ∧ e.graph = p.graphs ∧
      pkt.result.reply = RustNfaBackend.project e.graph.profile e.result ∧
      summary l p run = extract e ∧ Outcome.Prefix e := by
  have plan := (MeteredRoute.quote_iff.mp price).1
  let ctx := env pin l.route
  let c := SourceDelivery.evidence (PinDelta.authority limits) l.route.val
  obtain ⟨ev,decoded,got⟩ := Option.bind_eq_some_iff.mp ok
  change RouteEnvelope.recover ctx c p.graphs ev file = some run at got
  obtain ⟨ran,done,fit,wire⟩ := RouteEnvelope.recover_sound pg.guarded.image got
  refine ⟨?_,wire,?_⟩
  · apply Option.bind_eq_some_iff.mpr
    refine ⟨ev,decoded,?_⟩
    apply CommandTrace.produce_iff.mpr
    exact ⟨p.input,p.graphs,run,plan,ran,done,fit,rfl⟩
  · obtain ⟨parsed,built,_⟩ := QualifiedProcess.prepared (BudgetedOutput.ready plan)
    let src := decisionSource (PinDelta.authority limits) l.route (packet pin limits l p run) p.input
    have wide : 1 ≤ src.context.policy.wordMax := by
      change 1 ≤ MatchRelG3CliEndpoint.wordMax
      decide
    have repeats : src.context.policy.maxRepeat ≤ src.context.policy.wordMax :=
      MatchRelG3CliEndpoint.unsigned_bound l.route.val.cfg.repeatLimit
    have accepted := (BudgetedOutput.wire_iff (program := pg.guarded.image.pipeline)
      (ctx := ctx) (context := c) (file := file) ran).mpr ⟨fit,wire⟩
    let e : Session src file := ⟨p.input,p.graphs,run.timed.worker,wide,repeats,parsed,built,accepted⟩
    exact ⟨e,rfl,rfl,rfl,rfl,Outcome.prefix_proof e⟩
def Supports (limits : Schema.Limits) (l : Launch) (p : Price)
    (pk : CommandTrace.Packet) (file : ByteArray) (d : Detail) : Prop :=
  let s := decisionSource (PinDelta.authority limits) l.route pk p.input
  ∃ e : Session s file, e.parsed = p.input ∧ e.graph = p.graphs ∧
    pk.result.reply = RustNfaBackend.project e.graph.profile e.result ∧
    d = extract e ∧ Outcome.Prefix e

theorem supports_iff (price : MeteredRoute.quote pg l a.fees = some p)
    (accepted : IntegratedRoute.inspect pg early a limits l p io raw file claim = true)
    (ran : Ran pg limits l raw pk) :
    review pg early a limits l p io raw file claim = some answer ↔
    Supports limits l p pk file answer := by
  obtain ⟨d,ok⟩ := Option.isSome_iff_exists.mp ((accepted_iff price).mpr accepted)
  obtain ⟨run,got,rfl⟩ := summary_source ok
  obtain ⟨same,_,e,eq,graphs,reply,detailEq,proof⟩ := certified price got
  have samePacket := Option.some.inj (ran.symm.trans same)
  subst pk
  constructor
  · intro yes
    cases ok.symm.trans yes
    exact ⟨e,eq,graphs,reply,detailEq,proof⟩
  · rintro ⟨e',_,_,_,rfl,_⟩
    have unique : e = e' := by
      cases e with
      | mk q b r wide repeats read built accepted =>
        cases e' with
        | mk q' b' r' _ _ read' built' accepted' =>
          cases read.symm.trans read'
          cases built.symm.trans built'
          cases accepted.symm.trans accepted'
          rfl
    rw [← unique,← detailEq]
    exact ok

variable {σ : Type} [BEq σ] [LawfulBEq σ]

theorem complete (program : Program pg) (digest : KeyRoute.Feed → σ) :
    check program target early a limits svc argv fs fmt io raw file claim = some answer ↔
    ∃ l p pk, IntegratedRoute.Agreement program digest target early a limits svc argv fs fmt
        io raw file claim l p pk ∧ Supports limits l p pk file answer := by
  constructor
  · intro ok
    have yes := (check_iff program).mp (Option.isSome_iff_exists.mpr ⟨_,ok⟩)
    obtain ⟨l,p,pk,agreement⟩ := (IntegratedRoute.complete program digest).mp yes
    have h := agreement.1
    have price := ((IntegratedRoute.preflight_iff program).mp h).2.2
    unfold IntegratedRoute.check at yes
    rw [h] at yes
    unfold check at ok
    rw [h] at ok
    exact ⟨l,p,pk,agreement,(supports_iff price yes agreement.2.2.2.1).mp ok⟩
  · rintro ⟨l,p,pk,agreement,supported⟩
    have yes := (IntegratedRoute.complete program digest).mpr ⟨l,p,pk,agreement⟩
    have h := agreement.1
    have price := ((IntegratedRoute.preflight_iff program).mp h).2.2
    unfold IntegratedRoute.check at yes
    rw [h] at yes
    unfold check
    rw [h]
    exact (supports_iff price yes agreement.2.2.2.1).mpr supported

end RegexRel.SourceRelation.Checked.ReceiptDetail
