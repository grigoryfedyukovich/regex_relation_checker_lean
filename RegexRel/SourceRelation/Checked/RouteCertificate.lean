module

public import RegexRel.SourceMatch.Trust.CursorRoute
public import RegexRel.SourceMatch.Trust.EdgeRoute
public import RegexRel.SourceRelation.Checked.PhaseBudget
public import RegexRel.SourceRelation.Checked.AuxRoute
public import RegexRel.SourceRelation.Checked.StartupRoute

/-! Relate an independent, budgeted file check to the same original operands,
decoded parser and compiler, collision-tolerant worker, auxiliary fields,
original and repaired startup and the two writer observations. The reader
does not evaluate the complete worker. The Match specialization below uses
the cursor and the checked NFA caller on a single capture. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.RouteCertificate.Input

/-- A one-byte lookahead distinguishes an exact-size stream from an
overlong one. The request fits USize even if the budget is arbitrary. -/
def request (limit used : Nat) : USize := USize.ofNat (min 65536 (limit-used+1))

theorem request_exact (limit used : Nat) :
    (request limit used).toNat = min 65536 (limit-used+1) := by
  unfold request
  exact USize.toNat_ofNat_of_lt_32 (by omega)

theorem requested {limit used : Nat} (ok : used ≤ limit) :
    0 < (request limit used).toNat ∧ (request limit used).toNat ≤ 65536 ∧
      used + (request limit used).toNat ≤ limit+1 ∧
      (used = limit → (request limit used).toNat = 1) := by
  rw [request_exact]
  omega

def ingest (limit : Nat) (prior chunk : ByteArray) : Option ByteArray :=
  if 0 < chunk.size ∧ chunk.size ≤ (request limit prior.size).toNat ∧
      prior.size + chunk.size ≤ limit then some (prior ++ chunk) else none

theorem ingest_exact {limit : Nat} {prior chunk next : ByteArray} :
    ingest limit prior chunk = some next ↔
      0 < chunk.size ∧ chunk.size ≤ 65536 ∧ prior.size + chunk.size ≤ limit ∧
      prior ++ chunk = next := by
  simp only [ingest,request_exact]
  split
  · simp only [Option.some.injEq]
    constructor
    · intro eq
      exact ⟨by omega,by omega,by omega,eq⟩
    · exact fun h => h.2.2.2
  · simp only [reduceCtorEq,false_iff]
    rintro ⟨a,b,c,_⟩
    omega

theorem progress {limit : Nat} {prior chunk next : ByteArray}
    (ok : ingest limit prior chunk = some next) :
    next.size ≤ limit ∧ limit - next.size < limit - prior.size := by
  obtain ⟨_,_,_,rfl⟩ := ingest_exact.mp ok
  rw [ByteArray.size_append]
  omega

/-- An empty chunk signals EOF and is handled separately by the IO loop. -/
def collect (limit : Nat) (prior : ByteArray) : List ByteArray → Option ByteArray
  | [] => some prior
  | x :: xs => (ingest limit prior x).bind fun buf => collect limit buf xs

theorem collect_exact {limit : Nat} {prior : ByteArray} (start : prior.size ≤ limit)
    (xs : List ByteArray) :
    collect limit prior xs = some (xs.foldl (· ++ ·) prior) ↔
      (∀ x ∈ xs, 0 < x.size ∧ x.size ≤ 65536) ∧ prior.size + (xs.map ByteArray.size).sum ≤ limit := by
  induction xs generalizing prior with
  | nil => simp [collect,start]
  | cons a xs ih =>
    rw [collect,List.foldl_cons,List.map_cons,List.sum_cons,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨n,step,h⟩
      obtain ⟨p,w,s,rfl⟩ := ingest_exact.mp step
      obtain ⟨each,total⟩ := (ih (by rw [ByteArray.size_append]; exact s)).mp h
      rw [ByteArray.size_append] at total
      exact ⟨List.forall_mem_cons.mpr ⟨⟨p,w⟩,each⟩,by omega⟩
    · rintro ⟨each,total⟩
      obtain ⟨⟨p,w⟩,tail⟩ := List.forall_mem_cons.mp each
      exact ⟨_,ingest_exact.mpr ⟨p,w,by omega,rfl⟩,
        (ih (by rw [ByteArray.size_append]; omega)).mpr ⟨tail,by rw [ByteArray.size_append]; omega⟩⟩

theorem fuel {limit : Nat} {prior next : ByteArray} {xs : List ByteArray}
    (ok : collect limit prior xs = some next) :
    xs.length + 1 ≤ (limit - prior.size) + 1 := by
  induction xs generalizing prior with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨n,step,rest⟩ := Option.bind_eq_some_iff.mp ok
    have := (progress step).2
    have := ih rest
    rw [List.length_cons]
    omega

end RegexRel.SourceRelation.Checked.RouteCertificate.Input

namespace RegexRel.SourceRelation.Checked.RouteCertificate

open SourceMatch RelationEvidence
open SourceMatch.Trust
open RouteEnvelope (env erase)
open BudgetedHeaders (Limit Calls Ran)
open BudgetedHeaders.Substitution (Slice parserImage)
open HeaderRoute (Launch)
open NativeStorage (policy)
open MatchRelG3CliEndpoint (Format)
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open RelationModel (Request)
open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Resources)

set_option maxHeartbeats 3600000
set_option maxRecDepth 16384

variable {pin : Canonical.Capture}

structure Program (pg : CheckedReceipts.Program pin) where
  slice : Slice pin.mir
  cursor : CursorRoute.Image pin.mir
  fields : AuxRoute.Program
  decoded : AuxRoute.decode pin.mir = some fields
  original : StartupRoute.Program pin.mir pg.guarded.image.cli
  corrected : StartupRoute.Program pin.mir pg.guarded.candidate.cli

def load (pg : CheckedReceipts.Program pin) : Option (Program pg) := do
  let s ← BudgetedHeaders.Substitution.load pin.mir
  let cursor ← CursorRoute.attach (parserImage s pg.guarded.image.pipeline)
  let before ← StartupRoute.decode pin.mir pg.guarded.image.cli
  let corrected ← StartupRoute.decode pin.mir pg.guarded.candidate.cli
  match h : AuxRoute.decode pin.mir with
  | none => none
  | some fields => return ⟨s,cursor,fields,h,before,corrected⟩

variable {pg : CheckedReceipts.Program pin} {a : Limit} {target : String}
  {svc : Startup.Services} {argv : List String} {fs : MatchRelG3ConfigFile.Services I S}
  {fmt : Format I S} {limits : Schema.Limits} {io : Emit.Service}
  {raw : List ClockSites.Reading} {file : ByteArray} {claim : Delivery.Seen}
  {q : QueryInput} {b : Prepared} {l : Launch} {pk : CommandTrace.Packet}

/-- Bind a separate container probe as well as the caller's pin. -/
def measured (pg : CheckedReceipts.Program pin) (transcript : String) : Option (Program pg) :=
  if ReserveTrace.accepts transcript then load pg else none

theorem measured_iff (p : Program pg) (transcript : String) :
    measured pg transcript = some p ↔ transcript = ReserveTrace.probe ∧ load pg = some p := by
  simp [measured,ReserveTrace.probe_exact]

/-- Install the same parser that the pipeline obtained from the pin. -/
def cursor (p : Program pg) : CursorRoute.Image pin.mir :=
  {p.cursor with lexical := parserImage p.slice pg.guarded.image.pipeline}

def prepare (p : Program pg) (cfg : NativeConfig) (rs : Resources) (x : Request) :
    Option (QueryInput × Prepared) := do
  let .ok q ← CursorRoute.read (cursor p) cfg x | none
  let b ← BudgetedHeaders.Substitution.build p.slice pg.guarded.image.pipeline rs q
  if Resource.prepareCheck cfg.cap.toNat b then some (q,b) else none

theorem prepare_exact (p : Program pg) (cfg : NativeConfig) (rs : Resources)
    (x : Request) (width : Observed.InRange x) :
    prepare p cfg rs x = Frontend.checked pg.guarded.image.pipeline.base.frontend cfg rs x := by
  rw [← BudgetedHeaders.Substitution.prepare_exact p.slice,prepare,CursorRoute.read_exact _ _ _ width]
  rfl

theorem prepared (p : Program pg) (ok : PhaseBudget.plan pg target a svc argv fs fmt = some (l,q,b)) :
    prepare p l.route.val.cfg (FrontendStorage.reserve q) l.route.val.fields.request = some (q,b) := by
  have plan := (BudgetedHeaders.plan_iff.mp (PhaseBudget.plan_iff.mp ok).1).2.2.2
  have ready := BudgetedOutput.ready (OutputStorage.plan_iff.mp plan).1
  obtain ⟨front,passed⟩ := QualifiedProcess.preflight_iff.mp ready
  rw [prepare_exact p _ _ _ (FrontendStorage.inRange (QualifiedProcess.allowed_iff.mp passed).1)]
  exact front

/-- Independently execute the startup and the cursor-based preparation.
The returned launch and graph determine the request and the resource plan.
No claimed reply contributes to admission. -/
def preflight (p : Program pg) (target : String) (a : Limit) (svc : Startup.Services)
    (argv : List String) (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) :
    Option (Launch × QueryInput × Prepared) := do
  let .ok l ← StartupRoute.headerStart pg.guarded.image p.original svc argv fs fmt | none
  let (_,q,_) ← PhaseBudget.plan pg target a svc argv fs fmt
  let (input,graph) ← prepare p l.route.val.cfg (FrontendStorage.reserve q) l.route.val.fields.request
  return (l,input,graph)

theorem preflight_exact (p : Program pg) :
    preflight p target a svc argv fs fmt = PhaseBudget.plan pg target a svc argv fs fmt := by
  unfold preflight
  rw [StartupRoute.header_start_exact]
  cases h : PhaseBudget.plan pg target a svc argv fs fmt with
  | none =>
    cases HeaderRoute.start pg.guarded.image svc argv fs fmt with
    | none => rfl
    | some z => cases z <;> rfl
  | some z =>
    obtain ⟨l,q,b⟩ := z
    have start := (BudgetedHeaders.plan_iff.mp (PhaseBudget.plan_iff.mp h).1).2.1
    unfold BudgetedHeaders.Starts at start
    simp only [start,Bind.bind,Option.bind_some,prepared p h,pure]

def check (p : Program pg) (target : String) (a : Limit) (limits : Schema.Limits)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : Format I S) (io : Emit.Service) (raw : List ClockSites.Reading) (file : ByteArray)
    (claim : Delivery.Seen) : Bool :=
  match preflight p target a svc argv fs fmt with
  | none => false
  | some (l,_,_) => (io .header l.header).fault.isNone &&
      HeaderRoute.check pg.guarded policy limits svc argv fs fmt io raw (some file) claim

theorem reader_exact (p : Program pg) :
    check p target a limits svc argv fs fmt io raw file claim =
      PhaseBudget.check pg target a limits svc argv fs fmt io raw file claim := by
  unfold check
  rw [preflight_exact]
  rfl

variable {σ : Type} [BEq σ] [LawfulBEq σ]

def Agreement (p : Program pg) (digest : KeyRoute.Feed → σ)
    (target : String) (a : Limit) (limits : Schema.Limits)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : Format I S) (io : Emit.Service) (raw : List ClockSites.Reading)
    (file : ByteArray) (claim : Delivery.Seen) (l : Launch) (q : QueryInput) (b : Prepared)
    (pk : CommandTrace.Packet) : Prop :=
  let x := l.route.val.fields.request
  let ctx := CheckedReceipts.context pin l.route q pk
  let calls := CheckedReceipts.normalized pg.actual
  let out := pk.result.reply
  PhaseBudget.plan pg target a svc argv fs fmt = some (l,q,b) ∧
  (io .header l.header).fault = none ∧ Ran pg limits l raw pk ∧ file = pk.file ∧
  StartupRoute.headerStart pg.guarded.image p.original svc argv fs fmt = some (.ok l) ∧
  prepare p l.route.val.cfg (FrontendStorage.reserve q) x = some (q,b) ∧
  BudgetedHeaders.Substitution.analyze ctx p.slice pg.guarded.image.pipeline digest x =
    some (.success out) ∧
  Calls pg l q b pk ∧
  (∀ cli, AuxRoute.observe p.fields ctx pg.guarded.image calls cli x =
    some (out,AuxRoute.model x ctx.cfg.settings b out pk.clock.phases)) ∧
  PhaseBudget.Fits (env pin l.route) a.fees x q b pk ∧
  a.heap + a.stack < 2^64 ∧
  BudgetedHeaders.hold a l + FrontendStorage.retained (FrontendStorage.reserve q) q +
    SearchStorage.peak policy b.query l.route.val.cfg.cap.toNat ≤ a.heap ∧
  Explains (PinDelta.authority limits) l.route pk file ∧
  raw = ClockSites.readings pk.clock ∧ claim = BudgetedHeaders.output pin l pk io

theorem complete (p : Program pg) (digest : KeyRoute.Feed → σ) :
    check p target a limits svc argv fs fmt io raw file claim = true ↔
      ∃ l q b pk, Agreement p digest target a limits svc argv fs fmt io raw file claim l q b pk := by
  rw [reader_exact,PhaseBudget.check_iff]
  constructor
  · rintro ⟨l,q,b,pk,h,good,ran,rfl,seen⟩
    obtain ⟨_,start,_,planned⟩ := BudgetedHeaders.plan_iff.mp (PhaseBudget.plan_iff.mp h).1
    obtain ⟨calls,proof⟩ := BudgetedHeaders.evidence planned ran
    obtain ⟨rawEq,clock,_⟩ := CommandTrace.clock_exact ran
    obtain ⟨paid,width,room⟩ := PhaseBudget.covered h ran
    refine ⟨l,q,b,pk,h,good,ran,rfl,?_,prepared p h,
      BudgetedHeaders.Substitution.projected (pg := pg) (l := l) (q := q) (b := b) (pk := pk)
        p.slice digest calls,calls,?_,paid,width,room,proof,rawEq,
      seen.symm.trans (HeaderRoute.two_writes pg.guarded l (erase pk) io good).2⟩
    · rw [StartupRoute.header_start_exact]; exact start
    · intro cli
      exact AuxRoute.observe_clock_qualified
        (ctx := QualifiedProcess.allocate (env pin l.route) q) (pg := pg.guarded.image)
        p.decoded clock calls cli
  · rintro ⟨l,q,b,pk,h,good,ran,wire,_,_,_,_,_,_,_,_,_,_,result⟩
    exact ⟨l,q,b,pk,h,good,ran,wire,
      (HeaderRoute.two_writes pg.guarded l (erase pk) io good).2.trans result.symm⟩

theorem unique (p : Program pg) {other : ByteArray} {observed : Delivery.Seen}
    (first : check p target a limits svc argv fs fmt io raw file claim = true)
    (next : check p target a limits svc argv fs fmt io raw other observed = true) :
    file = other ∧ claim = observed := by
  rw [reader_exact] at first next
  exact PhaseBudget.unique first next

theorem compatibility (p : Program pg)
    (accepted : BudgetedHeaders.check pg target a limits svc argv fs fmt io raw file claim = true) :
    check p target a limits svc argv fs fmt io raw file claim = true := by
  rw [reader_exact]
  exact PhaseBudget.compatible accepted



/-- The same commitment also accounts for the producer's service order.
A returned short write may be followed by a policy event. A fault may not. -/
theorem delivery (p : Program pg)
    (accepted : check p target a limits svc argv fs fmt io raw file claim = true) :
    ∃ (l : Launch) (pk : CommandTrace.Packet), (PhaseBudget.plan pg target a svc argv fs fmt).isSome = true ∧
      HeaderRoute.run pg.guarded policy limits svc argv fs fmt io raw =
        some (BudgetedHeaders.issued pin l pk io) ∧
      file = pk.file ∧ raw = ClockSites.readings pk.clock ∧
      claim = BudgetedHeaders.output pin l pk io ∧
      let d := erase pk
      let opts := (GuardedProcess.config pin l.route d).options
      let body := GuardedProcess.render pin l.route d
      let receipt := io (Emit.body opts.json) body
      (BudgetedHeaders.issued pin l pk io).trace.events =
        [(.write .header l.header,io .header l.header),(.analyze,.delivered),
          (.render opts.json,.delivered),(.write (Emit.body opts.json) body,receipt)] ++
          (if receipt.fault.isNone then [(.policy opts.ci.rule (Publication.status d.reply.verdict),.delivered)]
           else []) := by
  rw [reader_exact] at accepted
  obtain ⟨l,q,b,pk,h,good,ran,wire,seen⟩ := PhaseBudget.check_iff.mp accepted
  have start := (BudgetedHeaders.plan_iff.mp (PhaseBudget.plan_iff.mp h).1).2.1
  have produced : HeaderRoute.draft pg.guarded policy limits l raw = some (erase pk) :=
    RouteEnvelope.produce_iff.mpr ⟨pk,ran,rfl⟩
  obtain ⟨trace,published⟩ := HeaderRoute.two_writes pg.guarded l (erase pk) io good
  exact ⟨l,pk,by rw [h]; rfl,(HeaderRoute.run_continued start good).mpr ⟨_,produced,rfl⟩,
    wire,(CommandTrace.clock_exact ran).1,seen.symm.trans published,trace⟩

theorem rejects_startup (p : Program pg) {error : MatchCLI.Process}
    (failed : StartupRoute.headerStart pg.guarded.image p.original svc argv fs fmt = some (.error error)) :
    check p target a limits svc argv fs fmt io raw file claim = false := by
  simp only [check,preflight,failed,Bind.bind,Option.bind_some]

theorem rejects_header_abort (p : Program pg)
    (start : StartupRoute.headerStart pg.guarded.image p.original svc argv fs fmt = some (.ok l))
    (abort : (io .header l.header).fault ≠ none) :
    check p target a limits svc argv fs fmt io raw file claim = false := by
  rw [reader_exact]
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨u,q,b,pk,h,good,_⟩ := PhaseBudget.check_iff.mp accepted
  rw [StartupRoute.header_start_exact] at start
  have reached := (BudgetedHeaders.plan_iff.mp (PhaseBudget.plan_iff.mp h).1).2.1
  cases start.symm.trans reached
  exact abort good

theorem rejects_missing_time (p : Program pg)
    (none : ∀ t : Clock.Trace, t.valid = true → raw ≠ ClockSites.readings t) :
    check p target a limits svc argv fs fmt io raw file claim = false := by
  rw [reader_exact]
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨l,q,b,pk,_,_,ran,_⟩ := PhaseBudget.check_iff.mp accepted
  obtain ⟨read,valid,_⟩ := CommandTrace.clock_exact ran
  exact none pk.clock valid read

/- A non-printing invocation has the same analyzer but no retained
configuration bytes. The syntax/ABI gate still runs before inspecting a
file or asking for any clock readings. -/
namespace Ordinary

open PhaseBudget (cost)
open BudgetedHeaders.Ordinary (parseCost)

def check (p : Program pg) (target : String) (a : Limit) (limits : Schema.Limits)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (io : Emit.Service) (raw : List ClockSites.Reading) (file : ByteArray) (out : MatchCLI.Process) :
    Bool :=
  match CheckedReceipts.plan pg policy a.fees (2^63-1) a.stack svc argv fs with
  | none => false
  | some (r,q,b) =>
    let x := r.val.fields.request
    NativeTarget.admitted target &&
    decide (0 < a.parser.frame ∧ parseCost a r ≤ a.stack ∧
      cost (env pin r) a.fees x q b ≤ a.heap ∧ a.heap < 2^63) &&
    (prepare p r.val.cfg (FrontendStorage.reserve q) x).isSome &&
    GuardedProcess.check pg.guarded policy limits svc argv fs io raw file out

variable {out : MatchCLI.Process} {r : SourceDelivery.Launch}

abbrev Plans (pg : CheckedReceipts.Program pin) (a : Limit) (svc : Startup.Services)
    (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (r : SourceDelivery.Launch) (q : QueryInput) (b : Prepared) :=
  CheckedReceipts.plan pg policy a.fees (2^63-1) a.stack svc argv fs = some (r,q,b)

theorem prepared (p : Program pg) (h : Plans pg a svc argv fs r q b) :
    prepare p r.val.cfg (FrontendStorage.reserve q) r.val.fields.request = some (q,b) := by
  have ready := BudgetedOutput.ready (OutputStorage.plan_iff.mp (CheckedReceipts.plan_iff.mp h).2).1
  obtain ⟨front,passed⟩ := QualifiedProcess.preflight_iff.mp ready
  rw [prepare_exact p _ _ _ (FrontendStorage.inRange (QualifiedProcess.allowed_iff.mp passed).1)]
  exact front

theorem checked (p : Program pg) :
    check p target a limits svc argv fs io raw file out = true ↔
      ∃ r q b, Plans pg a svc argv fs r q b ∧ NativeTarget.admitted target = true ∧
        0 < a.parser.frame ∧ parseCost a r ≤ a.stack ∧
        cost (env pin r) a.fees r.val.fields.request q b ≤ a.heap ∧ a.heap < 2^63 ∧
        GuardedProcess.check pg.guarded policy limits svc argv fs io raw file out = true := by
  constructor
  · intro ok
    unfold check at ok
    cases h : CheckedReceipts.plan pg policy a.fees (2^63-1) a.stack svc argv fs with
    | none => rw [h] at ok; contradiction
    | some z =>
      obtain ⟨r,q,b⟩ := z
      rw [h] at ok
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨abi,rate,stack,room,word⟩,_⟩,body⟩ := ok
      exact ⟨r,q,b,h,abi,rate,stack,room,word,body⟩
  · rintro ⟨r,q,b,h,abi,rate,stack,room,word,body⟩
    have parsed := prepared p h
    unfold Plans at h
    unfold check
    rw [h]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨abi,rate,stack,room,word⟩,by rw [parsed]; rfl⟩,body⟩

theorem compatible (p : Program pg)
    (ok : BudgetedHeaders.Ordinary.check pg target a limits svc argv fs io raw file out = true) :
    check p target a limits svc argv fs io raw file out = true := by
  obtain ⟨r,q,b,planned,abi,rate,stack,body⟩ := BudgetedHeaders.Ordinary.checked.mp ok
  obtain ⟨start,ready⟩ := CheckedReceipts.plan_iff.mp planned
  obtain ⟨done,pass⟩ := OutputStorage.plan_iff.mp ready
  obtain ⟨_,_,room,word,_,_⟩ := (OutputStorage.check_iff ..).mp pass
  exact (checked p).mpr ⟨r,q,b,CheckedReceipts.plan_iff.mpr ⟨start,OutputStorage.plan_iff.mpr
    ⟨done,OutputStorage.monotone pass (by omega) (Nat.le_refl _) (by decide)
      ((OutputStorage.check_iff ..).mp pass).2.2.2.2.2⟩⟩,abi,rate,stack,
      (PhaseBudget.cost_le _ _ _ _ _).trans room,word,body⟩

def Agreement (p : Program pg) (digest : KeyRoute.Feed → σ)
    (target : String) (a : Limit) (limits : Schema.Limits)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (io : Emit.Service) (raw : List ClockSites.Reading) (file : ByteArray)
    (out : MatchCLI.Process) (r : SourceDelivery.Launch) (q : QueryInput) (b : Prepared)
    (pk : CommandTrace.Packet) : Prop :=
  let x := r.val.fields.request
  let ctx := CheckedReceipts.context pin r q pk
  let l : Launch := ⟨r,ByteArray.empty⟩
  Plans pg a svc argv fs r q b ∧ NativeTarget.admitted target = true ∧
  0 < a.parser.frame ∧ parseCost a r ≤ a.stack ∧
  cost (env pin r) a.fees x q b ≤ a.heap ∧ a.heap < 2^63 ∧
  SourceDelivery.run pg.guarded.image policy (PinDelta.authority limits) svc argv fs Emit.good raw =
    some pk ∧
  prepare p r.val.cfg (FrontendStorage.reserve q) x = some (q,b) ∧
  BudgetedHeaders.Substitution.analyze ctx p.slice pg.guarded.image.pipeline digest x =
    some (.success pk.result.reply) ∧
  Calls pg l q b pk ∧
  (∀ cli, AuxRoute.observe p.fields ctx pg.guarded.image (CheckedReceipts.normalized pg.actual) cli x =
    some (pk.result.reply,AuxRoute.model x ctx.cfg.settings b pk.result.reply pk.clock.phases)) ∧
  PhaseBudget.Fits (env pin r) a.fees x q b pk ∧
  Explains (PinDelta.authority limits) r pk file ∧ raw = ClockSites.readings pk.clock ∧
  file = pk.file ∧ out = GuardedProcess.proposal pin r (erase pk) ∧
  Emit.observe (GuardedProcess.packet pin r (erase pk) io).result.trace = some out

theorem complete (p : Program pg) (digest : KeyRoute.Feed → σ) :
    check p target a limits svc argv fs io raw file out = true ↔
      ∃ r q b pk, Agreement p digest target a limits svc argv fs io raw file out r q b pk := by
  rw [checked]
  constructor
  · rintro ⟨r,q,b,planned,abi,rate,stack,room,word,body⟩
    obtain ⟨start,ok⟩ := CheckedReceipts.plan_iff.mp planned
    obtain ⟨launch,data,generated,wire,proposal,sent⟩ := GuardedProcess.check_iff.mp body
    obtain ⟨session,pk,exec,rfl⟩ := RouteEnvelope.generate_iff.mp generated
    cases start.symm.trans session
    have made := exec
    unfold SourceDelivery.run at made
    rw [start] at made
    simp only [Bind.bind,Option.bind_some] at made
    let l : Launch := ⟨r,ByteArray.empty⟩
    let padded : Limit := {a with heap := (2^63-1) + BudgetedHeaders.hold a l}
    have core : BudgetedHeaders.Planned pg padded l q b := by
      change OutputStorage.plan (env pin r) pg.guarded.image policy a.fees r.val.fields.request
        ((2^63-1) + BudgetedHeaders.hold a l - BudgetedHeaders.hold a l) a.stack = _
      rw [Nat.add_sub_cancel]
      exact ok
    have ran : Ran pg limits l raw pk := made
    obtain ⟨calls,proof⟩ := BudgetedHeaders.evidence core ran
    obtain ⟨parse,paid⟩ := OutputStorage.plan_iff.mp ok
    have aligned := ((OutputStorage.check_iff ..).mp paid).1
    obtain ⟨clock,valid,_⟩ := CommandTrace.clock_exact ran
    change file = pk.file at wire
    refine ⟨r,q,b,pk,planned,abi,rate,stack,room,word,exec,prepared p planned,
      BudgetedHeaders.Substitution.projected (pg := pg) (l := l) (q := q) (b := b) (pk := pk)
        p.slice digest calls,calls,?_,PhaseBudget.run_fits ran parse aligned,?_,clock,wire,proposal,sent⟩
    · intro cli
      exact AuxRoute.observe_clock_qualified (ctx := QualifiedProcess.allocate (env pin r) q)
        (pg := pg.guarded.image) p.decoded valid calls cli
    · rw [wire]; exact proof
  · rintro ⟨r,q,b,pk,planned,abi,rate,stack,room,word,exec,_,_,_,_,_,_,_,wire,proposal,sent⟩
    exact ⟨r,q,b,planned,abi,rate,stack,room,word,GuardedProcess.check_iff.mpr
      ⟨r,erase pk,RouteEnvelope.generate_iff.mpr ⟨(CheckedReceipts.plan_iff.mp planned).1,pk,exec,rfl⟩,
        wire,proposal,sent⟩⟩


open RustSearchStorage (Node nodeAt)
open RustSearchExpand (Ready representatives outgoing)

/-- All admitted ordinary reader plans also cover the worker's actual
expansion prefixes. No header buffer is retained on this branch. -/
theorem prefix_charged (h : Plans pg a svc argv fs r q b)
    (bill : cost (env pin r) a.fees r.val.fields.request q b ≤ a.heap)
    {parent deadline : Nat} {node : Node b.query} {sets : SearchStorage.Sets}
    {clock : RustSearchExpand.ObservationSupply} {letters : List Scalar}
    {result : RustSearchExpand.Result b.query} {before : RustSearchInit.State b.query}
    (ready : Ready b.profile r.val.cfg.cap.toNat before)
    (fetch : nodeAt before.store parent = some node)
    (read : outgoing b.query node.key = some sets) (pref : letters <+: representatives sets)
    (run : RustSearchExpand.run b.profile r.val.cfg.cap.toNat parent deadline clock
      letters before = some result) :
    PhaseBudget.ChargedPrefix q b.query a.fees sets r.val.cfg.cap.toNat a.heap result := by
  obtain ⟨made,paid⟩ := OutputStorage.plan_iff.mp (CheckedReceipts.plan_iff.mp h).2
  have align := ((OutputStorage.check_iff ..).mp paid).1
  exact (PhaseBudget.planned_prefix made align ready fetch read pref run).mono bill

end Ordinary
end RegexRel.SourceRelation.Checked.RouteCertificate

namespace RegexRel.SourceMatch.Trust.CombinedMatch

open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Lift (Wire)
open RustNfaArena (Resources)
open RustParserAnchors (eraseAnchors)
open RustPublicParsedMatch (sourceWord)

structure Certificate (files : PublicPin.Files) where
  shared : SharedRoute.Certificate files
  cursor : CursorRoute.Image shared.outer.core.exec.base.report.text
  edges : EdgeRoute.Certificate shared.outer.core.exec.base.report.text

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  let c ← SharedRoute.certify files
  let cursor ← CursorRoute.attach c.lexical
  let edges ← EdgeRoute.decode c.outer.core.exec.base.report.text
  return ⟨c,cursor,edges⟩

variable {files : PublicPin.Files}

/-- Reuse the exact grammar and graph service certificates carried by
the public route. The cursor and edge operands have independent decoders. -/
def parser (c : Certificate files) : CursorRoute.Image c.shared.outer.core.exec.base.report.text :=
  {c.cursor with lexical := c.shared.lexical}

def stepper (c : Certificate files) : EdgeRoute.Certificate c.shared.outer.core.exec.base.report.text :=
  {c.edges with graph := c.shared.graph}

def prepare (c : Certificate files) (rs : Resources) (cfg : NativeConfig)
    (pattern : String) : Option MatchPipeline.Prepared := do
  match ← CursorRoute.parse (parser c) cfg pattern with
  | .error e => return .error e
  | .ok tree =>
    let g ← CompileRoute.fromExpr c.shared.compiler c.shared.outer.core.exec.base.compiler rs
      (eraseAnchors tree.expr)
    return .ok (tree,g)

theorem prepare_exact (c : Certificate files) (rs : Resources) (cfg : NativeConfig)
    (pattern : String) (width : pattern.utf8ByteSize < 2^64) :
    prepare c rs cfg pattern = SharedRoute.prepare c.shared rs cfg pattern := by
  rw [prepare,CursorRoute.substitute _ _ _ width]
  rfl

def analyze (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Option MatchPipeline.Analyzed :=
  SharedRoute.consume (prepare c rs cfg pattern) fun g =>
    MatchExecution.analyzePrepared c.shared.outer.core.exec (EdgeRoute.methods (stepper c))
      rs time cfg g input

theorem analyze_exact (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) (width : pattern.utf8ByteSize < 2^64) :
    analyze c rs time cfg pattern input = SharedRoute.analyze c.shared rs time cfg pattern input := by
  unfold analyze
  rw [prepare_exact _ _ _ _ width,EdgeRoute.methods_equal]
  rfl

def execute (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Wire :=
  (analyze c rs time cfg pattern input).bind (MatchRoute.finish time cfg pattern input)

theorem execute_exact (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) (width : pattern.utf8ByteSize < 2^64) :
    execute c rs time cfg pattern input = SharedRoute.execute c.shared rs time cfg pattern input := by
  rw [execute,analyze_exact _ _ _ _ _ _ width,SharedRoute.execute_eq]

variable {rs : Resources} {time : Public.Time} {cfg : NativeConfig} {pattern input : String}

theorem public_eq (c : Certificate files) (domain : Public.Domain rs time cfg pattern input) :
    execute c rs time cfg pattern input = Public.analyze files rs time cfg pattern input := by
  rw [execute_exact _ _ _ _ _ _ (domain.parser.bytes.trans_lt (by decide))]
  exact SharedRoute.public_eq c.shared domain

theorem complete (c : Certificate files) (domain : Public.Domain rs time cfg pattern input) :
    Public.Result files.nfa rs time cfg pattern input (execute c rs time cfg pattern input) := by
  rw [execute_exact _ _ _ _ _ _ (domain.parser.bytes.trans_lt (by decide))]
  exact SharedRoute.complete c.shared domain

theorem early (c : Certificate files) (size : pattern.utf8ByteSize < 2^64)
    {diagnostic : MatchRelA4Unsupported.FrontendError} (failed : Parse.run cfg pattern = .error diagnostic) :
    execute c rs time cfg pattern input = MatchRoute.finish time cfg pattern input (.error diagnostic) := by
  rw [execute_exact _ _ _ _ _ _ size]
  exact SharedRoute.early c.shared rs time cfg pattern input size failed

end RegexRel.SourceMatch.Trust.CombinedMatch
