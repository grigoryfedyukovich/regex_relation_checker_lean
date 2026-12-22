module

public import RegexRel.SourceRelation.Checked.InterruptedEvidence
public import RegexRel.SourceRelation.Checked.OutcomeReport
public import RegexRel.SourceMatch.Trust.CharsetRelation
public import RegexRel.SourceMatch.Resource.ForwardRowRoute

/-! Carry the same certificate through decoded set operations, row allocation,
caller report construction, and a separately checked process transcript.
The runtime transcript uses the two observed Linux stdout failures with the
pinned default panic hook. The hook and signal are external contracts. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.InterruptedProcess

open SourceMatch SourceMatch.Trust SourceMatch.Resource RelationEvidence
open WritePair (Writes serve)
open BudgetedHeaders (Limit)
open PairedReceipt (Pair)
open HeaderRoute (Launch)
open MeteredRoute (Price)
open MatchRelG3CliEndpoint (Format)
open PinTransport (extend)
open InterruptedEvidence

set_option maxHeartbeats 850000
set_option maxRecDepth 16384

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}

def read (program : CharsetRelation.Program pg) (target : String) (w : Writes) (early : Bool)
    (a : Limit) (lim : Schema.Limits) (svc : Startup.Services) (argv : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) (raw : List ClockSites.Reading)
    (file : ByteArray) (claim : Delivery.Seen) : Option Pair := do
  guard (InterruptedRoute.fault w early = none)
  let (l,p) ← CharsetRelation.preflight program target early a svc argv fs fmt
  InterruptedRoute.inspect pg w early a lim l p raw file claim

variable {target : String} {w : Writes} {early : Bool} {a : Limit} {lim : Schema.Limits}
    {svc : Startup.Services} {argv : List String} {fs : MatchRelG3ConfigFile.Services I S}
    {fmt : Format I S} {raw : List ClockSites.Reading} {file : ByteArray} {claim : Delivery.Seen}
    {ans : Pair} {l : Launch} {p : Price} {r : Observed.Run p.graphs}

theorem read_exact (program : CharsetRelation.Program pg) :
    read program target w early a lim svc argv fs fmt raw file claim =
    InterruptedRoute.check program.base target w early a lim svc argv fs fmt raw file claim := by
  simp only [read,InterruptedRoute.check,CharsetRelation.preflight_exact]

variable {σ : Type} [BEq σ]

structure Bound (program : CharsetRelation.Program pg) (digest : KeyRoute.Feed → σ)
    (target : String) (w : Writes) (early : Bool) (a : Limit) (lim : Schema.Limits)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : Format I S) (raw : List ClockSites.Reading) (file : ByteArray)
    (claim : Delivery.Seen) (ans : Pair) (l : Launch) (p : Price) (r : Observed.Run p.graphs) : Prop where
  agreement : Agreement program.base digest target w early a lim svc argv fs fmt raw file claim ans l p r
  languages : ReportLanguages.Returned program.base lim ans l p r
  preparation : CharsetRelation.prepare program l.route.val.cfg (FrontendStorage.reserve p.input)
    l.route.val.fields.request = some (p.input,p.graphs)
  allocations : ForwardRowRoute.Covered (pg := pg) pin early a l p (extend lim)
    (ReceiptDetail.packet pin (extend lim) l p r)
  worker : let pk := ReceiptDetail.packet pin (extend lim) l p r
    let ctx := CheckedReceipts.context pin l.route p.input pk
    ∃ d trace, CharsetRelation.produce program digest ctx l.route.val.fields.request = some (d,trace) ∧
      trace.result = .ok pk.result.reply ∧
      ∀ text, d.witness = some text → OriginalValidation.Classification p.input text trace
  callers : let pk := ReceiptDetail.packet pin (extend lim) l p r
    let x := l.route.val.fields.request
    let cfg := l.route.val.cfg.settings
    ∀ (image : OutcomeReport.Image pin.mir pg.guarded.image.cli) viaCLI,
      OutcomeReport.report image viaCLI x cfg p.graphs pk.result.reply pk.clock.phases =
        some (OutcomeReport.model x cfg p.graphs pk.result.reply pk.clock.phases)

theorem complete [LawfulBEq σ] (program : CharsetRelation.Program pg) (digest : KeyRoute.Feed → σ) :
    read program target w early a lim svc argv fs fmt raw file claim = some ans ↔
      ∃ l p r, Bound program digest target w early a lim svc argv fs fmt raw file claim ans l p r := by
  rw [read_exact,InterruptedEvidence.complete program.base digest]
  constructor
  · rintro ⟨l,p,r,h⟩
    have price := ((IntegratedRoute.preflight_iff program.base.base.route).mp
      ((VerifiedRoute.preflight_iff program.base).mp h.start)).2.2
    have moved := (PinTransport.forward price h.replayed).2.1
    have ran := (ReceiptDetail.certified (a := VerifiedRoute.charge pin a l) price moved).1
    refine ⟨l,p,r,h,returned program.base digest h,CharsetRelation.prepared program
      ((CharsetRelation.preflight_exact program).trans h.start),
      ForwardRowRoute.bounded (a := a) price h.allowed ran,?_,?_⟩
    · obtain ⟨d,t,built,valid,evidence⟩ := h.producer.1
      exact ⟨d,t,(CharsetRelation.produce_exact program digest _ _).trans built,valid,evidence⟩
    · have fits : AuxRoute.baseTotal r.timed.trace.phases < 2^128 :=
        AuxRoute.base_fits (CommandTrace.clock_exact ran).2.2
      dsimp only
      intro image viaCLI
      rw [OutcomeReport.report_exact]
      exact ite_eq_left fits
  · rintro ⟨l,p,r,h⟩
    exact ⟨l,p,r,h.agreement⟩

/-- This boundary is the prober's signed subprocess status convention.
The thread id is a separate input, not a fixed part of the command. -/
structure Native where
  status : Int
  out : ByteArray
  err : ByteArray
  deriving DecidableEq

def diagnostic (thread : Nat) (reason : String) : ByteArray :=
  ("\nthread 'main' (" ++ toString thread ++ ") panicked at /rustc/" ++
   "20ddd01716a87c0fcf06ae4752d85a4abc15bcdf/library/std/src/io/stdio.rs:1209:9:\n" ++
   "failed printing to stdout: " ++ reason ++
   "\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n").toUTF8

def observe (thread : Nat) (s : Delivery.Seen) : Option Native :=
  match s.stop with
  | .exit code => some ⟨code.toNat,s.out,s.err⟩
  | .abort .brokenPipe =>
    some ⟨-6,s.out,s.err ++ diagnostic thread "Broken pipe (os error 32)"⟩
  | .abort .otherWrite =>
    some ⟨-6,s.out,s.err ++ diagnostic thread "No space left on device (os error 28)"⟩
  | _ => none

theorem normal (thread : Nat) (code : UInt8) (out err : ByteArray) :
    observe thread ⟨.exit code,out,err⟩ = some ⟨code.toNat,out,err⟩ := rfl

theorem signal {thread : Nat} {s : Delivery.Seen} {n : Native}
    (ok : observe thread s = some n) (bad : n.status < 0) :
    n.status = -6 ∧ n.out = s.out ∧
    ((s.stop = .abort .brokenPipe ∧
      n.err = s.err ++ diagnostic thread "Broken pipe (os error 32)") ∨
     (s.stop = .abort .otherWrite ∧
      n.err = s.err ++ diagnostic thread "No space left on device (os error 28)")) := by
  unfold observe at ok
  split at ok <;> try contradiction
  · cases ok
    simp at bad; omega
  · rename_i h
    cases ok
    exact ⟨rfl,rfl,.inl ⟨h,rfl⟩⟩
  · rename_i h
    cases ok
    exact ⟨rfl,rfl,.inr ⟨h,rfl⟩⟩

inductive Result where
  | interrupted
  | report (pair : Pair)

def check (program : CharsetRelation.Program pg) (target : String) (w : Writes) (early : Bool)
    (a : Limit) (lim : Schema.Limits) (svc : Startup.Services) (argv : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) (raw : List ClockSites.Reading)
    (opt : Option ByteArray) (claim : Delivery.Seen) (thread : Nat) (native : Native) : Option Result := do
  guard (observe thread claim = some native)
  match opt with
  | none =>
    guard (early && InterruptedRoute.stopped program.base target w svc argv fs fmt raw none claim)
    return .interrupted
  | some data =>
    let pair ← read program target w early a lim svc argv fs fmt raw data claim
    return .report pair

variable {opt : Option ByteArray} {thread : Nat} {native : Native}

theorem report_iff (program : CharsetRelation.Program pg) :
    check program target w early a lim svc argv fs fmt raw opt claim thread native = some (.report ans) ↔
    observe thread claim = some native ∧
      ∃ data, opt = some data ∧ read program target w early a lim svc argv fs fmt raw data claim = some ans := by
  cases opt <;> by_cases ok : observe thread claim = some native <;>
    simp [check,guard,ok,Option.bind_eq_some_iff]

theorem header_iff (program : CharsetRelation.Program pg) :
    check program target w early a lim svc argv fs fmt raw opt claim thread native = some .interrupted ↔
    observe thread claim = some native ∧ opt = none ∧ early = true ∧
      InterruptedRoute.stopped program.base target w svc argv fs fmt raw none claim = true := by
  cases opt <;> by_cases ok : observe thread claim = some native <;>
    simp [check,guard,ok,Option.bind_eq_some_iff]

theorem header_fault (program : CharsetRelation.Program pg)
    (ok : check program target w early a lim svc argv fs fmt raw opt claim thread native = some .interrupted) :
    raw = [] ∧ opt = none ∧ early = true ∧ ∃ f, w.header.fault = some f ∧
      claim.stop = .abort f ∧ claim.err = ByteArray.empty ∧ native.status = -6 ∧ native.out = claim.out := by
  obtain ⟨seen,rfl,rfl,stopped⟩ := (header_iff program).mp ok
  obtain ⟨_,rfl,_,f,l,failed,_,rfl⟩ := (InterruptedRoute.stopped_iff program.base).mp stopped
  refine ⟨rfl,rfl,rfl,f,failed,rfl,rfl,?_⟩
  cases f <;> simp [HeaderRoute.interrupted,Delivery.seen,observe] at seen
  all_goals subst native; exact ⟨rfl,rfl⟩

theorem report_bound [LawfulBEq σ] (program : CharsetRelation.Program pg) (digest : KeyRoute.Feed → σ)
    (ok : check program target w early a lim svc argv fs fmt raw opt claim thread native = some (.report ans)) :
    observe thread claim = some native ∧
    ∃ data l p r, opt = some data ∧
      Bound program digest target w early a lim svc argv fs fmt raw data claim ans l p r := by
  obtain ⟨obs,data,h,got⟩ := (report_iff program).mp ok
  obtain ⟨l,p,r,ok⟩ := (complete program digest).mp got
  exact ⟨obs,data,l,p,r,h,ok⟩

/-- A service may inspect the actual frame. In particular it can stop only
one of the two images. It is consulted after the corresponding replay. -/
def withDevice (program : CharsetRelation.Program pg) (target : String) (io : Emit.Service)
    (early : Bool) (a : Limit) (lim : Schema.Limits) (svc : Startup.Services) (argv : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) (raw : List ClockSites.Reading)
    (file : ByteArray) (claim : Delivery.Seen) : Option Pair := do
  let (l,p) ← CharsetRelation.preflight program target early a svc argv fs fmt
  guard (early = true → (io .header l.header).fault = none)
  guard (JoinedBlocks.permits pin early a l p)
  let s ← PinTransport.replay pg lim l p raw file
  let old := WritePair.previousIO io pin lim l p s
  if IntegratedRoute.result early l io old = claim then
    let next := WritePair.guardedIO io pin lim l p s
    return ⟨next.file,IntegratedRoute.result early l io next,ReceiptDetail.summary l p s⟩
  else none

variable {io : Emit.Service}

theorem device_iff (program : CharsetRelation.Program pg) :
    withDevice program target io early a lim svc argv fs fmt raw file claim = some ans ↔
    ∃ l p, CharsetRelation.preflight program target early a svc argv fs fmt = some (l,p) ∧
      (early = true → (io .header l.header).fault = none) ∧
      JoinedBlocks.permits pin early a l p = true ∧
      ∃ s, PinTransport.replay pg lim l p raw file = some s ∧
        IntegratedRoute.result early l io (WritePair.previousIO io pin lim l p s) = claim ∧
        let next := WritePair.guardedIO io pin lim l p s
        (⟨next.file,IntegratedRoute.result early l io next,ReceiptDetail.summary l p s⟩ : Pair) = ans := by
  unfold withDevice
  cases h : CharsetRelation.preflight program target early a svc argv fs fmt with
  | none => simp
  | some pair =>
    obtain ⟨t,u⟩ := pair
    by_cases pass : early = true → (io .header t.header).fault = none
    · cases paid : JoinedBlocks.permits pin early a t u <;>
        simp [guard,paid,Option.bind_eq_some_iff]
    · simp [guard,pass]

theorem device_sound [LawfulBEq σ] (program : CharsetRelation.Program pg) (digest : KeyRoute.Feed → σ)
    (ok : withDevice program target io early a lim svc argv fs fmt raw file claim = some ans) :
    ∃ l p s, PinTransport.replay pg lim l p raw file = some s ∧
      InterruptedRoute.Executions pg io early lim svc argv fs fmt raw l p s ∧
      IntegratedRoute.result early l io (WritePair.previousIO io pin lim l p s) = claim ∧
      IntegratedRoute.result early l io (WritePair.guardedIO io pin lim l p s) = ans.guardedSeen ∧
      ans.guardedFile = (WritePair.guardedIO io pin lim l p s).file ∧
      ans.guardedFile.size = file.size + 78 ∧
      let d := RouteEnvelope.erase (PinTransport.oldPacket pin lim l p s)
      let schedule := WritePair.oldWrites io pin l d
      Bound program digest target schedule early a lim svc argv fs fmt raw file claim
        (InterruptedRoute.project schedule pin early lim l p s) l p s ∧
      ReportLanguages.Returned program.base lim ans l p s := by
  obtain ⟨l,p,start,clear,pay,s,src,seen,rfl⟩ := (device_iff program).mp ok
  let d := RouteEnvelope.erase (PinTransport.oldPacket pin lim l p s)
  let schedule := WritePair.oldWrites io pin l d
  have noFault : InterruptedRoute.fault schedule early = none := by
    cases early
    · rfl
    · exact clear rfl
  have started := (CharsetRelation.preflight_exact program).symm.trans start
  obtain ⟨_,launched,price⟩ := (IntegratedRoute.preflight_iff program.base.base.route).mp
    ((VerifiedRoute.preflight_iff program.base).mp started)
  obtain ⟨wire,moved,_⟩ := PinTransport.forward price src
  have ran := (ReceiptDetail.certified (a := VerifiedRoute.charge pin a l) price moved).1
  have both := InterruptedRoute.executions program.base launched clear
    (InterruptedRoute.source_io (a := a) price src io) ran
  have localClaim := (WritePair.previous_local (pin := pin) io early lim l p s).symm.trans seen
  have accepted : read program target schedule early a lim svc argv fs fmt raw file claim =
      some (InterruptedRoute.project schedule pin early lim l p s) := by
    rw [read_exact]
    exact (InterruptedRoute.check_iff program.base).mpr ⟨l,p,started,
      InterruptedRoute.inspect_iff.mpr ⟨noFault,pay,s,src,localClaim,rfl⟩⟩
  obtain ⟨l',p',s',proof⟩ := (complete program digest).mp accepted
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (started.symm.trans proof.agreement.start))
  have same := Option.some.inj (proof.agreement.replayed.symm.trans src)
  subst s'
  have bytes := (PinTransport.size pin lim l p s).trans (congrArg (fun f : ByteArray => f.size+78) wire.symm)
  refine ⟨l,p,s,src,both,seen,rfl,rfl,bytes,proof,?_⟩
  exact ⟨proof.languages.callers,proof.languages.findings,proof.languages.witnessBytes,proof.languages.cuts⟩

/-- A single deterministic device cannot distinguish two equal attempted
frames, even though it can make unequal frames terminate differently. -/
theorem device_change (program : CharsetRelation.Program pg)
    (ok : withDevice program target io early a lim svc argv fs fmt raw file claim = some ans)
    (diff : claim ≠ ans.guardedSeen) :
    ∃ l p s, PinTransport.replay pg lim l p raw file = some s ∧
      PairedOutput.Collision pin l (RouteEnvelope.erase (PinTransport.oldPacket pin lim l p s)) := by
  obtain ⟨l,p,_,_,_,s,src,rfl,rfl⟩ := (device_iff program).mp ok
  let d := RouteEnvelope.erase (PinTransport.oldPacket pin lim l p s)
  let first := WritePair.oldWrites io pin l d
  let last := WritePair.newWrites io pin l d
  refine ⟨l,p,s,src,?_⟩
  by_contra stable
  have eq : PairedOutput.oldFrame pin l d = GuardedProcess.render pin l.route d :=
    Classical.byContradiction (fun h => stable ((GuardedProcess.changed_iff pg.guarded l.route d).mp h))
  have same : first = last := congrArg (WritePair.sample io l
    (GuardedProcess.config pin l.route d).options.json) eq
  have claimEq := WritePair.previous_local (pin := pin) io early lim l p s
  have guardedEq := WritePair.guarded_local (pin := pin) io early lim l p s
  apply diff
  refine claimEq.trans (Eq.trans ?_ guardedEq.symm)
  change IntegratedRoute.result early l (serve first) (WritePair.before first pin lim l p s) =
    IntegratedRoute.result early l (serve last) (WritePair.afterWrite last pin lim l p s)
  rw [← same]
  exact Classical.byContradiction fun ne =>
    stable (((WritePair.compare pg.guarded first early lim l p s).2.2.mp ne).1)

end RegexRel.SourceRelation.Checked.InterruptedProcess
