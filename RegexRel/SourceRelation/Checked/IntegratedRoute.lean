module

public import RegexRel.SourceRelation.Checked.MeteredRoute
public import RegexRel.SourceRelation.Checked.RouteCertificate
public import RegexRel.SourceRelation.Checked.ReceiverRoute
public import RegexRel.SourceRelation.Checked.FailureRoute
public import RegexRel.SourceMatch.Trust.ClassRoute
public import RegexRel.SourceMatch.Trust.IterationRoute
public import RegexRel.SourceMatch.Resource.ResidualBudget

/-! One reader for canonical continuations, with or without a header.
Startup and compilation can be shared between independent file checks.
A cached quote must originate in `preflight`. File expansion and startup
refusal have separate paths, with no relation receipt at either exit. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.IntegratedRoute

open SourceMatch SourceMatch.Trust RelationEvidence
open RouteEnvelope (env erase)
open BudgetedHeaders (Limit Calls Ran)
open NativeStorage (policy)
open HeaderRoute (Launch)
open MeteredRoute (Price)
open MatchRelG3CliEndpoint (Format)
open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Resources)
open RelationModel (Request)
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open OutputStorage (Fees)

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

variable {pin : Canonical.Capture}

structure Program (pg : CheckedReceipts.Program pin) where
  base : RouteCertificate.Program pg
  classes : ClassRoute.Image pin.mir
  receivers : ReceiverRoute.Program
  linked : ReceiverRoute.decode pin.mir pg.guarded.image.cli = some receivers
  original : FailureRoute.Program pg.guarded.image.cli
  candidate : FailureRoute.Program pg.guarded.candidate.cli

def load (pg : CheckedReceipts.Program pin) (probe : String) : Option (Program pg) := do
  let base ← RouteCertificate.measured pg probe
  let classes ← ClassRoute.attach (RouteCertificate.cursor base)
  let original ← FailureRoute.decode pg.guarded.image.cli
  let candidate ← FailureRoute.decode pg.guarded.candidate.cli
  match h : ReceiverRoute.decode pin.mir pg.guarded.image.cli with
  | none => none
  | some receivers => return ⟨base,classes,receivers,h,original,candidate⟩

variable {pg : CheckedReceipts.Program pin} {a : Limit} {early : Bool} {target : String}
    {svc : Startup.Services} {argv : List String} {fs : MatchRelG3ConfigFile.Services I S}
    {fmt : Format I S} {limits : Schema.Limits} {io : Emit.Service}
    {raw : List ClockSites.Reading} {file : ByteArray} {claim : Delivery.Seen}
    {p : Price} {l : Launch} {pk : CommandTrace.Packet}

def prepare (program : Program pg) (cfg : NativeConfig) (rs : Resources) (x : Request) :
    Option (QueryInput × Prepared) := do
  let im := {program.classes with cursor := RouteCertificate.cursor program.base}
  let .ok q ← ClassRoute.read im cfg x | none
  let b ← BudgetedHeaders.Substitution.build program.base.slice pg.guarded.image.pipeline rs q
  if Resource.prepareCheck cfg.cap.toNat b then some (q,b) else none

theorem prepare_exact (program : Program pg) (cfg : NativeConfig) (rs : Resources)
    (x : Request) (width : Observed.InRange x) :
    prepare program cfg rs x = Frontend.checked pg.guarded.image.pipeline.base.frontend cfg rs x := by
  rw [← RouteCertificate.prepare_exact program.base _ _ _ width]
  unfold prepare
  dsimp only
  rw [ClassRoute.read_exact _ _ _ width]
  rfl

theorem prepared (program : Program pg) {f : Fees} (price : MeteredRoute.quote pg l f = some p) :
    prepare program l.route.val.cfg (FrontendStorage.reserve p.input) l.route.val.fields.request =
      some (p.input,p.graphs) := by
  have ready := BudgetedOutput.ready (MeteredRoute.quote_iff.mp price).1
  obtain ⟨front,passed⟩ := QualifiedProcess.preflight_iff.mp ready
  rw [prepare_exact program _ _ _ (FrontendStorage.inRange (QualifiedProcess.allowed_iff.mp passed).1)]
  exact front

def start (program : Program pg) (early : Bool) (svc : Startup.Services) (argv : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) : Option Launch :=
  if early then do
    let .ok l ← StartupRoute.headerStart pg.guarded.image program.base.original svc argv fs fmt | none
    return l
  else (SourceDelivery.session pg.guarded.image svc argv fs).map (⟨·,ByteArray.empty⟩)

theorem header_start (program : Program pg) :
    start program true svc argv fs fmt = some l ↔
      HeaderRoute.start pg.guarded.image svc argv fs fmt = some (.ok l) := by
  simp only [start,ite_true,StartupRoute.header_start_exact]
  cases HeaderRoute.start pg.guarded.image svc argv fs fmt with
  | none => simp
  | some v => cases v <;> simp

theorem plain_start (program : Program pg) :
    start program false svc argv fs fmt = some l ↔
      ∃ r, SourceDelivery.session pg.guarded.image svc argv fs = some r ∧
        (⟨r,ByteArray.empty⟩ : Launch) = l := by
  simp [start,Option.map_eq_some_iff]

theorem no_file (program : Program pg) (files : FailureRoute.Reads J)
    (ok : start program early svc argv fs fmt = some l) :
    FailureRoute.expand program.original.code svc.isFile files argv = .ok none ∧
    FailureRoute.expand program.candidate.code svc.isFile files argv = .ok none := by
  rw [← FailureRoute.paired_expansion program.original program.candidate,and_self,
    FailureRoute.expand_none_iff]
  suffices ∃ fields, Entry.read pg.guarded.image.entry.args svc argv = some fields by
    obtain ⟨fields,h⟩ := this
    have absent := (Entry.read_iff pg.guarded.image.loaded svc argv fields).mp h |>.2.2.1
    cases probe : Argv.pathToProbe argv with
    | none => rfl
    | some path => exact absent path probe
  cases early with
  | true =>
    have h := (header_start program).mp ok
    unfold HeaderRoute.start at h
    split at h
    · obtain ⟨fields,eq,_⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨fields,eq⟩
    · contradiction
  | false =>
    obtain ⟨r,h,_⟩ := (plain_start program).mp ok
    unfold SourceDelivery.session at h
    split at h
    · contradiction
    next launch eq =>
      obtain ⟨fields,hit,_⟩ := Option.bind_eq_some_iff.mp eq
      exact ⟨fields,hit⟩

def preflight (program : Program pg) (target : String) (early : Bool) (f : Fees)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : Format I S) : Option (Launch × Price) := do
  if NativeTarget.admitted target then
    let l ← start program early svc argv fs fmt
    let p ← MeteredRoute.quote pg l f
    let _ ← prepare program l.route.val.cfg (FrontendStorage.reserve p.input) l.route.val.fields.request
    return (l,p)
  else none

theorem preflight_iff (program : Program pg) {f : Fees} :
    preflight program target early f svc argv fs fmt = some (l,p) ↔
    NativeTarget.admitted target = true ∧ start program early svc argv fs fmt = some l ∧
    MeteredRoute.quote pg l f = some p := by
  constructor
  · intro h
    unfold preflight at h
    split at h
    next pass =>
      obtain ⟨r,first,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨q,second,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨pass,first,second⟩
    · contradiction
  · rintro ⟨pass,first,second⟩
    simp [preflight,pass,first,second,prepared program second]

def result (early : Bool) (l : Launch) (io : Emit.Service) (packet : CommandTrace.Packet) :=
  if early then Delivery.seen (HeaderRoute.continued io l packet).trace
  else Delivery.seen packet.result.trace

def read (pg : CheckedReceipts.Program pin) (early : Bool) (limits : Schema.Limits) (l : Launch)
    (io : Emit.Service) (raw : List ClockSites.Reading) (file : ByteArray) : Option Delivery.Seen := do
  if early && (io .header l.header).fault.isSome then none else
    let d ← HeaderRoute.readDraft pg.guarded policy limits l raw file
    let packet ← GuardedProcess.issue pg.guarded l.route d io
    return result early l io packet

def delivered (pin : Canonical.Capture) (early : Bool) (l : Launch) (io : Emit.Service)
    (pk : CommandTrace.Packet) :=
  result early l io (GuardedProcess.packet pin l.route (erase pk) io)

theorem read_iff : read pg early limits l io raw file = some claim ↔
    (early = true → (io .header l.header).fault = none) ∧
    ∃ pk, Ran pg limits l raw pk ∧ file = pk.file ∧ delivered pin early l io pk = claim := by
  have clear : ¬(early && (io .header l.header).fault.isSome) = true ↔
      (early = true → (io .header l.header).fault = none) := by simp
  unfold read
  split
  next bad =>
    exact iff_of_false (by simp) (fun h => clear.mpr h.1 bad)
  next good =>
    constructor
    · intro ok
      obtain ⟨d,readOk,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨made,bytes⟩ := HeaderRoute.read_draft_iff.mp readOk
      rw [GuardedProcess.issue_exact pg.guarded l.route d io (HeaderRoute.draft_valid made).2.1] at ok
      obtain ⟨pk,ran,rfl⟩ := RouteEnvelope.produce_iff.mp made
      exact ⟨clear.mp good,pk,ran,bytes,Option.some.inj ok⟩
    · rintro ⟨_,pk,ran,rfl,rfl⟩
      have made : HeaderRoute.draft pg.guarded policy limits l raw = some (erase pk) := RouteEnvelope.produce_iff.mpr ⟨pk,ran,rfl⟩
      have got : HeaderRoute.readDraft pg.guarded policy limits l raw pk.file = some (erase pk) := HeaderRoute.read_draft_iff.mpr ⟨made,rfl⟩
      simp only [got,Bind.bind,Option.bind_some,GuardedProcess.issue_exact pg.guarded l.route
        (erase pk) io (CommandTrace.clock_exact ran).2.1]
      rfl

def inspect (pg : CheckedReceipts.Program pin) (early : Bool) (a : Limit) (limits : Schema.Limits)
    (l : Launch) (p : Price) (io : Emit.Service) (raw : List ClockSites.Reading)
    (file : ByteArray) (claim : Delivery.Seen) :=
  MeteredRoute.permits (env pin l.route) early a l p &&
    decide (read pg early limits l io raw file = some claim)

def check (program : Program pg) (target : String) (early : Bool) (a : Limit) (limits : Schema.Limits)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : Format I S) (io : Emit.Service) (raw : List ClockSites.Reading) (file : ByteArray)
    (claim : Delivery.Seen) :=
  match preflight program target early a.fees svc argv fs fmt with
  | none => false
  | some (l,p) => inspect pg early a limits l p io raw file claim

theorem check_iff (program : Program pg) :
    check program target early a limits svc argv fs fmt io raw file claim = true ↔
    ∃ l p, preflight program target early a.fees svc argv fs fmt = some (l,p) ∧
      MeteredRoute.permits (env pin l.route) early a l p = true ∧
      (early = true → (io .header l.header).fault = none) ∧
      ∃ pk, Ran pg limits l raw pk ∧ file = pk.file ∧ delivered pin early l io pk = claim := by
  unfold check
  cases h : preflight program target early a.fees svc argv fs fmt with
  | none => simp
  | some pair =>
    obtain ⟨r,q⟩ := pair
    cases early <;> simp [inspect,read_iff]

theorem unique (program : Program pg) {other : ByteArray} {second : Delivery.Seen}
    (x : check program target early a limits svc argv fs fmt io raw file claim = true)
    (y : check program target early a limits svc argv fs fmt io raw other second = true) :
    file = other ∧ claim = second := by
  obtain ⟨_,_,first,_,_,_,r,one,c⟩ := (check_iff program).mp x
  obtain ⟨_,_,next,_,_,_,s,two,d⟩ := (check_iff program).mp y
  cases first.symm.trans next
  cases r.symm.trans s
  exact ⟨one.trans two.symm,c.symm.trans d⟩

theorem receivers (program : Program pg)
    (ran : Ran pg limits l raw pk) (calls : Calls pg l p.input p.graphs pk) (viaCLI : Bool) :
    let ctx := CheckedReceipts.context pin l.route p.input pk
    let x := l.route.val.fields.request
    ReceiverRoute.observe program.receivers program.base.fields ctx pg.guarded.image viaCLI x =
      some (ReceiverRoute.expectedTrace viaCLI x,pk.result.reply,
        AuxRoute.model x ctx.cfg.settings p.graphs pk.result.reply pk.clock.phases) := by
  have methods := Option.some.inj ((ReceiverRoute.calls_bound program.linked).symm.trans
    (CheckedReceipts.paired pg).1)
  have use := ReceiverRoute.observe_clock_qualified
    (ctx := QualifiedProcess.allocate (env pin l.route) p.input) (pg := pg.guarded.image)
    (x := l.route.val.fields.request) (q := p.input) (b := p.graphs) (out := pk.result.reply)
    (meaning := RelationModel.Request.holds l.route.val.cfg.policy l.route.val.fields.request)
    program.linked program.base.decoded (CommandTrace.clock_exact ran).2.1
  rw [methods] at use
  exact use calls viaCLI

variable {σ : Type} [BEq σ] [LawfulBEq σ]

/-- Relate the checked continuation to one execution. The digest may even
be constant. The semantic decision and resource-stop proofs use the
receipt from that execution and the very same observed clock. -/
def Agreement (program : Program pg) (digest : KeyRoute.Feed → σ) (target : String)
    (early : Bool) (a : Limit) (limits : Schema.Limits) (svc : Startup.Services)
    (argv : List String) (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S)
    (io : Emit.Service) (raw : List ClockSites.Reading) (file : ByteArray)
    (claim : Delivery.Seen) (l : Launch) (p : Price) (pk : CommandTrace.Packet) : Prop :=
  let x := l.route.val.fields.request
  let ctx := CheckedReceipts.context pin l.route p.input pk
  let base := env pin l.route
  let out := pk.result.reply
  preflight program target early a.fees svc argv fs fmt = some (l,p) ∧
  MeteredRoute.permits base early a l p = true ∧
  (early = true → (io .header l.header).fault = none) ∧
  Ran pg limits l raw pk ∧ file = pk.file ∧ delivered pin early l io pk = claim ∧
  raw = ClockSites.readings pk.clock ∧
  prepare program l.route.val.cfg (FrontendStorage.reserve p.input) x = some (p.input,p.graphs) ∧
  MeteredRoute.Built base a.fees x p.input (a.heap - MeteredRoute.carry early a l) ∧
  MeteredRoute.Walked pin l a.fees p.input p.graphs pk ∧
  MeteredRoute.Published base a.fees x p.graphs pk ∧
  MeteredRoute.carry early a l + MeteredRoute.later base a.fees p ≤ a.heap ∧
  a.heap + a.stack < 2^64 ∧ Calls pg l p.input p.graphs pk ∧
  (∀ viaCLI, ReceiverRoute.observe program.receivers program.base.fields ctx pg.guarded.image viaCLI x =
    some (ReceiverRoute.expectedTrace viaCLI x,out,AuxRoute.model x ctx.cfg.settings p.graphs out pk.clock.phases)) ∧
  BudgetedHeaders.Substitution.analyze ctx program.base.slice pg.guarded.image.pipeline digest x =
    some (.success out) ∧
  Explains (PinDelta.authority limits) l.route pk file

theorem complete (program : Program pg) (digest : KeyRoute.Feed → σ) :
    check program target early a limits svc argv fs fmt io raw file claim = true ↔
    ∃ l p pk, Agreement program digest target early a limits svc argv fs fmt io raw file claim l p pk := by
  rw [check_iff]
  constructor
  · rintro ⟨l,p,h,ok,header,pk,ran,rfl,seen⟩
    have price := ((preflight_iff program).mp h).2.2
    obtain ⟨build,walk,published,calls,proof⟩ := MeteredRoute.bounded price ok ran
    obtain ⟨_,_,_,room,_,_,_,width⟩ := MeteredRoute.split ok
    exact ⟨l,p,pk,h,ok,header,ran,rfl,seen,(CommandTrace.clock_exact ran).1,prepared program price,
      build,walk,published,room,width,calls,receivers (p := p) program ran calls,
      BudgetedHeaders.Substitution.projected (pg := pg) (l := l) (q := p.input) (b := p.graphs)
        (pk := pk) program.base.slice digest calls,proof⟩
  · rintro ⟨l,p,pk,h,ok,header,ran,bytes,seen,_⟩
    exact ⟨l,p,h,ok,header,pk,ran,bytes,seen⟩

theorem rejects_header_abort (program : Program pg)
    (h : preflight program target true a.fees svc argv fs fmt = some (l,p))
    (failed : (io .header l.header).fault ≠ none) :
    check program target true a limits svc argv fs fmt io raw file claim = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,_,start,_,good,_⟩ := (check_iff program).mp ok
  cases h.symm.trans start
  exact failed (good rfl)

end RegexRel.SourceRelation.Checked.IntegratedRoute

namespace RegexRel.SourceMatch.Trust.IteratedMatch

open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Lift (Wire)
open RustNfaArena (Resources)
open RustParserAnchors (eraseAnchors)

structure Certificate (files : PublicPin.Files) where
  base : CombinedMatch.Certificate files
  classes : ClassRoute.Image base.shared.outer.core.exec.base.report.text
  iter : IterationRoute.Certificate base.shared.outer.core.exec.base.report.text

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  let base ← CombinedMatch.certify files
  let classes ← ClassRoute.attach (CombinedMatch.parser base)
  let iter ← IterationRoute.decode base.shared.outer.core.exec.base.report.text
  return ⟨base,classes,iter⟩

variable {files : PublicPin.Files}

def prepare (c : Certificate files) (rs : Resources) (cfg : NativeConfig)
    (pattern : String) : Option MatchPipeline.Prepared := do
  match ← ClassRoute.parse {c.classes with cursor := CombinedMatch.parser c.base} cfg pattern with
  | .error e => return .error e
  | .ok tree =>
    let g ← CompileRoute.fromExpr c.base.shared.compiler c.base.shared.outer.core.exec.base.compiler rs
      (eraseAnchors tree.expr)
    return .ok (tree,g)

theorem prepare_exact (c : Certificate files) (rs : Resources) (cfg : NativeConfig)
    (pattern : String) (width : pattern.utf8ByteSize < 2^64) :
    prepare c rs cfg pattern = CombinedMatch.prepare c.base rs cfg pattern := by
  rw [prepare,ClassRoute.substitute _ _ _ width]
  rfl

def analyze (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Option MatchPipeline.Analyzed :=
  SharedRoute.consume (prepare c rs cfg pattern) fun g =>
    IterationRoute.analyzePrepared c.base.shared.outer.core.exec
      {c.iter with edges := CombinedMatch.stepper c.base} rs time cfg g input

theorem analyze_exact (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) (width : pattern.utf8ByteSize < 2^64) :
    analyze c rs time cfg pattern input = CombinedMatch.analyze c.base rs time cfg pattern input := by
  unfold analyze CombinedMatch.analyze
  rw [prepare_exact _ _ _ _ width]
  apply congrArg
  funext graph
  exact IterationRoute.analyze_prepared_exact _ _ _ _ _ _ _

def execute (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Wire :=
  (analyze c rs time cfg pattern input).bind (MatchRoute.finish time cfg pattern input)

theorem execute_exact (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) (width : pattern.utf8ByteSize < 2^64) :
    execute c rs time cfg pattern input = CombinedMatch.execute c.base rs time cfg pattern input := by
  rw [execute,analyze_exact _ _ _ _ _ _ width]
  rfl

variable {rs : Resources} {time : Public.Time} {cfg : NativeConfig} {pattern input : String}

theorem public_eq (c : Certificate files) (domain : Public.Domain rs time cfg pattern input) :
    execute c rs time cfg pattern input = Public.analyze files rs time cfg pattern input := by
  rw [execute_exact _ _ _ _ _ _ (domain.parser.bytes.trans_lt (by decide))]
  exact CombinedMatch.public_eq c.base domain

theorem complete (c : Certificate files) (domain : Public.Domain rs time cfg pattern input) :
    Public.Result files.nfa rs time cfg pattern input (execute c rs time cfg pattern input) := by
  rw [execute_exact _ _ _ _ _ _ (domain.parser.bytes.trans_lt (by decide))]
  exact CombinedMatch.complete c.base domain

theorem early (c : Certificate files) (size : pattern.utf8ByteSize < 2^64)
    {diagnostic : MatchRelA4Unsupported.FrontendError} (failed : Parse.run cfg pattern = .error diagnostic) :
    execute c rs time cfg pattern input = MatchRoute.finish time cfg pattern input (.error diagnostic) := by
  rw [execute_exact _ _ _ _ _ _ size]
  exact CombinedMatch.early c.base size failed

end RegexRel.SourceMatch.Trust.IteratedMatch
