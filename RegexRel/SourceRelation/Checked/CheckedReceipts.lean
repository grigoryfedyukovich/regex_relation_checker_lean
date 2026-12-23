module

public import RegexRel.SourceRelation.Checked.FailureTrace
public import RegexRel.SourceRelation.Checked.CallRoute
public import RegexRel.SourceRelation.Checked.OutputStorage
public import RegexRel.SourceRelation.Checked.GuardedProcess

/-! Same-input composition for the guarded CLI. The admission test checks
the second CLI's own receiver, arguments, calls and continuations. Its
conditional one-block shift maps the Fix 04 residual site bb134 to bb135. Only then may the
call interpreter use the original numbering. Heap and stack preflight
is independent of the untrusted observations, file and proposed output. -/
@[expose] public section
namespace RegexRel.SourceRelation.Checked.CheckedReceipts

open SourceMatch RelationEvidence
open SourceDelivery (Launch session)
open RouteEnvelope (env erase)
open Resource.LiveStorage (Policy)
open CommandTrace (Packet)
open OutputStorage (Fees)
open RegexScalarCodec (QueryInput)
open RegexAbsenceCertificate (Prepared)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def relocate (p : CallRoute.Program) : CallRoute.Program :=
  { p with resume := p.resume.take 11 ++ [GuardSites.blockId 134] }

def normalized (p : CallRoute.Program) : CallRoute.Program :=
  { p with resume := p.resume.take 11 ++ [134] }

def extract (lib cli : String) : Option CallRoute.Program :=
  CallRoute.candidate (Artifact.rows lib).toArray (GuardSites.aligned (Artifact.rows cli).toArray)

structure Program (pin : Canonical.Capture) where
  guarded : GuardedProcess.Program pin
  base : CallRoute.Program
  actual : CallRoute.Program
  source : CallRoute.decode pin.mir guarded.image.cli = some base
  fresh : extract pin.mir guarded.candidate.cli = some actual
  relocated : actual = relocate base

def load {pin : Canonical.Capture} (g : GuardedProcess.Program pin) : Option (Program pin) :=
  match a : CallRoute.decode pin.mir g.image.cli with
  | none => none
  | some original =>
    match b : extract pin.mir g.candidate.cli with
    | none => none
    | some corrected =>
      if eq : corrected = relocate original then some ⟨g,original,corrected,a,b,eq⟩ else none

variable {pin : Canonical.Capture} {pg : Program pin} {p : Policy} {f : Fees}
    {heap stack : Nat} {limits : Schema.Limits} {svc : Startup.Services} {argv : List String}
    {fs : MatchRelG3ConfigFile.Services I S} {io : Emit.Service} {raw : List ClockSites.Reading}
    {file : ByteArray} {claim : MatchCLI.Process} {l : Launch} {pk : Packet}
    {q : QueryInput} {b : Prepared}

theorem restored (pg : Program pin) :
    normalized pg.actual = pg.base ∧ pg.actual.resume.drop 10 = [132,135] ∧
    pg.base.resume.drop 10 = [132,134] := by
  rw [pg.relocated,(CallRoute.decode_iff.mp pg.source).2]
  exact ⟨rfl,rfl,rfl⟩

theorem paired (pg : Program pin) :
    CallRoute.decode pin.mir pg.guarded.image.cli = some (normalized pg.actual) ∧
    extract pin.mir pg.guarded.candidate.cli = some (relocate pg.base) ∧
    pg.guarded.candidate.cli = GuardSites.transform pg.guarded.image.cli := by
  rw [(restored pg).1,← pg.relocated]
  exact ⟨pg.source,pg.fresh,(GuardedProcess.linked pg.guarded).1⟩

def plan (pg : Program pin) (p : Policy) (f : Fees) (heap stack : Nat)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S) :
    Option (Launch × QueryInput × Prepared) := do
  let launch ← session pg.guarded.image svc argv fs
  let pair ← OutputStorage.plan (env pin launch) pg.guarded.image p f launch.val.fields.request heap stack
  return (launch,pair)

theorem plan_iff :
    plan pg p f heap stack svc argv fs = some (l,q,b) ↔
      session pg.guarded.image svc argv fs = some l ∧
      OutputStorage.plan (env pin l) pg.guarded.image p f l.val.fields.request heap stack =
        some (q,b) := by
  constructor
  · intro ok
    obtain ⟨u,start,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨pair,made,h⟩ := Option.bind_eq_some_iff.mp h
    change some (u,pair) = some (l,q,b) at h
    cases h
    exact ⟨start,made⟩
  · rintro ⟨start,made⟩
    exact Option.bind_eq_some_iff.mpr ⟨_,start,Option.bind_eq_some_iff.mpr ⟨_,made,rfl⟩⟩

def check (pg : Program pin) (p : Policy) (f : Fees) (heap stack : Nat) (limits : Schema.Limits)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (io : Emit.Service) (raw : List ClockSites.Reading) (file : ByteArray)
    (claim : MatchCLI.Process) : Bool :=
  (plan pg p f heap stack svc argv fs).isSome &&
    GuardedProcess.check pg.guarded p limits svc argv fs io raw file claim

theorem check_iff :
    check pg p f heap stack limits svc argv fs io raw file claim = true ↔
      (∃ start a g, plan pg p f heap stack svc argv fs = some (start,a,g)) ∧
      GuardedProcess.check pg.guarded p limits svc argv fs io raw file claim = true := by
  simp only [check,Bool.and_eq_true,Option.isSome_iff_exists,Prod.exists]

theorem refused (tooSmall : plan pg p f heap stack svc argv fs = none) :
    check pg p f heap stack limits svc argv fs io raw file claim = false := by
  simp [check,tooSmall]

abbrev context (pin : Canonical.Capture) (l : Launch) (q : QueryInput) (pk : Packet) :=
  Observed.configure (QualifiedProcess.allocate (env pin l) q) pk.clock

/-- One launch, one prepared graph and one result for both call paths,
storage, the minimality or stop evidence and the actual guarded write. -/
def Agrees (pg : Program pin) (p : Policy) (f : Fees) (heap stack : Nat) (limits : Schema.Limits)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (io : Emit.Service) (raw : List ClockSites.Reading) (file : ByteArray)
    (claim : MatchCLI.Process) (l : Launch) (q : QueryInput) (b : Prepared) (pk : Packet) : Prop :=
  let x := l.val.fields.request
  let ctx := context pin l q pk
  plan pg p f heap stack svc argv fs = some (l,q,b) ∧
  OutputStorage.Covered (env pin l) p f x q b heap stack pk ∧
  claim.out.size ≤ BudgetedOutput.frameSize (env pin l) b ∧
  CallRoute.Qualified ctx pg.guarded.image (normalized pg.actual) x q b pk.result.reply
    (RelationModel.Request.holds ctx.cfg.policy x) ∧
  Explains (PinDelta.authority limits) l pk file ∧
  GuardedProcess.Formats pin l (erase pk) claim ∧
  file = pk.file ∧ claim = GuardedProcess.proposal pin l (erase pk) ∧
  GuardedProcess.run pg.guarded p limits svc argv fs io raw =
    some (l,GuardedProcess.packet pin l (erase pk) io) ∧
  Emit.observe (GuardedProcess.packet pin l (erase pk) io).result.trace = some claim

theorem complete
    (clap : ∀ fields, Flags.recognize argv = some fields → svc.parseFrom argv = some fields)
    (fmt : MatchRelG3CliEndpoint.Format I S) :
    check pg p f heap stack limits svc argv fs io raw file claim = true ↔
    ∃ start a g result, Agrees pg p f heap stack limits svc argv fs io raw file claim
      start a g result := by
  rw [check_iff]
  constructor
  · rintro ⟨⟨l,q,b,planned⟩,checked⟩
    obtain ⟨start,result,acc,explained,out,formats,sent⟩ :=
      (GuardedProcess.original_language clap fmt).mp checked
    obtain ⟨launch,good⟩ := plan_iff.mp planned
    cases launch.symm.trans acc.1
    have generated := RouteEnvelope.generate_iff.mpr
      ⟨acc.1,result,acc.2.1,rfl⟩
    have made := acc.2.1
    unfold SourceDelivery.run at made
    rw [launch] at made
    simp only [Bind.bind,Option.bind_some] at made
    have covered := OutputStorage.preflight made good
    obtain ⟨_,_,bytes,_,_,_,_,a,g,_,previous,_,_,_,_,_,_,_,_,_,_,_,cert,_,reply,_⟩ := acc
    cases (OutputStorage.plan_iff.mp good).1.symm.trans previous
    let ctx := context pin l q result
    have checkedGraph : Trust.Frontend.checked pg.guarded.image.pipeline.base.frontend
        ctx.cfg ctx.first l.val.fields.request = some (q,b) :=
      (QualifiedProcess.preflight_iff.mp (BudgetedOutput.ready previous)).1
    have decoded : CallRoute.decode ctx.pin.mir pg.guarded.image.cli = some (normalized pg.actual) :=
      (paired pg).1
    obtain ⟨report,calls⟩ := CallRoute.all_commands (ctx := ctx) (pg := pg.guarded.image)
      decoded cert.front.source rfl checkedGraph
    have agree := calls.cliCall
    rw [CallRoute.analyze_exact ctx pg.guarded.image decoded] at agree
    have same := Option.some.inj (agree.symm.trans cert.analysis)
    have reportEq : report = result.result.reply := by rw [reply]; injection same
    rw [reportEq] at calls
    refine ⟨l,q,b,result,planned,covered,?_,calls,explained,formats,bytes,out,
      GuardedProcess.run_iff.mpr ⟨_,generated,rfl⟩,sent⟩
    rw [out]
    change (OutputStorage.guard (env pin l) result.result.request result.result.built result).size ≤ _
    rw [covered.request,covered.built]
    exact covered.guarded
  · rintro ⟨start,a,g,result,planned,_,_,_,_,_,bytes,out,ran,sent⟩
    exact ⟨⟨_,_,_,planned⟩,GuardedProcess.delivered_iff.mpr
      ⟨_,_,ran,bytes,out,sent⟩⟩


/-- A parser failure does not require a search file. Check its reached
clock sites and actual write, including an interrupted write. -/
def diagnostic (pg : Program pin) (svc : Startup.Services) (argv : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (io : Emit.Service)
    (raw : List ClockSites.Reading) (seen : Delivery.Seen) : Bool :=
  match FailureTrace.load pg.guarded.image with
  | none => false
  | some sites => FailureTrace.verify sites svc argv fs io raw seen

theorem diagnostic_iff (seen : Delivery.Seen) :
    diagnostic pg svc argv fs io raw seen = true ↔
      (∃ sites, FailureTrace.load pg.guarded.image = some sites) ∧
      ∃ early, FailureTrace.Reached svc argv fs raw early ∧ early.write.seen io = seen := by
  unfold diagnostic
  cases h : FailureTrace.load pg.guarded.image with
  | none => simp
  | some sites => simp only [FailureTrace.verify_iff,Option.some.injEq,exists_eq',true_and]

theorem early_calls {early : FailureTrace.Plan}
    (reached : FailureTrace.Reached svc argv fs raw early) (pg : Program pin) (io : Emit.Service) :
    let ctx := Entry.context pin io early.start reached.ready.route
    let calls := normalized pg.actual
    CallRoute.analyze ctx pg.guarded.image calls early.request = some (.frontend early.failure) ∧
      CallRoute.direct ctx pg.guarded.image calls early.request = some (.frontend early.failure) := by
  let ctx := Entry.context pin io early.start reached.ready.route
  have decoded : CallRoute.decode ctx.pin.mir pg.guarded.image.cli = some (normalized pg.actual) :=
    (paired pg).1
  change CallRoute.analyze ctx _ _ _ = _ ∧ CallRoute.direct ctx _ _ _ = _
  rw [CallRoute.direct_exact ctx pg.guarded.image decoded, and_self,
    CallRoute.analyze_exact ctx pg.guarded.image decoded,Pipeline.analyze_exact]
  apply SourceProcess.frontend_error
  erw [← Trust.ClassEscape.read_exact _ _ _ _ pg.guarded.image.pipeline.same]
  exact (Delivery.first_iff ctx pg.guarded.image.pipeline _ _ reached.ready.width).mpr reached.first

/-- A failed parse and an admitted plan for this argv cannot coexist,
even when two different clock traces or services for writing are used. -/
theorem disjoint {seen : Delivery.Seen}
    (clap : ∀ fields, Flags.recognize argv = some fields → svc.parseFrom argv = some fields)
    (earlyClap : FailureTrace.Clap svc argv) (fmt : MatchRelG3CliEndpoint.Format I S)
    (bad : diagnostic pg svc argv fs io raw seen = true) :
    plan pg p f heap stack svc argv fs = none := by
  obtain ⟨_,early,reached,_⟩ := (diagnostic_iff _).mp bad
  cases h : plan pg p f heap stack svc argv fs with
  | none => rfl
  | some found =>
    obtain ⟨start,input,graph⟩ := found
    obtain ⟨launched,good⟩ := plan_iff.mp h
    have ordinary := Entry.starts pg.guarded.image.loaded clap
      (SourceDelivery.session_sound launched) fmt
    have err := reached.ready.start earlyClap fmt
    have eq := Option.some.inj (ordinary.symm.trans err)
    have fields : start.val.fields = early.start.fields := by
      injection eq with q; exact (Prod.mk.inj q).1
    have cfg : start.val.cfg = early.start.cfg := by
      injection eq with q; exact (Prod.mk.inj (Prod.mk.inj q).2).1
    let ctx := QualifiedProcess.allocate (env pin start) input
    have prepared : Trust.Frontend.checked pg.guarded.image.pipeline.base.frontend
        ctx.cfg ctx.first start.val.fields.request = some (input,graph) :=
      (QualifiedProcess.preflight_iff.mp
        (BudgetedOutput.ready (OutputStorage.plan_iff.mp good).1)).1
    have fail : Diagnostics.FirstFailure ctx.cfg start.val.fields.request early.failure := by
      change Diagnostics.FirstFailure start.val.cfg _ _
      rw [fields,cfg]
      exact reached.first
    have width : Observed.InRange start.val.fields.request := by
      rw [fields]; exact reached.ready.width
    have rejected := (Delivery.first_iff ctx pg.guarded.image.pipeline _ _ width).mpr fail
    erw [Trust.ClassEscape.read_exact _ _ _ _ pg.guarded.image.pipeline.same] at rejected
    unfold Trust.Frontend.checked at prepared
    simp only [rejected,Bind.bind,Option.bind_some] at prepared
    contradiction

theorem no_certificate {seen : Delivery.Seen}
    (clap : ∀ fields, Flags.recognize argv = some fields → svc.parseFrom argv = some fields)
    (earlyClap : FailureTrace.Clap svc argv) (fmt : MatchRelG3CliEndpoint.Format I S)
    (bad : diagnostic pg svc argv fs io raw seen = true)
    (other : Emit.Service) (events : List ClockSites.Reading) :
    check pg p f heap stack limits svc argv fs other events file claim = false :=
  refused (disjoint clap earlyClap fmt bad)

end RegexRel.SourceRelation.Checked.CheckedReceipts
