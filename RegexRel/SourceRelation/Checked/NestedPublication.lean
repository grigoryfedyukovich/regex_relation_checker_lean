module

public import RegexRel.SourceRelation.Checked.NestedAnalysis

/-! Command admission from the original texts, the mathematical resource
bounds and the external clocks. The checked run computes the operands and
their graphs. The completed analysis is shared with both caller modes. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.NestedPublication

open SourceMatch SourceMatch.Trust
open BuilderDispatch (Memory)
open RelationModel (Request)
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open ClockSites (Reading)
open MatchRelG3ConfigFile (Services)
open MatchRelG3CliEndpoint (Format)
open CanonicalProcess (Result Exit opts)
open JoinedCommand (base context)
open CommandSchedule (Admits)
open NestedCommand (analysis)
open QualifiedProcess (need)

set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

variable {pin : Canonical.Capture} {m : Memory} {p : JoinedCommand.Program pin}
  {mode : CanonicalRender.Mode p.process.command}
  {svc : Startup.Services} {argv : List String} {fs : Services I S} {fmt : Format I S}
  {io : Emit.Service} {l : SourceDelivery.Launch} {raw : List Reading}
  {q : QueryInput} {b : Prepared}

/-- No checked parser, compiler or command execution occurs in these
conditions. The last bound includes publication and the live witness. -/
def Fits (pin : Canonical.Capture) (io : Emit.Service) (l : SourceDelivery.Launch)
    (q : QueryInput) (b : Prepared) : Prop :=
  let x := l.val.fields.request
  let rs := FrontendStorage.reserve q
  FrontendStorage.static rs x q = true ∧ RelationModel.parse l.val.cfg.policy x = .ok q ∧
    RegexAbsenceCertificate.prepare rs q = some b ∧
    Resource.prepareCheck l.val.cfg.cap.toNat b = true ∧
    BudgetedOutput.budget (base pin io l) NativeStorage.policy x q b < 2^64

theorem plan_iff (im : NestedCommand.Image pin) (valid : m.Valid) :
    NestedPlanning.plan im m p io l = some (q,b) ↔ Fits pin io l q b := by
  rw [NestedPlanning.plan_exact im valid]
  let rs := FrontendStorage.reserve q
  let x := l.val.fields.request
  let cap := l.val.cfg.cap.toNat
  let cost := need NativeStorage.policy rs x q b cap
  constructor
  · intro planned
    obtain ⟨⟨_,automated⟩,out⟩ := BudgetedOutput.choose_iff.mp planned
    obtain ⟨checked,limits⟩ := QualifiedProcess.preflight_iff.mp
      (QualifiedProcess.automatic_iff.mp automated).1
    have static := (QualifiedProcess.allowed_iff.mp limits).1
    obtain ⟨read,built,safe⟩ := (Frontend.checked_iff _ _ _ _ _ _
      (FrontendStorage.inRange static)).mp checked
    exact ⟨static,read,built,safe,out⟩
  · rintro ⟨static,read,built,safe,out⟩
    have enough : cost < 2^64 := lt_of_le_of_lt (Nat.le_max_left _ _) out
    have space : SearchStorage.peak NativeStorage.policy b.query cap ≤ MatchRelG3CliEndpoint.wordMax := by
      have h : SearchStorage.peak NativeStorage.policy b.query cap ≤ cost :=
        (Nat.le_add_left _ _).trans (Nat.le_max_right _ _)
      unfold MatchRelG3CliEndpoint.wordMax
      omega
    apply BudgetedOutput.choose_iff.mpr
    refine ⟨⟨cost,QualifiedProcess.automatic_iff.mpr ⟨?_,rfl⟩⟩,out⟩
    apply QualifiedProcess.preflight_iff.mpr
    exact ⟨(Frontend.checked_iff _ _ _ _ _ _ (FrontendStorage.inRange static)).mpr
      ⟨read,built,safe⟩, QualifiedProcess.allowed_iff.mpr
      ⟨static,safe,NativeStorage.adequate,space,enough,le_rfl⟩⟩

/-- The command caller is not required to supply a graph pair or successful
plan. Compatibility of the clock record is independent of delivery. -/
theorem ordinary_iff (im : NestedCommand.Image pin) (valid : m.Valid)
    (entry : CanonicalEntry.run p.process.entry svc argv fs fmt = some (.ok l)) :
    (∃ a, NestedCommand.run im m p mode svc argv fs fmt io raw = some (.ordinary a)) ↔
      ∃ q b, Fits pin io l q b ∧ Admits b l.val.cfg.cap.toNat l.val.cfg.deadline.toNat raw := by
  simp only [NestedCommand.run_exact im valid]
  constructor
  · rintro ⟨a,actual⟩
    have old := actual
    rw [JoinedCommand.run_exact] at old
    obtain ⟨other,started,completed⟩ := CanonicalProcess.ordinary_iff.mp old
    cases Except.ok.inj (Option.some.inj (entry.symm.trans started))
    obtain ⟨⟨q,b⟩,planned,_⟩ := Option.bind_eq_some_iff.mp completed
    have bound : JoinedCommand.plan p io l = some (q,b) := planned
    exact ⟨q,b,(plan_iff (p := p) im valid).mp
      ((NestedPlanning.plan_exact im valid p io l).trans bound),
      (CommandSchedule.ordinary_iff entry bound).mp ⟨a,actual⟩⟩
  · rintro ⟨q,b,fits,clock⟩
    have planned := (plan_iff (p := p) im valid).mpr fits
    rw [NestedPlanning.plan_exact im valid] at planned
    exact (CommandSchedule.ordinary_iff entry planned).mpr clock

/-- This is a statement about the new path at both entries. There is one
clock trace and one measured record. The plan, continuation, direct return
and publisher agree on the actual graphs. -/
structure Shared (im : NestedCommand.Image pin) (m : Memory) (p : JoinedCommand.Program pin)
    (io : Emit.Service) (l : SourceDelivery.Launch) (argv : List String) (raw : List Reading)
    (q : QueryInput) (a : Result) : Prop where
  plan : NestedPlanning.plan im m p io l = some (q,a.built)
  suffix : raw = ClockSites.readings a.reached.observed.timed.trace ++ a.reached.unread
  measured : AnalysisSearch.Certified p.process.command.pipeline p.witness ByteArray.empty argv
    l.val.fields.request l.val.cfg q a.built a.reached.observed.timed.trace.events a.reached.observed a.reply
  direct : NestedCommand.analysis im m p.preparation p.witness (context pin io l q).route l.val.cfg
    (context pin io l q).first false ByteArray.empty argv l.val.fields.request
    a.reached.observed.timed.trace.events =
    some (.returned ⟨TextEntry.expected false l.val.fields.request,q,a.built⟩ a.reached.observed
      (.direct (.ok (a.reply,a.fields))))
  cli : NestedCommand.consume p io l q a.built argv a.reached.observed.timed.trace.events =
    some (.returned ⟨TextEntry.expected true l.val.fields.request,q,a.built⟩ a.reached.observed
      (.publish a.reply a.fields 99))

theorem linked (im : NestedCommand.Image pin) (valid : m.Valid) {a : Result}
    (actual : CanonicalProcess.runOrdinary p.process mode io l raw = some a) :
    ∃ q, Shared im m p io l argv raw q a := by
  obtain ⟨q,planned,tail,rel,cli⟩ := JoinedCommand.shared actual argv
  have agree := CanonicalProcess.ordinary_agrees actual
  have elapsed := (phase_trace_agrees agree.phases).2.2.2.2.1
  have phases : a.reached.elapsed.phases = a.reached.observed.timed.trace.phases :=
    congrArg ClockSites.Result.phases elapsed
  refine ⟨q,(NestedPlanning.plan_exact im valid p io l).trans planned,tail,rel.measured,?_,?_⟩
  · rw [NestedCommand.analysis_exact im valid,agree.typed,agree.request,phases]
    exact rel.direct
  · rw [NestedCommand.consume_exact planned]
    exact cli

/-- All allocation and clock conditions are predicates on the source
semantics. There is no caller-supplied analysis return or prepared pair. -/
def ResourcesAndClock (pin : Canonical.Capture) (io : Emit.Service)
    (l : SourceDelivery.Launch) (raw : List Reading) (q : QueryInput) : Prop :=
  let x := l.val.fields.request
  let rs := FrontendStorage.reserve q
  FrontendStorage.static rs x q = true ∧
    Resource.preflight l.val.cfg.cap.toNat rs q = true ∧
    ∀ b, RegexAbsenceCertificate.prepare rs q = some b →
      BudgetedOutput.budget (base pin io l) NativeStorage.policy x q b < 2^64 ∧
      Admits b l.val.cfg.cap.toNat l.val.cfg.deadline.toNat raw

/-- Either the new parser reports the same first-sided error (with its
actual delivery), or a source query with sufficient resources enters
both callers. No assumption about successful output transport. -/
theorem full_return (im : NestedCommand.Image pin) (valid : m.Valid)
    (entry : CanonicalEntry.run p.process.entry svc argv fs fmt = some (.ok l))
    (width : Observed.InRange l.val.fields.request) :
    match TextPreparation.readSource l.val.cfg l.val.fields.request with
    | .error e => ∀ elapsed, FailureTrace.ObservedTime e raw elapsed →
        let plan : FailureTrace.Plan := ⟨l.val,e,elapsed⟩
        NestedCommand.run im m p mode svc argv fs fmt io raw =
          some (.diagnostic (.frontend plan (plan.produce io).trace)) ∧
          Diagnostics.FirstFailure l.val.cfg l.val.fields.request e ∧
          Delivery.seen (plan.produce io).trace = plan.write.seen io
    | .ok q => ResourcesAndClock pin io l raw q →
        ∃ a, NestedCommand.run im m p mode svc argv fs fmt io raw = some (.ordinary a) ∧
          Shared im m p io l argv raw q a ∧ CanonicalProcess.Agreement p.process mode io l raw a ∧
          a.fields.witness.map (·.value) = a.reply.witness ∧
          (Publication.code (opts (base pin io l) a.reached.elapsed) a.reply ≠ 0 ↔
            MatchCLI.fails l.val.ci.rule (Publication.status a.reply.verdict) = true) := by
  cases parsed : TextPreparation.readSource l.val.cfg l.val.fields.request with
  | error e =>
    intro elapsed timed
    let plan : FailureTrace.Plan := ⟨l.val,e,elapsed⟩
    have first := (FailureTrace.parse_iff p.process.failure.failure _ _ e width).mp (by
      rw [NestedPlanning.failed_query _ _ _ width,parsed])
    have front := (CanonicalFailures.run_iff (p := p.process.failure) (svc := svc)
      (argv := argv) (fs := fs) (fmt := fmt) (io := io) (raw := raw) (q := plan)
      (trace := (plan.produce io).trace)).mpr ⟨l,entry,width,rfl,first,timed,rfl⟩
    refine ⟨?_,first,(CanonicalFailures.source front).2.2.2⟩
    have read := (NestedPlanning.operands_exact im p l width).trans (congrArg some parsed)
    have failed := NestedPlanning.failure_exact im p l raw
    rw [read,Option.bind_some,(CanonicalFailures.frontend_iff _ _ _ plan).mpr
      ⟨width,rfl,first,timed⟩] at failed
    simp only [NestedCommand.run,entry,Bind.bind,Option.bind_some,read]
    have stop : NestedCommand.ordinary im m p mode io l argv raw (.error e) = none := rfl
    simp only [stop,failed,Option.bind_some,pure,FailureTrace.Plan.script_exact]
    rfl
  | ok q =>
    rintro ⟨static,room,service⟩
    obtain ⟨b,built,safe⟩ := (Resource.preflight_iff _ _ _).mp room
    obtain ⟨budget,clock⟩ := service b built
    have read := TextPreparation.read_source_pipeline p.preparation l.val.cfg l.val.fields.request width
    rw [parsed] at read
    have source := (Frontend.read_iff _ _ _ _ width).mp read.symm
    have planned := (plan_iff (p := p) im valid).mpr
      (show Fits pin io l q b from ⟨static,source,built,safe,budget⟩)
    rw [NestedPlanning.plan_exact im valid] at planned
    obtain ⟨a,actual,_,agrees,_⟩ := JoinedCommand.complete (mode := mode) entry
      ((CommandSchedule.compatible_iff planned).mpr clock)
    have done := actual
    rw [JoinedCommand.run_exact] at done
    obtain ⟨other,start,ordinary⟩ := CanonicalProcess.ordinary_iff.mp done
    cases Except.ok.inj (Option.some.inj (entry.symm.trans start))
    obtain ⟨q',same⟩ := linked (p := p) (argv := argv) im valid ordinary
    have exactPlan := same.plan
    rw [NestedPlanning.plan_exact im valid] at exactPlan
    have eq := congrArg Prod.fst (Option.some.inj (exactPlan.symm.trans planned))
    change q' = q at eq
    subst q'
    exact ⟨a,(NestedCommand.run_exact im valid p mode svc argv fs fmt io raw).trans actual,
      same,agrees,CanonicalProcess.witness_fields agrees,CanonicalProcess.policy_code agrees⟩

end RegexRel.SourceRelation.Checked.NestedPublication
