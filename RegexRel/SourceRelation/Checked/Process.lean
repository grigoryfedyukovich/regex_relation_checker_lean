module
public import RegexRel.SourceMatch.Fix04.Route

public import RegexRel.SourceRelation.Checked.Analysis
public import RegexRel.SourceRelation.Checked.Preflight
public import RegexRel.SourceRelation.Correspondence
public import RegexRel.RelationEvidence.Results

/-! Composing the prepared workers, artifact-linked validator and ordinary
process. This endpoint retains the reviewed frontend and publication services.
It accepts phase data through the context. Its proof does not turn a supplied
timing projection into measured execution. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Process

open SourceMatch
open RelationModel (Request)
open Canonical (Context)
open MatchRelG3CliEndpoint (Options Format)
open MatchRelG3ConfigFile (Services)
open RegexAbsenceCertificate (Prepared prepare)
open RegexScalarCodec (QueryInput)

def workers (image : Image) : Workers := fun _ => execute image

def route (image : Image) (ctx : Context) (x : Request) : Option Command.Exit := do
  match ← analyze (workers image) ctx x with
  | .frontend _ =>
    (Diagnostics.process ctx.pin.mir ctx.route ctx.cfg ctx.first ctx.second ctx.clock
      (Dispatch.tokens x) ctx.options ctx.io).map Command.Exit.diagnostic
  | .invalidWitness _ => none
  | .success reply =>
    if !Dispatch.certify SourceMatch.Fix04.runner x then none else
      let built ← Canonical.preflight ctx x
      let bytes := Canonical.output ctx x built reply
      return .analyzed ⟨x, built, reply, Emit.play ctx.io (Publication.script ctx.options reply bytes)⟩

def invoke (image : Image) (ctx : Context) (svc : Startup.Services) (args : List String)
    (fs : Services I S) (fmt : Format I S) : Option Command.Exit := do
  match ← Startup.start svc args fs fmt with
  | .error p => pure (.configuration p)
  | .ok (fields,cfg,_) =>
    if Command.matchesConfig ctx fields.options cfg then route image ctx fields.request else none

def fromCapture (ctx : Context) (svc : Startup.Services) (args : List String)
    (fs : Services I S) (fmt : Format I S) : Option Command.Exit :=
  (decode ctx.pin.mir).bind fun image => invoke image ctx svc args fs fmt

variable {ctx : Context} {image : Image} {x : Request} {q : QueryInput}
  {svc : Startup.Services} {fs : Services I S} {flags : List String} {o : Options}

theorem route_exact (admitted : decode ctx.pin.mir = some image) (x : Request) :
    route image ctx x = Command.route ctx x := by
  have agree : ∀ query, (workers image query).Refines := worker_refines admitted
  rw [route, analyze_exact agree, Command.route]
  cases h : Canonical.analyze ctx x with
  | none => rfl
  | some result =>
    cases result with
    | frontend | invalidWitness => rfl
    | success reply =>
      simp only [Canonical.run, Dispatch.read_tokens, Dispatch.checked, h,
        Bind.bind, Option.bind_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases Canonical.preflight ctx x <;> rfl

theorem invoke_exact (admitted : decode ctx.pin.mir = some image) (svc : Startup.Services)
    (args : List String) (fs : Services I S) (fmt : Format I S) :
    invoke image ctx svc args fs fmt = Command.invoke ctx svc args fs fmt := by
  simp only [invoke, Command.invoke, route_exact admitted]
  rfl

theorem from_capture_exact (admitted : decode ctx.pin.mir = some image)
    (svc : Startup.Services) (args : List String) (fs : Services I S) (fmt : Format I S) :
    fromCapture ctx svc args fs fmt = Command.invoke ctx svc args fs fmt := by
  rw [fromCapture, admitted]
  exact invoke_exact admitted svc args fs fmt

/-- Derive graph width and arithmetic room from the executable guard.
The result relates the *same* checked worker run to validation, delivery
and the original-language certificate. -/
theorem planned (admitted : decode ctx.pin.mir = some image)
    (entry : Command.Entry ctx svc flags fs o x) (fmt : Format I S)
    (read : RelationModel.parse ctx.cfg.policy x = .ok q)
    (allocated : ctx.first = RelationModel.Admission.allocation ctx.cfg.policy.wordMax q)
    (same : ctx.second = ctx.first)
    (safe : Resource.preflight ctx.cfg.cap.toNat ctx.first q = true)
    (sent : ∀ bytes, ctx.io (Emit.body ctx.options.json) bytes = .delivered) :
    ∃ b r, prepare ctx.first q = some b ∧
      fromCapture ctx svc (flags ++ Startup.suffix x) fs fmt = some (.analyzed r) ∧
      Qualified ctx x q b r ∧ AnalysisResult (workers image) ctx x q b r.reply ∧
      r.reply = Command.computed ctx b := by
  obtain ⟨fits, room⟩ := Resource.preflight_planned_bounds ctx q allocated safe
  obtain ⟨b,r,built,executed,decision,returned⟩ :=
    Command.planned_process entry fmt read fits allocated same room sent
  have wide : 1 ≤ ctx.cfg.policy.wordMax := by
    change 1 ≤ MatchRelG3CliEndpoint.wordMax
    decide
  have bounded : ctx.cfg.policy.maxRepeat ≤ ctx.cfg.policy.wordMax :=
    MatchRelG3CliEndpoint.unsigned_bound ctx.cfg.repeatLimit
  have agree : ∀ query, (workers image query).Refines := worker_refines admitted
  obtain ⟨reply, checked⟩ := canonical_analysis_complete agree ctx x
    same wide bounded read built (room b built)
  have exactReply : reply = r.reply := AnalysisReturn.success.inj (Option.some.inj
    (checked.returned.symm.trans ((analyze_exact agree ctx x).trans decision.called)))
  subst reply
  exact ⟨b,r,built,(from_capture_exact admitted _ _ _ _).trans executed,
    (qualified_iff r).mpr decision,checked,returned⟩

end RegexRel.SourceRelation.Checked.Process

namespace RegexRel.RelationEvidence

open SourceRelation SourceRelation.Checked
open SourceMatch
open RelationModel (Request)
open MatchRelG3CliEndpoint (Options Format)
open MatchRelG3ConfigFile (Services)
open RegexAbsenceCertificate (prepare)
open RegexScalarCodec (QueryInput)

variable {ctx : Canonical.Context} {image : Image} {x : Request} {q : QueryInput}
  {svc : Startup.Services} {fs : Services I S} {flags : List String} {o : Options}

/-- Bind the returned projection and CLI receipt to the prefix consumed by
the independent verifier. The structured payload is before wire encoding. -/
theorem process_agrees (admitted : Checked.decode ctx.pin.mir = some image)
    (entry : Command.Entry ctx svc flags fs o x) (fmt : Format I S)
    (read : RelationModel.parse ctx.cfg.policy x = .ok q)
    (allocated : ctx.first = RelationModel.Admission.allocation ctx.cfg.policy.wordMax q)
    (same : ctx.second = ctx.first)
    (safe : Resource.preflight ctx.cfg.cap.toNat ctx.first q = true)
    (sent : ∀ bytes, ctx.io (Emit.body ctx.options.json) bytes = .delivered) :
    ∃ b r, prepare ctx.first q = some b ∧
      Checked.Process.fromCapture ctx svc (flags ++ Startup.suffix x) fs fmt = some (.analyzed r) ∧
      Qualified ctx x q b r ∧
      ∃ actual rows, Checked.execute image b.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
          ctx.clock = some actual ∧
        emit (inputFor b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock) = some rows ∧
        check (inputFor b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock) rows = some actual ∧
        r.reply = RustNfaBackend.project b.profile actual := by
  obtain ⟨b,r,built,invoked,qualified,checked,returned⟩ :=
    Checked.Process.planned admitted entry fmt read allocated same safe sent
  obtain ⟨actual, _, ran, _, _, _⟩ := checked.execution
  let i := inputFor b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock
  obtain ⟨rows, emitted, accepted⟩ := worker_emits (i := i) admitted ctx.accepted.2.2 ran
  have driver : RustSearchDriver.run b.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
      ctx.clock = some actual := (check_sound accepted).2.1
  refine ⟨b,r,built,invoked,qualified,actual,rows,ran,emitted,accepted,?_⟩
  simpa [Command.computed, RelationModel.evaluate, driver] using returned

end RegexRel.RelationEvidence
