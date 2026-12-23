module
public import RegexRel.SourceMatch.Fix04.Route

public import RegexRel.SourceRelation.Correspondence
public import RegexRel.SourceRelation.PinnedSearch
public import RegexRel.SourceRelation.PinnedValidation

/-! The decoded product insertion branches and the artifact-based witness
validator run in the same typed analysis. Empty uses the reviewed unary
search and the artifact-based validator. The process model publishes the
report from that analysis. Other Rust operations and publication retain
the reviewed translation and external service contracts. -/

@[expose] public section
namespace RegexRel.SourceRelation.PinnedProcess

open SourceMatch
open Canonical (Context Room)
open Command (Entry computed)
open RelationModel (Request)
open RelationModel.Admission (allocation)
open RegexAbsenceCertificate (Prepared prepare)
open RegexScalarCodec (QueryInput)
open MatchRelG3CliEndpoint (Options Format)
open MatchRelG3ConfigFile (Services)
open RustNfaCompile (stateCost)

def finish (ctx : Context) (built : Prepared) : Option AnalysisReturn := do
  let found ← PinnedSearch.runPrepared ctx.pin.mir built ctx.cfg.cap.toNat
    ctx.cfg.deadline.toNat ctx.clock
  let validated ← PinnedValidation.validatePrepared ctx.pin.files.builtin.publicFiles.nfa
    built (beforeValidation found)
  pure (match validated with
    | .ok report => .success report
    | .error text => .invalidWitness text)

theorem finish_exact (ctx : Context) (built : Prepared) :
    finish ctx built = SourceRelation.finish ctx.cfg ctx.clock built := by
  have nfa := SourceMatch.Fix04.ProcessPin.nfa_bound ctx.pin.loaded
  unfold finish SourceRelation.finish attemptPrepared
  rw [PinnedSearch.run_prepared_exact ctx.pin.checked]
  cases Search.run built.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock with
  | none => rfl
  | some found =>
    simp [PinnedValidation.validate_prepared_exact nfa]
    rfl

def analyze (ctx : Context) (x : Request) : Option AnalysisReturn := do
  let selector ← SourceBridgeSelector.decode SourceMatch.Fix04.runner
  let route ← selector.resolve ctx.route
  if gate ctx.pin.mir route ctx.cfg then
    match x with
    | .empty pattern =>
      match Parse.run ctx.cfg pattern with
      | .error error => some (.frontend (frontendFailure .regex error))
      | .ok tree => (buildOne ctx.first tree).bind (finish ctx)
    | .pair kind left right =>
      match parsePair ctx.cfg left right with
      | .error failure => some (.frontend failure)
      | .ok trees => (buildPair kind ctx.first ctx.second trees).bind (finish ctx)
  else none

/-- The selected analyzer consumes the same patterns and preserves the
complete return of the reviewed analysis model. -/
theorem analyze_exact (ctx : Context) (x : Request) :
    analyze ctx x = Canonical.analyze ctx x := by
  have selected := (SourceBridgeSelector.selector_resolves ctx.route).mpr ctx.accepted.1
  have choice : SourceBridgeSelector.canonicalProgram.resolve ctx.route = some ctx.route :=
    selected.trans (congrArg some ctx.accepted.1.symm)
  have endOfRun : finish ctx = SourceRelation.finish ctx.cfg ctx.clock :=
    funext (finish_exact ctx)
  cases x <;>
    simp only [analyze, SourceBridgeSelector.checked_selector, choice, Bind.bind, Option.bind,
      Canonical.analyze, analyzeEmpty, analyzeBinary, endOfRun] <;> rfl

def run (ctx : Context) (args : List String) : Option Publication.Result := do
  let x ← Dispatch.read args
  if !Dispatch.certify SourceMatch.Fix04.runner x then none else
    let .success reply ← analyze ctx x | none
    let b ← Canonical.preflight ctx x
    pure ⟨x,b,reply,
      Emit.play ctx.io (Publication.script ctx.options reply (Canonical.output ctx x b reply))⟩

theorem run_exact (ctx : Context) (args : List String) :
    run ctx args = Canonical.run ctx args := by
  simp only [run, Canonical.run, analyze_exact]
  rfl

/-- Entry for the successful analysis branch, after ordinary CLI decoding
and checked configuration. Failure-specific exits use Command.invoke. -/
def invoke (ctx : Context) (svc : Startup.Services) (args : List String) (fs : Services I S)
    (fmt : Format I S) : Option Publication.Result := do
  let .ok (fields,cfg,_) ← Startup.start svc args fs fmt | none
  if Command.matchesConfig ctx fields.options cfg then
    run ctx (Dispatch.tokens fields.request)
  else none

variable {ctx : Context} {x : Request} {q : QueryInput}
  {svc : Startup.Services} {fs : Services I S} {flagsArg : List String} {o : Options}

theorem invoke_entry (entry : Entry ctx svc flagsArg fs o x) (fmt : Format I S) :
    invoke ctx svc (flagsArg ++ Startup.suffix x) fs fmt = run ctx (Dispatch.tokens x) := by
  have decoded := Startup.decoded entry.ordinary entry.flags
  have started := (Startup.start_exact (fs := fs) (fmt := fmt) (cfg := ctx.cfg) decoded
    entry.silent).mpr entry.effective
  simp [invoke, started, Command.same_settings ctx o entry.silent entry.settings]

/-- Derive successful graph preparation from the two operands and their
calculated allocation. The decoded search and artifact-based validator
produce the reply consumed by both command executions. The clock, counter
width, startup services, and ordinary output delivery remain premises. -/
theorem planned_pinned_process (entry : Entry ctx svc flagsArg fs o x) (fmt : Format I S)
    (read : RelationModel.parse ctx.cfg.policy x = .ok q)
    (fits : ∀ a ∈ q.operands, stateCost ctx.cfg.policy.wordMax a.ast ≤ ctx.cfg.policy.wordMax)
    (allocated : ctx.first = allocation ctx.cfg.policy.wordMax q)
    (same : ctx.second = ctx.first)
    (room : ∀ b, prepare ctx.first q = some b → Room ctx b)
    (sent : ∀ bytes, ctx.io (Emit.body ctx.options.json) bytes = .delivered) :
    ∃ b r, prepare ctx.first q = some b ∧
      invoke ctx svc (flagsArg ++ Startup.suffix x) fs fmt = some r ∧
      Command.invoke ctx svc (flagsArg ++ Startup.suffix x) fs fmt = some (.analyzed r) ∧
      analyze ctx x = some (.success r.reply) ∧
      Qualified ctx x q b r ∧ r.reply = computed ctx b := by
  obtain ⟨b,r,prepared,original,decision,reply⟩ :=
    Command.planned_process entry fmt read fits allocated same room sent
  have analyzed : analyze ctx x = some (.success r.reply) :=
    (analyze_exact ctx x).trans decision.called
  have executed : invoke ctx svc (flagsArg ++ Startup.suffix x) fs fmt = some r := by
    rw [invoke_entry entry fmt, run_exact, decision.command]
  exact ⟨b,r,prepared,executed,original,analyzed,(qualified_iff r).mpr decision,reply⟩

end RegexRel.SourceRelation.PinnedProcess
