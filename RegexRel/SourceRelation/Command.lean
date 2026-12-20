module

public import RegexRel.SourceRelation.Startup
public import RegexRel.SourceRelation.Decision
public import RegexRel.SourceRelation.Diagnostics

@[expose] public section
namespace RegexRel.SourceRelation.Command

open RelationModel (Request evaluate)
open Canonical (Context Decision Room)
open SourceMatch
open RegexAbsenceCertificate (Prepared prepare)
open RegexScalarCodec (QueryInput)
open MatchRelG3CliEndpoint (Options Format defaultSelection defaultRule)
open MatchRelG3ConfigFile (Services)
open Startup (Parsed)

inductive Exit where
  | configuration (result : MatchCLI.Process)
  | diagnostic (result : Diagnostics.Result)
  | analyzed (result : Publication.Result)

/-- Compare the typed options against the observation used downstream.
The rendering durations come from a separate external service. -/
def matchesConfig (ctx : Context) (o : Options) (cfg : MatchRelG3RawNfa.NativeConfig) : Bool :=
  decide (cfg.values = ctx.cfg.values) && !o.printConfig && decide (o.selection = defaultSelection) &&
  decide (cfg.alphabet = .ascii) && decide (ctx.options.json = o.json) &&
  decide (ctx.options.stats = o.stats) &&
  match MatchCLI.configure (o.rule.getD defaultRule) cfg.ciExit.toInt with
  | none => false
  | some c => decide (c.rule = ctx.options.ci.rule) && decide (c.value = ctx.options.ci.value)

theorem same_settings (ctx : Context) (o : Options) (silent : o.printConfig = false)
    (values : Startup.Settings ctx.options o ctx.cfg) : matchesConfig ctx o ctx.cfg = true := by
  obtain ⟨selection,ascii,json,stats,ci⟩ := values
  simp [matchesConfig,silent,selection,ascii,json,stats,ci]

/-- Diagnostic branches and successful publication use the very same input
and translation. A rejected gate, missing graph, or internal error is outside
the represented slice. A stream failure remains in its trace. -/
def route (ctx : Context) (x : Request) : Option Exit :=
  match Canonical.analyze ctx x with
  | some (.frontend _) =>
      (Diagnostics.process ctx.pin.mir ctx.route ctx.cfg ctx.first ctx.second ctx.clock
        (Dispatch.tokens x) ctx.options ctx.io).map Exit.diagnostic
  | some (.success _) => (Canonical.run ctx (Dispatch.tokens x)).map Exit.analyzed
  | _ => none

def invoke (ctx : Context) (svc : Startup.Services) (args : List String) (fs : Services I S)
    (fmt : Format I S) : Option Exit := do
  match ← Startup.start svc args fs fmt with
  | .error p => pure (.configuration p)
  | .ok (fields,cfg,_) =>
    if matchesConfig ctx fields.options cfg then route ctx fields.request else none

variable {ctx : Context} {x : Request} {q : QueryInput} {b : Prepared}
  {svc : Startup.Services} {fs : Services I S} {fmt : Format I S}
  {flagsArg : List String} {o : Options}

structure Entry (ctx : Context) (svc : Startup.Services) (flagsArg : List String)
    (fs : Services I S) (o : Options) (x : Request) : Prop where
  ordinary : Startup.Ordinary svc (flagsArg ++ Startup.suffix x)
  flags : Argv.Syntax.readFlags flagsArg = some o
  silent : o.printConfig = false
  effective : ∃ raw, (Config.load fs o.explicit).result = .ok raw ∧
      ctx.cfg.values = Config.writes o.flags raw ∧ RegexConfig.ValidConfig ctx.cfg.values
  settings : Startup.Settings ctx.options o ctx.cfg

theorem entry_exact (entry : Entry ctx svc flagsArg fs o x) (fmt : Format I S) :
    invoke ctx svc (flagsArg ++ Startup.suffix x) fs fmt = route ctx x := by
  have parsed := Startup.decoded entry.ordinary entry.flags
  have start := (Startup.start_exact (fs := fs) (fmt := fmt) (cfg := ctx.cfg) parsed entry.silent).mpr
    entry.effective
  simp [invoke,start,same_settings ctx o entry.silent entry.settings]

theorem configuration_error (ctx : Context) {args : List String} {e}
    (parsed : Startup.decode svc args = some ⟨o,x⟩)
    (bad : Config.resolved (Startup.configInput o) fs = .error e) (fmt : Format I S) :
    invoke ctx svc args fs fmt = some (.configuration (Config.rejected fmt e)) := by
  simp [invoke, Startup.start_error (fmt := fmt) parsed bad]

theorem first_failure (entry : Entry ctx svc flagsArg fs o x) (fmt : Format I S)
    (checked : Diagnostics.check ctx.pin.mir = true) (failure : FrontendFailure)
    (failed : Diagnostics.FirstFailure ctx.cfg x failure) :
    invoke ctx svc (flagsArg ++ Startup.suffix x) fs fmt =
      some (.diagnostic ⟨x,failure,Emit.play ctx.io (Diagnostics.publication ctx.cfg x ctx.options failure)⟩) := by
  have enabled := (gate_exact ..).mpr ⟨ctx.pin.checked,ctx.accepted⟩
  have h := (Diagnostics.analysis_iff ctx.pin.mir ctx.route ctx.cfg ctx.first ctx.second ctx.clock
    x failure).mpr ⟨enabled,failed⟩
  have called : Canonical.analyze ctx x = some (.frontend failure) := by cases x <;> exact h
  let r : Diagnostics.Result := ⟨x,failure,Emit.play ctx.io (Diagnostics.publication ctx.cfg x ctx.options failure)⟩
  have result : Diagnostics.process ctx.pin.mir ctx.route ctx.cfg ctx.first ctx.second ctx.clock
      (Dispatch.tokens x) ctx.options ctx.io = some r :=
    Diagnostics.process_iff.mpr ⟨checked,enabled,rfl,failed,rfl⟩
  rw [entry_exact entry fmt,route,called]
  simp only [result]
  rfl

theorem decision_path (entry : Entry ctx svc flagsArg fs o x) (fmt : Format I S)
    (same : ctx.second = ctx.first) (read : RelationModel.parse ctx.cfg.policy x = .ok q)
    (built : prepare ctx.first q = some b) (room : Room ctx b) :
    invoke ctx svc (flagsArg ++ Startup.suffix x) fs fmt =
      (Canonical.run ctx (Dispatch.tokens x)).map Exit.analyzed := by
  rw [entry_exact entry fmt,route,(Canonical.prepared_execution same read built room).2]

/-- Conditional ordinary process result with startup, tested dispatch,
gated search, replayed certificate, rendered bytes and CI exit policy.
The same per-graph reserve is provided separately to both constructors. -/
theorem canonical_process_complete (entry : Entry ctx svc flagsArg fs o x) (fmt : Format I S)
    (same : ctx.second = ctx.first) (read : RelationModel.parse ctx.cfg.policy x = .ok q)
    (built : prepare ctx.first q = some b) (room : Room ctx b)
    (sent : ctx.io (Emit.body ctx.options.json)
      (Canonical.output ctx x b (evaluate b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock)) = .delivered) :
    ∃ r, invoke ctx svc (flagsArg ++ Startup.suffix x) fs fmt = some (.analyzed r) ∧
      Decision ctx x q b r := by
  have wide : 1 ≤ ctx.cfg.policy.wordMax := by
    change 1 ≤ MatchRelG3CliEndpoint.wordMax
    decide
  have bounded : ctx.cfg.policy.maxRepeat ≤ ctx.cfg.policy.wordMax :=
    MatchRelG3CliEndpoint.unsigned_bound ctx.cfg.repeatLimit
  obtain ⟨r,h⟩ := Canonical.relation_process_complete same wide bounded read built room sent
  refine ⟨r,?_,h⟩
  rw [decision_path entry fmt same read built room,h.command]
  rfl

theorem canonical_process_iff (entry : Entry ctx svc flagsArg fs o x) (fmt : Format I S)
    (same : ctx.second = ctx.first) (read : RelationModel.parse ctx.cfg.policy x = .ok q)
    (built : prepare ctx.first q = some b) (room : Room ctx b)
    (sent : ctx.io (Emit.body ctx.options.json)
      (Canonical.output ctx x b (evaluate b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock)) = .delivered)
    (r : Publication.Result) :
    invoke ctx svc (flagsArg ++ Startup.suffix x) fs fmt = some (.analyzed r) ↔
      Decision ctx x q b r := by
  constructor
  · intro emitted
    obtain ⟨actual,ran,meaning⟩ := canonical_process_complete entry fmt same read built room sent
    have eq := Exit.analyzed.inj (Option.some.inj (ran.symm.trans emitted))
    exact eq ▸ meaning
  · intro h
    rw [decision_path entry fmt same read built room,h.command]
    rfl

end RegexRel.SourceRelation.Command
