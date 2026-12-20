module

public import RegexRel.SourceRelation.Command
public import RegexRel.RelationModel.Admission

@[expose] public section
namespace RegexRel.SourceRelation.Command

open RelationModel (Request evaluate)
open RelationModel.Admission (allocation planned_iff parsed_admissible)
open Canonical (Context Decision Room output)
open SourceMatch
open RegexAbsenceCertificate (Prepared prepare)
open RegexScalarCodec (QueryInput)
open MatchRelG3CliEndpoint (Options Format)
open MatchRelG3ConfigFile (Services)
open RustNfaCompile (stateCost)

variable {ctx : Context} {x : Request} {q : QueryInput} {b : Prepared}
  {svc : Startup.Services} {fs : Services I S} {flagsArg : List String} {o : Options}

def computed (ctx : Context) (b : Prepared) :=
  evaluate b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock

def bodyBytes (ctx : Context) (x : Request) (b : Prepared) :=
  output ctx x b (computed ctx b)

def recorded (ctx : Context) (x : Request) (b : Prepared) : Publication.Result :=
  ⟨x,b,computed ctx b,Emit.play ctx.io
    (Publication.script ctx.options (computed ctx b) (bodyBytes ctx x b))⟩

theorem invoke_exact (entry : Entry ctx svc flagsArg fs o x) (fmt : Format I S)
    (same : ctx.second = ctx.first) (read : RelationModel.parse ctx.cfg.policy x = .ok q)
    (built : prepare ctx.first q = some b) (room : Room ctx b) :
    invoke ctx svc (flagsArg ++ Startup.suffix x) fs fmt = some (.analyzed (recorded ctx x b)) := by
  obtain ⟨pre,ran⟩ := Canonical.prepared_execution same read built room
  rw [decision_path entry fmt same read built room]
  simp [Canonical.run,Dispatch.read_tokens,Dispatch.checked,ran,pre,recorded,computed,bodyBytes]

theorem short_write (entry : Entry ctx svc flagsArg fs o x) (fmt : Format I S)
    (same : ctx.second = ctx.first) (read : RelationModel.parse ctx.cfg.policy x = .ok q)
    (built : prepare ctx.first q = some b) (room : Room ctx b)
    {n : Nat} (short : ctx.io (Emit.body ctx.options.json) (bodyBytes ctx x b) = .short n)
    (smaller : n < (bodyBytes ctx x b).size) :
    ∃ r, invoke ctx svc (flagsArg ++ Startup.suffix x) fs fmt = some (.analyzed r) ∧
      r.reply = computed ctx b ∧
      Emit.observe r.trace = some ⟨Publication.code ctx.options r.reply,
        (bodyBytes ctx x b).extract 0 n, ByteArray.empty⟩ ∧
      ¬ Decision ctx x q b r := by
  obtain ⟨obs,neq⟩ := Publication.short (out := computed ctx b) short smaller
  refine ⟨recorded ctx x b,invoke_exact entry fmt same read built room,rfl,obs,?_⟩
  intro good
  have eq := Option.some.inj (obs.symm.trans good.delivered)
  exact neq (congrArg MatchCLI.Process.out eq)

theorem aborted_write (entry : Entry ctx svc flagsArg fs o x) (fmt : Format I S)
    (same : ctx.second = ctx.first) (read : RelationModel.parse ctx.cfg.policy x = .ok q)
    (built : prepare ctx.first q = some b) (room : Room ctx b)
    {f : Emit.Fault} {n : Nat}
    (bad : ctx.io (Emit.body ctx.options.json) (bodyBytes ctx x b) = .abort f n) :
    ∃ r, invoke ctx svc (flagsArg ++ Startup.suffix x) fs fmt = some (.analyzed r) ∧
      r.trace.stop = .abort f ∧ Emit.observe r.trace = none ∧
      Emit.stream .stdout r.trace.events = (bodyBytes ctx x b).extract 0 n ∧
      ¬ Decision ctx x q b r := by
  obtain ⟨stop,missing,bytes,_⟩ := Publication.aborted (out := computed ctx b) bad
  refine ⟨recorded ctx x b,invoke_exact entry fmt same read built room,stop,missing,bytes,?_⟩
  intro good
  have impossible := missing.symm.trans good.delivered
  contradiction

/-- Plan the graph slots from the text, then prove the real checked
translation can run. The machine counter guard is evaluated on that plan.
The verdict may be UNKNOWN when the independent prefix does not fit. -/
theorem planned_process (entry : Entry ctx svc flagsArg fs o x) (fmt : Format I S)
    (read : RelationModel.parse ctx.cfg.policy x = .ok q)
    (fits : ∀ a ∈ q.operands, stateCost ctx.cfg.policy.wordMax a.ast ≤ ctx.cfg.policy.wordMax)
    (allocated : ctx.first = allocation ctx.cfg.policy.wordMax q)
    (same : ctx.second = ctx.first)
    (room : ∀ b, prepare ctx.first q = some b → Room ctx b)
    (sent : ∀ bytes, ctx.io (Emit.body ctx.options.json) bytes = .delivered) :
    ∃ b r, prepare ctx.first q = some b ∧
      invoke ctx svc (flagsArg ++ Startup.suffix x) fs fmt = some (.analyzed r) ∧
      Decision ctx x q b r ∧ r.reply = computed ctx b := by
  have wide : 1 ≤ ctx.cfg.policy.wordMax := by
    change 1 ≤ MatchRelG3CliEndpoint.wordMax
    decide
  have bounded : ctx.cfg.policy.maxRepeat ≤ ctx.cfg.policy.wordMax :=
    MatchRelG3CliEndpoint.unsigned_bound ctx.cfg.repeatLimit
  have graphs : ∃ b, prepare ctx.first q = some b := by
    rw [allocated]
    exact (planned_iff _ q).mpr (fun a mem => ⟨parsed_admissible wide bounded read a mem,fits a mem⟩)
  obtain ⟨b,built⟩ := graphs
  have called := invoke_exact entry fmt same read built (room b built)
  exact ⟨b,recorded ctx x b,built,called,
    (canonical_process_iff entry fmt same read built (room b built) (sent _) _).mp called,rfl⟩

end RegexRel.SourceRelation.Command
