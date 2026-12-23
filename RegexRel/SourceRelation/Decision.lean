module
public import RegexRel.SourceMatch.Fix04.Route

public import RegexRel.SourceRelation.Canonical
public import RegexRel.SourceRelation.AnalysisModel
public import RegexRel.RelationModel.Certificates

@[expose] public section
namespace RegexRel.SourceRelation.Canonical

open RelationModel (Request evaluate)
open SourceMatch
open RegexAbsenceCertificate (Prepared prepare)
open RegexScalarCodec (QueryInput)
open RustSearchWitness (decode)
open RustSearchFound (RelationTag)
open RegexWitnessCertificate (TagMeaning)
open SourceRelation.Publication (Result process code status)

variable {ctx : Context} {x : Request} {q : QueryInput} {b : Prepared}

def Room (ctx : Context) (b : Prepared) : Prop :=
  ctx.cfg.cap.toNat * RustSearchResources.fanout b.query ≤ MatchRelG3CliEndpoint.wordMax

theorem prepared_execution (same : ctx.second = ctx.first)
    (read : RelationModel.parse ctx.cfg.policy x = .ok q)
    (built : prepare ctx.first q = some b) (room : Room ctx b) :
    preflight ctx x = some b ∧
    analyze ctx x = some (.success (evaluate b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock)) := by
  cases x with
  | empty text =>
    obtain ⟨tree,parsed,compiled⟩ := model_prepare_empty (cfg := ctx.cfg) read built
    exact ⟨by simpa [preflight,parsed,Except.toOption] using compiled,
      analyzeEmpty_evaluate ctx.pin.checked ctx.accepted read built ctx.clock room⟩
  | pair k left right =>
    obtain ⟨trees,parsed,compiled⟩ := model_prepare_binary (cfg := ctx.cfg) read built
    simp only [preflight,analyze,same]
    exact ⟨by simpa [parsed,Except.toOption] using compiled,
      analyzeBinary_evaluate ctx.pin.checked ctx.accepted read built ctx.clock room⟩

/-- The same trace for successful and failed writes. The relation branch
executes on the actual gated translation, with both MIR files admitted. -/
theorem trace_agreement (same : ctx.second = ctx.first)
    (read : RelationModel.parse ctx.cfg.policy x = .ok q)
    (built : prepare ctx.first q = some b) (room : Room ctx b) :
    ∃ r, run ctx (Dispatch.tokens x) = some r ∧
      process ctx.cfg.policy ctx.first (Dispatch.tokens x) ctx.cfg.cap.toNat
        ctx.cfg.deadline.toNat ctx.clock ctx.options ctx.io = some r ∧
      analyze ctx x = some (.success r.reply) ∧ r.request = x ∧ r.built = b := by
  obtain ⟨pre,ran⟩ := prepared_execution same read built room
  let out := evaluate b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock
  refine ⟨⟨x,b,out, Emit.play ctx.io (Publication.script ctx.options out (output ctx x b out))⟩,
    ?_,?_,ran,rfl,rfl⟩
  · simp [run,Dispatch.read_tokens,Dispatch.checked,ran,pre,out]
  · simp [process,Dispatch.read_tokens,read,Except.toOption,built,output,out]

structure Decision (ctx : Context) (x : Request) (q : QueryInput) (b : Prepared) (r : Result) : Prop where
  command : run ctx (Dispatch.tokens x) = some r
  original : r.request = x ∧ r.built = b
  selected : ctx.route = canonical ∧ ctx.cfg.alphabet = .ascii
  called : analyze ctx x = some (.success r.reply)
  correct : RelationModel.Complete ctx.cfg.policy x b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock r.reply
  certificate : ∀ (word : List Scalar) (tag : RelationTag),
    (r.reply.witness.map decode = some word ∧ r.reply.relation = some tag) ↔
      Within ctx b ∧ word ∈ Request.target ctx.cfg.policy x ∧
      (∀ other ∈ Request.target ctx.cfg.policy x, RustSearchOrder.Shortlex word other) ∧
      TagMeaning q word tag
  delivered : Emit.observe r.trace =
    some ⟨code ctx.options r.reply,output ctx x b r.reply,ByteArray.empty⟩
  exit : code ctx.options r.reply ≠ 0 ↔ MatchCLI.fails ctx.options.ci.rule (status r.reply.verdict) = true
  captured : (∃ text : String, ctx.pin.files.builtin.publicFiles.cli = text.toUTF8 ∧
      PublicPin.Bound SourceMatch.Fix04.runner (Artifact.rows text)) ∧
    (∀ pc ops term, (pc,ops,term) ∈ Dispatch.expected x →
      SourceMatch.Fix04.runner.blocks[pc]? = some ⟨ops,term⟩)

/-- Ordinary post-configuration CLI. The theorem quantifies over the
delivery of the one computed body only. Prior parsing and preparation
are sufficient to obtain a source-model execution, not assumed conclusions
about search, witness, reply, or exit. -/
theorem relation_process_complete (same : ctx.second = ctx.first)
    (wide : 1 ≤ ctx.cfg.policy.wordMax) (bounded : ctx.cfg.policy.maxRepeat ≤ ctx.cfg.policy.wordMax)
    (read : RelationModel.parse ctx.cfg.policy x = .ok q)
    (built : prepare ctx.first q = some b) (room : Room ctx b)
    (sent : ctx.io (Emit.body ctx.options.json)
      (output ctx x b (evaluate b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock)) = .delivered) :
    ∃ r, Decision ctx x q b r := by
  obtain ⟨r,ran,model,analyzed,req,graph⟩ := trace_agreement same read built room
  obtain ⟨_,_,result,_⟩ := Publication.process_exact model
  have delivery := sent
  rw [← graph, ← req] at delivery
  rw [← result] at delivery
  obtain ⟨_,correct,obs,ex⟩ := Publication.publishes wide bounded model delivery
  rw [req,graph] at correct obs
  obtain ⟨_,bound,sites⟩ := Dispatch.pinned_dispatch ctx.pin.loaded (Dispatch.read_tokens x)
  exact ⟨r,ran,⟨req,graph⟩,⟨ctx.accepted.1,ctx.accepted.2.1⟩,analyzed,correct,
    RelationModel.certificate_iff correct built,obs,ex,bound,sites⟩

end RegexRel.SourceRelation.Canonical
