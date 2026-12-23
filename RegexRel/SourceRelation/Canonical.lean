module
public import RegexRel.SourceMatch.Fix04.Route

public import RegexRel.SourceRelation.Publication
public import RegexRel.SourceRelation.AnalysisCorrect

@[expose] public section

/-! Ordinary ASCII forward Automata after effective configuration and Clap.
The reviewed analysis translation is gated by the CLI and library captures.
The native interpretation of the captured instructions is still a contract. -/
namespace RegexRel.SourceRelation.Canonical

open RelationModel (Request Fit)
open SourceMatch
open SourceRelation.Publication (Options frame code script)
open RegexAbsenceCertificate (Prepared)
open RustNfaBackend (BackendReport SoundReport)
open RustNfaArena (Resources)
open RustSearchExpand (ObservationSupply)
open MatchRelG3RawNfa (NativeConfig)
open RustParserRecursive (Parsed)

structure Capture where
  files : ProcessPin.Files
  mir : String
  lookup : MatchRelA1MirDecode.Lookup
  loaded : SourceMatch.Fix04.ProcessPin.load files = some lookup
  same : files.builtin.publicFiles.nfa.mir = mir.toUTF8
  checked : Pin.check mir = true

structure Context where
  pin : Capture
  route : Route
  cfg : NativeConfig
  accepted : route.admitted cfg
  first : Resources
  second : Resources
  clock : ObservationSupply
  options : Options
  io : Emit.Service

def analyze (ctx : Context) : Request → Option AnalysisReturn
  | .empty t => analyzeEmpty ctx.pin.mir ctx.route ctx.cfg t ctx.first ctx.clock
  | .pair k l r => analyzeBinary ctx.pin.mir ctx.route ctx.cfg k l r ctx.first ctx.second ctx.clock

def preflight (ctx : Context) : Request → Option Prepared
  | .empty t => (Parse.run ctx.cfg t).toOption.bind (buildOne ctx.first)
  | .pair k l r => (parsePair ctx.cfg l r).toOption.bind (buildPair k ctx.first ctx.second)

def output (ctx : Context) (x : Request) (b : Prepared) (out : BackendReport) : ByteArray :=
  frame ctx.cfg.policy ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.options x b out

/-- The preflight recomputes metadata only. The report is the actual return
of the reviewed gated analysis, including validation and replayed direction. -/
def run (ctx : Context) (args : List String) : Option Publication.Result := do
  let x ← Dispatch.read args
  if !Dispatch.certify SourceMatch.Fix04.runner x then none else
    let .success reply ← analyze ctx x | none
    let b ← preflight ctx x
    pure ⟨x,b,reply, Emit.play ctx.io (script ctx.options reply (output ctx x b reply))⟩

def Within (ctx : Context) (b : Prepared) : Prop :=
  Fit b.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock

def Admitted (ctx : Context) (x : Request) : Prop :=
  ctx.first.wordMax = MatchRelG3CliEndpoint.wordMax ∧
  match x with
  | .empty t => ∃ a, Parse.run ctx.cfg t = .ok a ∧ Build.Space ctx.first a
  | .pair _ l r => ctx.second.wordMax = MatchRelG3CliEndpoint.wordMax ∧
      ∃ a b bytes, parsePair ctx.cfg l r = .ok (a,b) ∧ PairReserve ctx.first ctx.second a b bytes

def Width (ctx : Context) (x : Request) : Prop :=
  ∀ b, preflight ctx x = some b →
    ctx.cfg.cap.toNat * RustSearchResources.fanout b.query ≤ MatchRelG3CliEndpoint.wordMax

theorem analyzed (ctx : Context) (x : Request) (ready : Admitted ctx x) (room : Width ctx x) :
    ∃ b out, preflight ctx x = some b ∧ analyze ctx x = some (.success out) ∧
      (out.status = .decided ↔ Within ctx b) ∧
      SoundReport (Request.target ctx.cfg.policy x) x.onWitness out := by
  obtain ⟨first,ready⟩ := ready
  cases x with
  | empty t =>
    obtain ⟨a,ok,fits⟩ := ready
    have eq : preflight ctx (.empty t) = buildOne ctx.first a := by simp [preflight, ok, Except.toOption]
    rw [eq]
    exact canonical_empty_analysis_iff ctx.pin.mir ctx.cfg ctx.route ctx.pin.checked
      ctx.accepted t a ctx.first first ok fits ctx.clock (fun b h => room b (eq.trans h))
  | pair k l r =>
    obtain ⟨second,a,b,n,ok,fits⟩ := ready
    have eq : preflight ctx (.pair k l r) = buildPair k ctx.first ctx.second (a,b) := by
      simp [preflight, ok, Except.toOption]
    rw [eq]
    obtain ⟨built,out,compiled,ran,status,valid⟩ := canonical_binary_analysis_iff ctx.pin.mir
      ctx.cfg ctx.route ctx.pin.checked ctx.accepted k l r a b ctx.first ctx.second n first
      second ok fits ctx.clock (fun b h => room b (eq.trans h))
    refine ⟨built,out,compiled,ran,status,?_⟩
    cases k <;> exact valid

theorem linked (ctx : Context) (x : Request) (ready : Admitted ctx x) (room : Width ctx x) :
    ∃ r, run ctx (Dispatch.tokens x) = some r ∧ r.request = x ∧
      analyze ctx x = some (.success r.reply) ∧
      (r.reply.status = .decided ↔ Within ctx r.built) ∧
      SoundReport (Request.target ctx.cfg.policy x) x.onWitness r.reply ∧
      r.trace = Emit.play ctx.io (script ctx.options r.reply (output ctx x r.built r.reply)) := by
  obtain ⟨b,out,built,ran,done,valid⟩ := analyzed ctx x ready room
  refine ⟨⟨x,b,out,Emit.play ctx.io (script ctx.options out (output ctx x b out))⟩,
    ?_,rfl,ran,done,valid,rfl⟩
  simp [run, Dispatch.read_tokens, Dispatch.checked, ran, built]

theorem published (ctx : Context) (x : Request) (ready : Admitted ctx x) (room : Width ctx x)
    (sent : ∀ bytes, ctx.io (Emit.body ctx.options.json) bytes = .delivered) :
    ∃ r, run ctx (Dispatch.tokens x) = some r ∧
      analyze ctx x = some (.success r.reply) ∧
      (r.reply.status = .decided ↔ Within ctx r.built) ∧
      SoundReport (Request.target ctx.cfg.policy x) x.onWitness r.reply ∧
      Emit.observe r.trace = some ⟨code ctx.options r.reply,output ctx x r.built r.reply,.empty⟩ ∧
      (∃ text : String, ctx.pin.files.builtin.publicFiles.cli = text.toUTF8 ∧
        PublicPin.Bound SourceMatch.Fix04.runner (Artifact.rows text)) ∧
      (∀ pc ops term, (pc,ops,term) ∈ Dispatch.expected x →
        SourceMatch.Fix04.runner.blocks[pc]? = some ⟨ops,term⟩) := by
  obtain ⟨r,ran,_,call,fit,ok,tr⟩ := linked ctx x ready room
  obtain ⟨_,binding,rows⟩ := Dispatch.pinned_dispatch ctx.pin.loaded (Dispatch.read_tokens x)
  refine ⟨r,ran,call,fit,ok,?_,binding,rows⟩
  rw [tr]
  exact Publication.delivered (sent _)

end RegexRel.SourceRelation.Canonical
