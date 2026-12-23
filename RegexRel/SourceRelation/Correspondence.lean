module
public import RegexRel.SourceMatch.Fix04.Route

public import RegexRel.SourceRelation.EndToEnd
public import RegexRel.SourceRelation.SourceBridgeSelector
public import RegexRel.SourceRelation.SourceBridgeSearch
public import RegexRel.SourceRelation.ValidationBridge

@[expose] public section
namespace RegexRel.SourceRelation

open RelationModel (Request)
open Canonical (Context Decision Room)
open SourceMatch
open RegexAbsenceCertificate (Prepared prepare)
open RegexScalarCodec (QueryInput)
open MatchRelG3CliEndpoint (Options Format)
open MatchRelG3ConfigFile (Services)
open SourceBridge (Input runWrapper selectedAnalyzer)
open Command (Entry invoke Exit bodyBytes)

def operands (ctx : Context) : Request → Input
  | .empty t => .empty t ctx.first
  | .pair k l r => .binary k l r ctx.first ctx.second

/-- Selector and convenience entry preserve the full result, including
failures, rather than only the verdict projection of successful calls. -/
theorem source_calls (ctx : Context) (x : Request) :
    (∃ text : String, ctx.pin.files.builtin.publicFiles.cli = text.toUTF8 ∧
      PublicPin.Bound SourceMatch.Fix04.runner (Artifact.rows text)) ∧
    SourceBridgeSelector.run SourceMatch.Fix04.runner ctx.pin.mir ctx.route ctx.cfg ctx.clock
      (operands ctx x) = Canonical.analyze ctx x ∧
    runWrapper ctx.pin.mir ctx.cfg ctx.clock (operands ctx x) = Canonical.analyze ctx x := by
  obtain ⟨bytes,selection⟩ := SourceBridgeSelector.pinned_selector ctx.pin.loaded
    ctx.pin.mir ctx.cfg ctx.clock (operands ctx x)
  have wrapper : runWrapper ctx.pin.mir ctx.cfg ctx.clock (operands ctx x) = Canonical.analyze ctx x := by
    rw [SourceBridge.wrapper_selected_equiv, ← ctx.accepted.1]
    cases x <;> rfl
  exact ⟨bytes,by rw [ctx.accepted.1,selection,wrapper],wrapper⟩

/-- A qualified result for the reviewed translation. The checked selector,
wrapper, positional dispatch, original languages, exact witness direction,
result bytes and exit policy agree on this particular command. The compiler,
remaining Rust operations and native service contracts are external. -/
structure Qualified (ctx : Context) (x : Request) (q : QueryInput) (b : Prepared)
    (r : Publication.Result) : Prop extends Decision ctx x q b r where
  selector : SourceBridgeSelector.run SourceMatch.Fix04.runner ctx.pin.mir ctx.route ctx.cfg ctx.clock
    (operands ctx x) = some (.success r.reply)
  wrapper : runWrapper ctx.pin.mir ctx.cfg ctx.clock (operands ctx x) = some (.success r.reply)
  compare : SourceBridgeSearch.decode ctx.pin.mir = some SourceBridgeSearch.canonical

variable {ctx : Context} {x : Request} {q : QueryInput} {b : Prepared}
  {svc : Startup.Services} {fs : Services I S} {flagsArg : List String} {o : Options}

theorem qualified_iff (r : Publication.Result) :
    Qualified ctx x q b r ↔ Decision ctx x q b r := by
  obtain ⟨_,select,wrap⟩ := source_calls ctx x
  exact ⟨fun h => h.toDecision, fun h => ⟨h,select.trans h.called,wrap.trans h.called,
    SourceBridgeSearch.decode_checked ctx.pin.checked⟩⟩

theorem canonical_process_source_complete (entry : Entry ctx svc flagsArg fs o x) (fmt : Format I S)
    (same : ctx.second = ctx.first) (read : RelationModel.parse ctx.cfg.policy x = .ok q)
    (built : prepare ctx.first q = some b) (room : Room ctx b)
    (sent : ctx.io (Emit.body ctx.options.json) (bodyBytes ctx x b) = .delivered) :
    ∃ r, invoke ctx svc (flagsArg ++ Startup.suffix x) fs fmt = some (.analyzed r) ∧
      Qualified ctx x q b r := by
  obtain ⟨r,ran,d⟩ := Command.canonical_process_complete entry fmt same read built room sent
  exact ⟨r,ran,(qualified_iff r).mpr d⟩

theorem canonical_process_source_iff (entry : Entry ctx svc flagsArg fs o x) (fmt : Format I S)
    (same : ctx.second = ctx.first) (read : RelationModel.parse ctx.cfg.policy x = .ok q)
    (built : prepare ctx.first q = some b) (room : Room ctx b)
    (sent : ctx.io (Emit.body ctx.options.json) (bodyBytes ctx x b) = .delivered)
    (r : Publication.Result) :
    invoke ctx svc (flagsArg ++ Startup.suffix x) fs fmt = some (.analyzed r) ↔
      Qualified ctx x q b r :=
  (Command.canonical_process_iff entry fmt same read built room sent r).trans (qualified_iff r).symm

end RegexRel.SourceRelation
