module

public import RegexRel.SourceRelation.Checked.NestedCommand

/-! A forward analysis theorem for raw relation requests. A rejected input
has no clock obligations. For a valid request the arithmetic preflight
and the sites and duration samples of the mathematical search suffice.
Nothing supplies a parser state, worker result, graph, or event log from
the checked interpreter. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.NestedAnalysis

open SourceMatch SourceMatch.Trust
open BuilderDispatch (Memory)
open RelationModel (Request)
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open MatchRelG3RawNfa (NativeConfig)
open RustNfaBackend (BackendReport)
open RelationEvidence (inputFor)
open NestedCommand (prepare analysis)
open CommandSchedule (Matches)

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

variable {pin : Canonical.Capture} {pg : CommandTrace.Program pin} {m : Memory}

/-- Reconstruct the timed execution with an arbitrary unread event tail.
Termination and the row producer follow from the arithmetic check, even
when the clock service stops the search at its first poll. -/
theorem measured (program : CommandTrace.Program pin) (cfg : NativeConfig)
    (b : Prepared) (t : Clock.Trace) (tail : List Clock.Event)
    (positive : 0 < cfg.cap.toNat) (safe : Resource.prepareCheck cfg.cap.toNat b = true)
    (valid : t.valid = true) (shape : Matches b cfg.cap.toNat cfg.deadline.toNat t) :
    ∃ seen, AnalysisSearch.observe program.pipeline b cfg.cap.toNat cfg.deadline.toNat
        (t.events ++ tail) = some seen ∧ seen.timed.trace = t ∧ seen.timed.remaining = tail := by
  have room := Resource.preflight_implies_transition_room cfg.cap.toNat b safe
  have refines := worker_refines program.pipeline.base.worker b.query
  obtain ⟨worker,_,ran,_⟩ := Worker.terminates refines b.profile cfg.cap.toNat
    cfg.deadline.toNat MatchRelG3CliEndpoint.wordMax t.clock positive room
  have model := (Worker.typed_exact refines b.profile _ _ _ positive).symm.trans ran
  obtain ⟨rows,generated,checked⟩ := RelationEvidence.emit_complete
    (i := inputFor b cfg.cap.toNat cfg.deadline.toNat t.clock) positive model
  obtain ⟨count,branch,sites⟩ := shape worker rows model generated
  have timed := Clock.phase_trace_agrees t tail
    (execute program.pipeline.base.image b.profile cfg.cap.toNat cfg.deadline.toNat)
    worker ran count branch valid
  refine ⟨⟨⟨worker,t,tail⟩,rows⟩,?_,rfl,rfl⟩
  rw [AnalysisSearch.observe_exact _ _ _ _ _ safe]
  simp only [Observed.inspect,timed,Bind.bind,Option.bind_some,generated,sites,↓reduceIte,checked]
  rfl

/-- Only the successful source branch needs graph resources or a legal
clock service. Quantification is over the specification's deterministic
tree and graph. The checked caller computes both of them from the text. -/
def Services (ctx : Canonical.Context) (x : Request) (t : Clock.Trace) : Prop :=
  ∀ q, TextPreparation.readSource ctx.cfg x = .ok q →
    Resource.preflight ctx.cfg.cap.toNat ctx.first q = true ∧ t.valid = true ∧
    ∀ b, RegexAbsenceCertificate.prepare ctx.first q = some b →
      Matches b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat t

/-- Both exits have the very same witness, direction, validation,
metadata, worker and measured phases. The result also fixes the first
stop and the untouched tail. -/
structure Returned (im : NestedCommand.Image pin) (m : Memory) (p : TextPreparation.Image pg)
    (bytes : ByteWitness.Image pin.mir pg.cli) (ctx : Canonical.Context) (x : Request)
    (header : ByteArray) (args : List String) (t : Clock.Trace) (tail : List Clock.Event)
    (q : QueryInput) (b : Prepared) (seen : Observed.Run b) (reply : BackendReport) : Prop where
  graph : RegexAbsenceCertificate.prepare ctx.first q = some b
  preparation : ∀ caller, prepare im m p ctx.route ctx.cfg ctx.first caller x =
    some (.ok ⟨TextEntry.expected caller x,q,b⟩)
  clock : seen.timed.trace = t ∧ seen.timed.remaining = tail
  certified : AnalysisSearch.Certified pg.pipeline bytes header args x ctx.cfg q b
    (t.events ++ tail) seen reply
  meaning : RelationModel.Complete ctx.cfg.policy x b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat t.clock reply
  direct : analysis im m p bytes ctx.route ctx.cfg ctx.first false header args x (t.events ++ tail) =
    some (.returned ⟨TextEntry.expected false x,q,b⟩ seen
      (.direct (.ok (reply,ReportReturn.measuredFields x ctx.cfg.settings b reply t.phases))))
  cli : analysis im m p bytes ctx.route ctx.cfg ctx.first true header args x (t.events ++ tail) =
    some (.returned ⟨TextEntry.expected true x,q,b⟩ seen
      (.publish reply (ReportReturn.measuredFields x ctx.cfg.settings b reply t.phases) 99))

/-- One proof covers Empty, Includes, Overlap and Equivalent. In particular
the malformed and unsupported cases have no search premise. -/
theorem full_return (im : NestedCommand.Image pin) (valid : m.Valid)
    (p : TextPreparation.Image pg) (bytes : ByteWitness.Image pin.mir pg.cli)
    (ctx : Canonical.Context) (x : Request) (header : ByteArray) (args : List String)
    (t : Clock.Trace) (tail : List Clock.Event) (width : Observed.InRange x)
    (pinned : ctx.pin = pin) (service : Services ctx x t) :
    match TextPreparation.readSource ctx.cfg x with
    | .error error => ∀ caller, analysis im m p bytes ctx.route ctx.cfg ctx.first caller header args x
        (t.events ++ tail) = some (.frontend error)
    | .ok q => ∃ b seen reply, Returned im m p bytes ctx x header args t tail q b seen reply := by
  cases parsed : TextPreparation.readSource ctx.cfg x with
  | error error =>
    intro caller
    rw [NestedCommand.analysis_exact im valid]
    exact CanonicalAnalysis.frontend_return p bytes ctx caller header args x _ width pinned parsed
  | ok q =>
    obtain ⟨room,clock,shape⟩ := service q parsed
    obtain ⟨b,built,safe⟩ := (Resource.preflight_iff _ _ _).mp room
    have prepared (caller : Bool) : TextPreparation.run p ctx.route ctx.cfg ctx.first caller x =
        some (.ok ⟨TextEntry.expected caller x,q,b⟩) := by
      rw [TextPreparation.run_exact p ctx caller x width pinned,parsed]
      simp [built,safe,guard]
    obtain ⟨seen,observed,same,unread⟩ := measured pg ctx.cfg b t tail ctx.accepted.2.2 safe
      clock (shape b built)
    have reached : CanonicalAnalysis.start p ctx.route ctx.cfg ctx.first false x (t.events ++ tail) =
        some (.searched ⟨TextEntry.expected false x,q,b⟩ seen) := by
      simp only [CanonicalAnalysis.start,prepared,Bind.bind,Option.bind_some,observed,pure]
    obtain ⟨reply,result⟩ := CanonicalAnalysis.canonical_analysis_complete p bytes ctx x false header args
      _ width pinned (ready := ⟨TextEntry.expected false x,q,b⟩) (seen := seen) reached
    refine ⟨b,seen,reply,built,?_,⟨same,unread⟩,result.measured,?_,?_,?_⟩
    · intro caller
      rw [NestedCommand.prepare_exact im valid,prepared]
    · simpa only [same] using result.measured.original
    · rw [NestedCommand.analysis_exact im valid]
      simpa only [same] using result.direct
    · rw [NestedCommand.analysis_exact im valid]
      simpa only [same] using result.caller

end RegexRel.SourceRelation.Checked.NestedAnalysis
