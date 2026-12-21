module

public import RegexRel.SourceRelation.Checked.VerifiedRoute
public import RegexRel.SourceRelation.Checked.WitnessBytes

/-! An accepted paired receipt identifies one report returned by both callers.
The witnesses and classifications below concern the original strings, with
the same graphs, budget and clock as that report. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.ReportLanguages

open SourceMatch RelationEvidence
open RegexSourceLanguage (Policy)
open RegexAbsenceCertificate (Prepared)
open RelationModel (Request Fit Complete)
open Decisions (Session Claim Meaning Least Direction classify)
open RustSearchFound (RelationTag)
open RustSearchExpand (ObservationSupply)
open RustSearchWitness (encode)
open RustNfaBackend (BackendReport project)
open HeaderRoute (Launch)
open BudgetedHeaders (Limit)
open MeteredRoute (Price)
open MatchRelG3CliEndpoint (Format)

set_option maxHeartbeats 500000
set_option maxRecDepth 16000

structure Findings (policy : Policy) (request : Request) (graph : Prepared)
    (cap deadline : Nat) (clock : ObservationSupply) (reply : BackendReport)
    (detail : ReceiptDetail.Detail) : Prop where
  verdict : Complete policy request graph cap deadline clock reply
  witness : ∀ word tag, (reply.witness = some (encode word) ∧ reply.relation = some tag) ↔
    Fit graph.profile cap deadline clock ∧ Least (request.target policy) word ∧
      Direction policy request word tag
  decision : ∀ claim, classify detail.phase = some claim ↔
    Fit graph.profile cap deadline clock ∧ Meaning policy request claim
  counts : detail.nodes = reply.nodes ∧ detail.generated = reply.transitions
  decided : reply.status = .decided ↔ Fit graph.profile cap deadline clock
  timeout : reply.status = .timeout ↔ ReceiptDetail.late detail.phase = true
  refusal : reply.status = .stateLimit ↔ ReceiptDetail.full detail.phase = true
  stopWithoutWitness : ReceiptDetail.late detail.phase = true ∨ ReceiptDetail.full detail.phase = true →
    reply.verdict = none ∧ reply.witness = none ∧ reply.relation = none
  firstLate : ReceiptDetail.late detail.phase = true →
    0 < detail.polls ∧ detail.lastMs = some (clock (detail.polls - 1)) ∧
      (∀ i, i + 1 < detail.polls → clock i < deadline) ∧ deadline ≤ clock (detail.polls - 1)
  capacityCut : ReceiptDetail.full detail.phase = true →
    detail.nodes = cap ∧ detail.visited = cap + 1 ∧
      (∀ i, i < detail.polls → clock i < deadline) ∧
      ∃ parent later, detail.phase = .refusal parent later

private theorem witness_text (text : Option String) (word : List Scalar) :
    text = some (encode word) ↔ text.map RustSearchWitness.decode = some word := by
  cases text with
  | none => simp
  | some str =>
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · rintro rfl
      exact (RustSearchWitness.encode_decode_witness word).1
    · intro h
      have restored : encode (RustSearchWitness.decode str) = str := by
        simp [encode, RustSearchWitness.decode, List.map_map, Function.comp_def]
      exact restored.symm.trans (congrArg encode h)

theorem from_session {s : Decisions.Source} {file : ByteArray} (e : Session s file) :
    Findings s.context.policy s.context.request e.graph s.cap s.deadline s.clock
      (project e.graph.profile e.result) (ReceiptDetail.extract e) := by
  refine ⟨e.complete, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ReceiptDetail.first_late e, ?_⟩
  · intro word tag
    rw [witness_text]
    exact (Decisions.found_projection (s.input e.graph) e.result word tag).symm.trans e.found_iff
  · intro claim
    change classify e.phase = some claim ↔ _
    rw [← e.returned]
    exact e.exact
  · cases h : e.result.reason <;> simp [ReceiptDetail.extract, ReceiptDetail.detail, project, h]
  · change (project e.graph.profile e.result).status = .decided ↔ e.fits
    rw [← e.definitive]
    cases h : e.result.reason <;> simp [project, RustSearchResources.Definitive, h]
  · cases h : e.result.reason <;>
      simp [ReceiptDetail.extract, ReceiptDetail.detail, ReceiptDetail.late, terminal, snapshot,
        project, h]
  · cases h : e.result.reason <;>
      simp [ReceiptDetail.extract, ReceiptDetail.detail, ReceiptDetail.full, terminal, snapshot,
        project, h]
  · cases h : e.result.reason <;>
      simp [ReceiptDetail.extract, ReceiptDetail.detail, ReceiptDetail.late, ReceiptDetail.full,
        terminal, snapshot, project, h]
  · intro full
    obtain ⟨nodes, visited, timely, parent, later, phase, _⟩ := ReceiptDetail.pending_key e full
    exact ⟨nodes, visited, timely, parent, later, phase⟩

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}

/-- All fields refer to the same prepared graphs and the reply attached to
the guarded receipt. Both API paths return that reply at the original request. -/
structure Returned (program : VerifiedRoute.Program pg) (limits : Schema.Limits)
    (ans : PairedReceipt.Pair) (l : Launch) (p : Price) (r : Observed.Run p.graphs) : Prop where
  callers : let pk := ReceiptDetail.packet pin (PinTransport.extend limits) l p r
    ∀ viaCLI, DispatchRoute.run (CheckedReceipts.context pin l.route p.input pk) pg.guarded.image
      program.dispatch program.base.original viaCLI l.route.val.fields.request =
      some (.success pk.result.reply)
  findings : let pk := ReceiptDetail.packet pin (PinTransport.extend limits) l p r
    let cfg := l.route.val.cfg
    Findings cfg.policy l.route.val.fields.request p.graphs cfg.cap.toNat cfg.deadline.toNat
      pk.clock.clock pk.result.reply ans.detail
  witnessBytes : let pk := ReceiptDetail.packet pin (PinTransport.extend limits) l p r
    let ctx := CheckedReceipts.context pin l.route p.input pk
    Pipeline.workers pg.guarded.image.pipeline p.graphs.query p.graphs.profile
        ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock = some r.timed.worker ∧
      WitnessBytes.validate program.base.original program.base.path p.graphs
        ctx.cfg.cap.toNat r.timed.worker = some (.ok pk.result.reply)
  cuts : let lim := PinTransport.extend limits
    let pk := ReceiptDetail.packet pin lim l p r
    let s := decisionSource (PinDelta.authority lim) l.route pk p.input
    ∃ e : Session s ans.guardedFile, e.graph = p.graphs ∧ e.phase = ans.detail.phase ∧
      (pk.result.reply.status = .timeout ↔ Outcome.Late e) ∧
      (pk.result.reply.status = .stateLimit ↔ Outcome.Capacity e)

variable {I S σ : Type} [BEq σ] [LawfulBEq σ]
  {target : String} {early : Bool} {a : Limit} {limits : Schema.Limits}
  {svc : Startup.Services} {argv : List String} {fs : MatchRelG3ConfigFile.Services I S}
  {fmt : Format I S} {raw : List ClockSites.Reading} {file : ByteArray}
  {claim : Delivery.Seen} {ans : PairedReceipt.Pair}

/-- A checked receipt yields the verdict equivalences for the original
languages, least witness and direction, and the exact stop evidence.
The accepted session and the two caller runs use one report. -/
theorem accepted (program : VerifiedRoute.Program pg) (digest : KeyRoute.Feed → σ)
    (ok : VerifiedRoute.check program target early a limits svc argv fs fmt raw file claim = some ans) :
    ∃ l p r, VerifiedRoute.Agreement program digest target early a limits svc argv fs fmt raw file
      claim ans l p r ∧ Returned program limits ans l p r := by
  obtain ⟨l,p,r,agreement⟩ := (VerifiedRoute.complete program digest).mp ok
  have retained := agreement
  obtain ⟨_,_,replayed,_,_,_,_,_,_,_,_,_,_,integrated,support,ran⟩ := agreement
  obtain ⟨e,_,graphs,report,detail,_⟩ := support
  refine ⟨l,p,r,retained,ran.2,?_,?_,?_⟩
  · have findings := from_session e
    rw [← report, ← detail, graphs] at findings
    exact findings
  · have price := ((IntegratedRoute.preflight_iff program.base.route).mp integrated.1).2.2
    have ready := BudgetedOutput.ready (MeteredRoute.quote_iff.mp price).1
    have room := (QualifiedProcess.allowed_iff.mp (QualifiedProcess.preflight_iff.mp ready).2).2.1
    have ⟨_,reviewed,_⟩ := PinTransport.forward price replayed
    obtain ⟨_,_,recovered⟩ := Option.bind_eq_some_iff.mp reviewed
    have observed := (RouteEnvelope.recover_sound pg.guarded.image recovered).1
    have actual := (Observed.inspect_exact pg.guarded.image.pipeline.base.worker observed).2.2.2.2.1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,calls,_,_,_⟩ := integrated
    obtain ⟨worker,worked,validated⟩ := WitnessBytes.qualified_report program.base.reconstruction
      program.base.original calls
    let base := RouteEnvelope.env pin l.route
    change Pipeline.workers pg.guarded.image.pipeline p.graphs.query p.graphs.profile
      base.cfg.cap.toNat base.cfg.deadline.toNat r.timed.trace.clock = some worker at worked
    have agrees := Pipeline.workers_agree pg.guarded.image.pipeline p.graphs
      base.cfg.cap.toNat base.cfg.deadline.toNat r.timed.trace.clock room
    have whole := agrees.trans actual
    have sameWorker : worker = r.timed.worker := Option.some.inj (worked.symm.trans whole)
    have sameValidation := congrArg
      (WitnessBytes.validate program.base.original program.base.path p.graphs base.cfg.cap.toNat)
      sameWorker
    exact ⟨whole, sameValidation.symm.trans validated⟩
  · refine ⟨e, graphs, ?_, ?_, ?_⟩
    · exact congrArg ReceiptDetail.Detail.phase detail.symm
    · rw [report]
      exact (from_session e).timeout.trans (ReceiptDetail.expired_iff e)
    · rw [report]
      exact (from_session e).refusal.trans (ReceiptDetail.capacity_iff e)

end RegexRel.SourceRelation.Checked.ReportLanguages
