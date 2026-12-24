module

public import RegexRel.SourceRelation.Checked.RelationPreparation
public import RegexRel.SourceRelation.Checked.RelationClock

/-! Both receivers share a graph construction and search procedure.
No precomputed trees, graphs, poll sites or checked counter bounds are
arguments to the entry point. -/
@[expose] public section
namespace RegexRel.SourceRelation.Checked.Relation42

open SourceMatch SourceMatch.Trust
open BuilderDispatch (Memory)
open MatchRelG3RawNfa (NativeConfig)
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open RustNfaBackend (BackendReport project)
open RelationModel (Request)

set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

variable {pin : Canonical.Capture} {m : Memory} {cfg : NativeConfig} {x : Request}

def run (c : Certificate pin) (m : Memory) (caller : Caller) (cfg : NativeConfig)
    (x : Request) (t : Time) : Option Outcome := do
  let s ← TextEntry.select c.command.preparation.selection canonical cfg caller.viaCLI x
  match ← prepare c m cfg s.request t.buildMillis with
  | .error issue => reject c caller s issue
  | .ok work =>
    let seen ← t.schedule work.built work.worker.cap.toNat work.worker.deadline.toNat
    handoff c caller s cfg work.worker work.built seen

/-- The report is linked to one specific execution. Its decision uses the
original untagged clock, including for the ideal no-limit comparison. -/
structure Decision (c : Certificate pin) (cfg : NativeConfig) (x : Request)
    (t : Time) (ready : Guarded.Ready) (b : Prepared) (seen : Observed.Run b)
    (reply : BackendReport) : Prop where
  admitted : Guarded.prepare cfg x t.buildMillis = .ok ready
  built : RegexAbsenceCertificate.prepare (Size.arena cfg.cap.toNat) ready.query = some b
  budget : ready.worker.deadline.toNat = cfg.deadline.toNat - t.buildMillis
  scheduled : t.schedule b ready.worker.cap.toNat ready.worker.deadline.toNat = some seen
  samePrefix : seen.timed.trace.frontend = t.frontend
  readings : ∀ i < seen.timed.worker.after.observations, seen.timed.trace.clock i = t.clock i
  executed : AnalysisSearch.observe c.command.trace.pipeline b ready.worker.cap.toNat
    ready.worker.deadline.toNat seen.timed.trace.events = some seen
  certified : AnalysisSearch.Certified c.command.trace.pipeline c.command.witness ByteArray.empty []
    x ready.worker ready.query b seen.timed.trace.events seen reply
  model : reply = RelationModel.evaluate b cfg.cap.toNat (cfg.deadline.toNat - t.buildMillis) t.clock
  meaning : RelationModel.Complete cfg.policy x b cfg.cap.toNat
    (cfg.deadline.toNat - t.buildMillis) t.clock reply

theorem decision (c : Certificate pin) (t : Time) {ready : Guarded.Ready} {b : Prepared}
    (admitted : Guarded.prepare cfg x t.buildMillis = .ok ready)
    (built : RegexAbsenceCertificate.prepare (Size.arena cfg.cap.toNat) ready.query = some b)
    (safe : Resource.prepareCheck ready.worker.cap.toNat b = true)
    (positive : 0 < cfg.cap.toNat) (clock : t.valid = true) :
    ∃ seen : Observed.Run b, ∃ reply : BackendReport,
      Decision c cfg x t ready b seen reply ∧
      ∀ caller, handoff c caller (TextEntry.expected caller.viaCLI x) cfg ready.worker b seen =
        some (.report reply (ReportReturn.measuredFields x cfg.settings b reply seen.timed.trace.phases)) := by
  obtain ⟨source,_,remaining⟩ := Guarded.prepare_ok admitted
  obtain ⟨_,deadline,cap,policy,_⟩ := Guarded.remaining_some remaining
  have parsed := Guarded.read_model source
  have workerParsed : RelationModel.parse ready.worker.policy x = .ok ready.query := by
    rwa [policy]
  have pos : 0 < ready.worker.cap.toNat := cap.symm ▸ positive
  obtain ⟨seen,scheduled,ran,front,_,_,reads,worker,_⟩ :=
    Time.schedule_complete c.command.trace.pipeline t b _ _ pos safe clock
  let reply := project b.profile seen.timed.worker
  have cert := AnalysisSearch.certified c.command.trace.pipeline c.command.witness ByteArray.empty []
    x ready.worker (Size.arena cfg.cap.toNat) pos safe workerParsed built ran
  rw [cap,deadline] at worker
  have model : reply = RelationModel.evaluate b cfg.cap.toNat (cfg.deadline.toNat - t.buildMillis)
      t.clock := by simp [RelationModel.evaluate,worker,reply]
  have released : RelationModel.release cfg.policy (Size.arena cfg.cap.toNat) x cfg.cap.toNat
      (cfg.deadline.toNat - t.buildMillis) t.clock = .ok reply :=
    RelationModel.release_ok_iff.mpr ⟨ready.query,b,parsed,built,model.symm⟩
  have wide : 1 ≤ cfg.policy.wordMax := by
    change 1 ≤ (2^64 - 1 : Nat)
    decide
  have repeatFits : cfg.policy.maxRepeat ≤ cfg.policy.wordMax := by
    have bound := cfg.repeatLimit.toNat_lt
    change cfg.repeatLimit.toNat ≤ 2^64 - 1
    omega
  obtain ⟨q,g,read,prep,meaning⟩ := RelationModel.release_complete wide repeatFits released
  cases Except.ok.inj (read.symm.trans parsed)
  cases Option.some.inj (prep.symm.trans built)
  exact ⟨seen,reply,⟨admitted,built,deadline,scheduled,front,reads,ran,cert,model,meaning⟩,
    handoff_exact c cfg ready.worker x pos safe ran⟩

end RegexRel.SourceRelation.Checked.Relation42
