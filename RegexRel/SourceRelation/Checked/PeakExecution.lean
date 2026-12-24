module

public import RegexRel.SourceRelation.Checked.PeakJournal
public import RegexRel.SourceRelation.Checked.PeakWorker

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Peak

open SourceMatch SourceMatch.Trust
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (wordMax)
open RustParserRecursive (Parsed)
open RustNfaCompile (stateCost edgeCost)
open RustSearchMachine (stateCount)
open RegexAbsenceCertificate (Prepared compileOperand prepare)
open RegexScalarCodec (QueryInput Operand)
open RelationModel (Request)

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

variable {cfg : NativeConfig} {q : QueryInput} {x : Request} {ms cap : Nat}
  {b : Prepared} {pin : Canonical.Capture}


open BuilderDispatch (Memory)
open Relation42 (Certificate Caller Time Outcome Decision OperandResult)
open RustNfaBackend (BackendReport)
variable {m : Memory} {c : Certificate pin} {ready : Guarded.Ready} {seen : Observed.Run b}
    {t : Time} {reply : BackendReport}

theorem rows_checked (run : Decision c cfg x t ready b seen reply) :
    RelationEvidence.check
      (RelationEvidence.inputFor b cfg.cap.toNat ready.worker.deadline.toNat t.clock)
      seen.rows = some seen.timed.worker := by
  have action := run.scheduled
  have cap := (Guarded.remaining_some (Guarded.prepare_ok run.admitted).2.2).2.2.1
  rw [cap,Relation42.Time.schedule] at action
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp action
  obtain ⟨⟨worker,rows⟩,actual,done⟩ := Option.bind_eq_some_iff.mp tail
  have checked := (Relation42.record_run_exact _ _ _).mp actual
  cases Option.some.inj done
  exact checked

theorem ready_of_admitted (read : Guarded.read cfg x = .ok q)
    (adm : Guarded.Admitted cfg q ms) :
    ∃ r, Guarded.prepare cfg x ms = .ok r ∧ r.query = q := by
  obtain ⟨⟨counts,size⟩,time⟩ := (Guarded.admitted_iff read ms).mp adm
  simp only [Guarded.prepare,read,size,Guarded.remaining_exact,ite_eq_right (Nat.not_le_of_gt time)]
  exact ⟨_,rfl,rfl⟩

namespace Live

structure Observation where
  operands : OperandResult
  query : QueryInput
  built : Prepared
  seen : Observed.Run built
  outcome : Outcome

/-- Keep the parser receipts, prepared graph and search rows on the
success path of Relation42.run. The executable instrumentation makes one
selection, one read, one build, one schedule and one handoff. -/
def observe (c : Certificate pin) (m : Memory) (caller : Caller) (cfg : NativeConfig)
    (x : Request) (t : Time) : Option Observation := do
  let s ← TextEntry.select c.command.preparation.selection canonical cfg caller.viaCLI x
  let operands ← Relation42.read c.frontend.live cfg s.request
  let .ok q := operands.result | none
  let .ok _ := c.frontend.live.guards.sizes cfg q | none
  let graph ← BlockCommand.build c.frontend.blocks m c.command.preparation (Size.arena cfg.cap.toNat) q
  let worker ← c.frontend.live.guards.build.remaining cfg t.buildMillis
  let seen ← t.schedule graph worker.cap.toNat worker.deadline.toNat
  let out ← Relation42.handoff c caller s cfg worker graph seen
  return ⟨operands,q,graph,seen,out⟩

end Live

theorem observed_run (c : Certificate pin) (scope : Scope.Canonical cfg (Guarded.texts x))
    (ascii : cfg.alphabet = .ascii) (mem : m.Valid) (clock : t.valid = true)
    (source : Guarded.read cfg x = .ok q) (adm : Guarded.Admitted cfg q t.buildMillis) :
    ∃ (ops : OperandResult) (r : Guarded.Ready) (graph : Prepared) (s : Observed.Run graph)
      (report : BackendReport) (out : Outcome),
      Relation42.read c.frontend.live cfg x = some ops ∧ r.query = q ∧
      Decision c cfg x t r graph s report ∧
      out = .report report (ReportReturn.measuredFields x cfg.settings graph report s.timed.trace.phases) ∧
      ∀ caller, Relation42.run c m caller cfg x t = some out ∧
        Live.observe c m caller cfg x t = some ⟨ops,q,graph,s,out⟩ := by
  obtain ⟨r,accepted,rfl⟩ := ready_of_admitted source adm
  obtain ⟨_,sized,remaining⟩ := Guarded.prepare_ok accepted
  obtain ⟨ops,read,agree⟩ := Relation42.read_exact c.frontend.live scope
  have stage := Relation42.prepare_exact c t.buildMillis scope mem
  rw [accepted] at stage
  obtain ⟨graph,built,safe,prepared⟩ := stage
  obtain ⟨s,report,run,hand⟩ := Relation42.decision c t accepted built safe scope.cap.1 clock
  have same (via : Bool) : (TextEntry.expected via x).request = x := rfl
  refine ⟨ops,r,graph,s,report,_,read,rfl,run,rfl,?_⟩
  intro caller
  have selected := Relation42.select c caller scope ascii
  constructor
  · simp only [Relation42.run,selected,Bind.bind,Option.bind_some,same,prepared,run.scheduled,hand]
  · simp only [Live.observe,selected,Bind.bind,Option.bind_some,same,read,agree,source,
      GuardProgram.sizes_eq,sized,BlockCommand.build_exact c.frontend.blocks mem,
      TextPreparation.build_exact,built,BuildGuard.Program.remaining_eq,remaining,run.scheduled,hand]
    rfl

end RegexRel.SourceRelation.Checked.Peak
