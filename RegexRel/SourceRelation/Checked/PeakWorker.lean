module

public import RegexRel.SourceRelation.Checked.PeakCounts
public import RegexRel.SourceRelation.Checked.PeakSearch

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


open Relation42 (Decision Time Certificate)
open RustNfaBackend (BackendReport)
variable {c : Certificate pin} {ready : Guarded.Ready} {seen : Observed.Run b}
    {t : Time} {reply : BackendReport}

def workerReserve (q : QueryInput) (cap : Nat) : Nat :=
  searchBound NativeStorage.policy (leftStates q + rightStates q) cap

/-- Attach the storage certificate to the exact worker report in the
two-caller theorem, including the final reason and partial FIFO state. -/
theorem worker_covered (scope : Scope.Canonical cfg (Guarded.texts x))
    (clock : t.valid = true) (run : Decision c cfg x t ready b seen reply) :
    SearchStorage.Certificate NativeStorage.policy b cfg.cap.toNat ready.worker.deadline.toNat
      (workerReserve ready.query cfg.cap.toNat) t.clock seen.timed.worker := by
  have preflight := (counter_widths scope run.built).1
  have checked := search_native_check run.built preflight scope.cap.2 scope.cap.2
  rw [state_count run.built] at checked
  have refines := worker_refines c.command.trace.pipeline.base.worker b.query
  obtain ⟨report,ran,cert⟩ := SearchStorage.worker_run _ b _ ready.worker.deadline.toNat _
    t.clock refines checked
  have model := (Worker.typed_exact refines b.profile _ _ _ scope.cap.1).symm.trans ran
  obtain ⟨other,scheduled,_,_,_,_,_,same,_⟩ :=
    Time.schedule_complete c.command.trace.pipeline t b _ ready.worker.deadline.toNat
      scope.cap.1 preflight clock
  obtain ⟨_,_,remaining⟩ := Guarded.prepare_ok run.admitted
  obtain ⟨_,_,cap,_,_⟩ := Guarded.remaining_some remaining
  have returned := run.scheduled
  rw [cap] at returned
  cases Option.some.inj (returned.symm.trans scheduled)
  cases Option.some.inj (model.symm.trans same)
  exact cert

end RegexRel.SourceRelation.Checked.Peak
