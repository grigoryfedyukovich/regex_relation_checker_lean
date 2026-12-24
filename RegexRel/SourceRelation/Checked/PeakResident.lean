module

public import RegexRel.SourceRelation.Checked.PeakExecution
public import RegexRel.SourceRelation.Checked.PeakWalk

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


open FrontendStorage (ast tree graphs resident)
open BuilderDispatch (Memory)
open Relation42 (Certificate Caller Time Outcome Decision OperandResult)
open RustNfaBackend (BackendReport)
variable {m : Memory} {c : Certificate pin} {ready : Guarded.Ready} {seen : Observed.Run b}
    {t : Time} {reply : BackendReport}

/-- Only settled arenas and both trees survive into the search. -/
def residentBound (bytes l r : Nat) : Nat :=
  builderTreesBytes bytes + (graphBytes l + graphBytes r)

theorem residentBound_le (bytes l r : Nat) :
    residentBound bytes l r ≤ builderBytes bytes l r := by
  have settled : graphBytes r ≤ moveBytes r := by
    rw [moveBytes_eq,graphBytes_eq]
    omega
  exact Nat.add_le_add_left (le_max_of_le_right (Nat.add_le_add_left settled _)) _

theorem retained_graphs (q : QueryInput) (cap : Nat) :
    graphs (Size.arena cap) q ≤ graphBytes (leftStates q) + graphBytes (rightStates q) := by
  cases q with
  | single a =>
    exact (plannedBytes_le (rs := Size.arena cap) (tree := tree a) le_rfl).trans (Nat.le_add_right _ _)
  | paired k a d =>
    exact Nat.add_le_add (plannedBytes_le (rs := Size.arena cap) (tree := tree a) le_rfl)
      (plannedBytes_le (rs := Size.arena cap) (tree := tree d) le_rfl)

theorem retained_le (scope : Scope.Canonical cfg (Guarded.texts x))
    (read : Guarded.read cfg x = .ok q) (adm : Guarded.Admitted cfg q ms)
    (built : prepare (Size.arena cfg.cap.toNat) q = some b) :
    resident q b ≤ residentBound (inputBytes x) (leftStates q) (rightStates q) :=
  (front_covered scope read adm built).live.trans
    (Nat.add_le_add (read_reserves read).2 (retained_graphs q cfg.cap.toNat))

theorem decided_walk (scope : Scope.Canonical cfg (Guarded.texts x))
    (clock : t.valid = true) (run : Decision c cfg x t ready b seen reply)
    (n : Nat) (visit : n ∈ walkMoments b cfg.cap.toNat seen) :
    n ≤ workerReserve ready.query cfg.cap.toNat :=
  walkMoments_le (worker_covered scope clock run) (rows_checked run) n visit

/-- States, transition counts and phase budgets are checked on the very
graphs and terminal report returned by the selected caller. -/
structure Storage (cfg : NativeConfig) (x : Request) (t : Time) (r : Guarded.Ready)
    (graph : Prepared) (s : Observed.Run graph) : Prop where
  widths : stateCount graph.query = leftStates r.query + rightStates r.query
  increments : cfg.cap.toNat * (RustSearchResources.fanout graph.query + 1) < 2^63
  cover : FrontendStorage.Covered (Size.arena cfg.cap.toNat) x r.query graph
    (frontReserve (inputBytes x) (leftStates r.query) (rightStates r.query))
  retained : resident r.query graph ≤ residentBound (inputBytes x) (leftStates r.query) (rightStates r.query)
  search : SearchStorage.Certificate NativeStorage.policy graph cfg.cap.toNat r.worker.deadline.toNat
    (workerReserve r.query cfg.cap.toNat) t.clock s.timed.worker
  replay : RelationEvidence.check
    (RelationEvidence.inputFor graph cfg.cap.toNat r.worker.deadline.toNat t.clock) s.rows =
      some s.timed.worker

theorem decision_storage (scope : Scope.Canonical cfg (Guarded.texts x))
    (clock : t.valid = true) (run : Decision c cfg x t ready b seen reply) :
    Storage cfg x t ready b seen := by
  obtain ⟨read,sized,time⟩ := Guarded.prepare_ok run.admitted
  have adm := (Guarded.admitted_iff read t.buildMillis).mpr
    ⟨⟨_,sized⟩,(Guarded.remaining_some time).1⟩
  exact ⟨state_count run.built,(counter_widths scope run.built).2.1,front_covered scope read adm run.built,
    retained_le scope read adm run.built, worker_covered scope clock run,rows_checked run⟩

end RegexRel.SourceRelation.Checked.Peak
