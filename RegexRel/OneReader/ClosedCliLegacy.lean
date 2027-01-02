import RegexRel.OneReader.ClosedCliSlices
import RegexRel.OneReader.ClosedCliDefaultAudit
import RegexRel.OneReader.MatchWorkerBoundaryRun
import RegexRel.OneReader.MatchGraphWorkerMIR

/-! The isolated CLI definitions agree with the inherited executions
used by the canonical wrappers. -/

namespace RegexRel.OneReader.ClosedCli
open MatchWorkerBoundary (runUntil)

/-- The original split CLI uses the inherited boundary runner. Its
successor computation agrees with the dependency-light CLI definition. -/
theorem runTo_eq_runUntil (w : World) (code : List Code) (target fuel pc : Nat) (s : Store) :
    runTo w code target fuel pc s = runUntil w code target fuel pc s := by
  induction fuel generalizing pc s with
  | zero => rfl
  | succ fuel ih => simp only [runTo,runUntil,ih]

theorem default_method_agreement (img : Array String) (service : BuilderDefault.Service)
    (receiver expr graph subject cfg : Val) :
    BuilderDefault.forward img service receiver expr graph subject cfg =
      DefaultMethod.forward img service receiver expr graph subject cfg := rfl

end RegexRel.OneReader.ClosedCli
