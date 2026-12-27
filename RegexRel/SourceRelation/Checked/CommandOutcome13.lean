module

public import RegexRel.SourceRelation.Checked.CommandWitness13
public import RegexRel.SourceMatch.Trust.ReportOutcome13

/-! The report's verdict and witness are obtained from the actual worker
result of the command certificate. The decoded draft supplies the
witness validator; no caller supplies a separate verdict, replay bit,
or draft. The resulting decision agrees with a returned analysis.
This is a projection of the checked plan, not the native release
theorem itself. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.CommandOutcome13

open SourceMatch SourceMatch.Trust
open RustNfaArena (Nfa Resources)
open MatchRelG3RawNfa (NativeConfig)
open LiveBuild (Plan)

variable {pin : Canonical.Capture}

def workerDecision (c : Command42.Certificate pin)
    (rs : Resources) (time : Public.Time) (caller cfg : NativeConfig)
    (graph : Nfa) (input : String) : Plan RunReport.Cut Bool :=
  match (ForwardMatch.worker (CommandWitness13.forward c) rs time cfg graph input).toOption with
  | none => .done none
  | some actual => ReportOutcome13.decision c.semantic.reportOutcome c.semantic.enumCallers c.semantic.witness c.semantic.enums
      (CommandWitness13.forward c) rs time caller cfg graph input actual

theorem analysis_status (c : Command42.Certificate pin)
    (rs : Resources) (time : Public.Time) (caller cfg : NativeConfig)
    (graph : Nfa) (input : String) (a : PublicMatchExecution.Analysis)
    (returned : ForwardMatch.analyze (CommandWitness13.forward c) rs time cfg graph input = some a) :
    (workerDecision c rs time caller cfg graph input).result = some (WitnessReplay13.statusBit a.validation) := by
  unfold ForwardMatch.analyze at returned
  unfold workerDecision
  cases worker : (ForwardMatch.worker (CommandWitness13.forward c) rs time cfg graph input).toOption with
  | none => simp [worker] at returned
  | some actual =>
    simp only [worker] at returned
    have h : (RunReport.plan (CommandWitness13.forward c) rs time caller cfg graph input actual).result =
        some a := by
      rw [RunReport.result_exact]
      exact returned
    exact ReportOutcome13.analysis_status _ _ _ _ _ _ _ _ _ _ _ _ a h

theorem draft_exact (c : Command42.Certificate pin) (time : Public.Time)
    (caller cfg : NativeConfig) (graph : Nfa) (input : String) (actual : ForwardMatch.Worker) :
    ReportOutcome13.draft c.semantic.reportOutcome c.semantic.enumCallers c.semantic.enums
      (CommandWitness13.forward c) time caller cfg graph input actual =
      RunReport.draft (CommandWitness13.forward c) time caller cfg graph input actual :=
  ReportOutcome13.draft_exact _ _ _ _ _ _ _ _ _ _

end RegexRel.SourceRelation.Checked.CommandOutcome13
