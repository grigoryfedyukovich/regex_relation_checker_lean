import RegexRel.OneReader.RefusalFitBaseBody
import RegexRel.OneReader.RefusalFitLeafCalls
import RegexRel.OneReader.ReportAssumptionsNative

namespace RegexRel.OneReader.RefusalFit

open ClosedRegistry ClosedImage ValueMemory
open MatchRelA4BaseReport (Runtime Value)
open MatchJSON (Settings)

set_option maxHeartbeats 10000000
set_option maxRecDepth 22000
set_option linter.unusedSimpArgs false

theorem assumptions_encoding {r : Runtime} {enc : Value → Val} {c : Settings}
    (fit : ReportAssumptionsAdapter.RuntimeFits r enc c) :
    ReportAssumptions.expectedVec c = enc r.assumptions := by
  rw [ReportAssumptionsAdapter.runtime_value fit]
  unfold ReportAssumptions.expectedVec ReportAssumptionsAdapter.vector
  rw [MatchRelA4BaseReport.pinned_assumptions_exact]

theorem push_assumptions {r : Runtime} {enc : Value → Val} {c : Settings}
    (fit : ReportAssumptionsAdapter.RuntimeFits r enc c) (k : Nat) :
    ClosedStack.push k (enc r.assumptions) = enc r.assumptions := by
  rw [← assumptions_encoding fit]
  simp [ReportAssumptions.expectedVec,push_node,push_strings,push_string]

theorem push_natOption (width : Nat) (o : Option Nat) :
    ClosedStack.push width (BaseReport.optionValue .nat o) = BaseReport.optionValue .nat o := by
  cases o <;> rfl

theorem push_refusal_outcome (width : Nat) (a : BuildRefusal.Input) :
    ClosedStack.push width (BaseReport.outcomeValue (BuildRefusal.baseArgs a).outcome) =
      BaseReport.outcomeValue (BuildRefusal.baseArgs a).outcome := by
  cases a.kind <;> rfl

theorem push_error (width : Nat) (e : MatchRelA4Unsupported.FrontendError) :
    ClosedStack.push width (UnsupportedReport.failureValue e) = UnsupportedReport.failureValue e := by
  rcases e with ⟨kind,msg,loc,hint⟩
  cases kind <;> cases hint <;> rfl

theorem refusalReport_inert (r : Runtime) (enc : Value → Val) (q : String) (a : BuildRefusal.Input)
    (cfg : ReportAssumptionsAdapter.RuntimeFits r enc a.config) {label selection : Val} (k : Nat)
    (left : ClosedStack.push k label = label) (right : ClosedStack.push k selection = selection) :
    ClosedStack.push k (refusalReportValue r enc (.node q []) a label selection) =
      refusalReportValue r enc (.node q []) a label selection := by
  simp [refusalReportValue,BuildRefusal.shaped,push_node,push_nat,push_bool,push_natOption,push_string,push_assumptions cfg,
    left,right,BaseReport.alphabetValue,Refresh.timings]

theorem unsupportedReport_inert (r : Runtime) (enc : Value → Val) (q label : String)
    (e : MatchRelA4Unsupported.FrontendError) (c : Settings) (p k : Nat)
    (cfg : ReportAssumptionsAdapter.RuntimeFits r enc c) :
    ClosedStack.push k (UnsupportedReport.expected r enc (.node q []) label e c p) =
      UnsupportedReport.expected r enc (.node q []) label e c p := by
  simp [UnsupportedReport.expected,push_node,push_nat,push_bool,push_string,push_error,push_assumptions cfg,
    BaseReport.alphabetValue,Refresh.timings]

end RegexRel.OneReader.RefusalFit
