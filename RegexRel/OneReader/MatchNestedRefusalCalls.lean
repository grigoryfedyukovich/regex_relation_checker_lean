import RegexRel.OneReader.MatchSizeRefusalCall
import RegexRel.OneReader.ReportAssumptionsRefusal

/-! Use the actual checked assumptions sub-body in both Match refusal
services. Their other argument checks and report-local ownership journal
are identical to those of the original captured caller wrappers. -/
namespace RegexRel.OneReader.MatchNestedRefusalCalls
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open MatchRelA4Unsupported (FrontendError)
open ParserOuter
open MatchSizeRefusal
open BuilderErrorMessage (Kind)
open ReportAssumptionsAdapter (RuntimeFits)
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

private theorem nativeFit (cfg : NativeConfig) : ReportAssumptions.WordFit cfg.settings :=
  ⟨cfg.cap.toNat_lt,cfg.deadline.toNat_lt,cfg.repeatLimit.toNat_lt⟩

def checkedNestedUnsupportedCall (img : Array String) (rt : Runtime) (enc : Value → Val)
    (cfg : NativeConfig) (form : ConfigForm) (query input error config elapsed receiver owner : Val) : Option Val := do
  guard (ValueEquality.same query (.node "Match" []))
  let .str subject := input | none
  guard (subject == "regex")
  let e ← decodeFrontendError error
  guard (ValueEquality.same config (form.packet cfg))
  let .nat parse := elapsed | none
  guard (decide (parse < 2^128))
  guard (ValueEquality.same receiver matchReceiver && ValueEquality.same owner (.node "AutomataBackend" []))
  ReportAssumptionsAdapter.unsupportedInvoke img rt enc (UnsupportedReport.frame query subject e cfg.settings parse)

theorem checkedNestedUnsupported_same {img rt enc cfg}
    (gate : UnsupportedReport.check img = true) (assumptions : ReportAssumptions.gate img = true)
    (runtime : RuntimeFits rt enc cfg.settings) (form : ConfigForm)
    (query input error config elapsed receiver owner : Val) :
    checkedNestedUnsupportedCall img rt enc cfg form query input error config elapsed receiver owner =
      checkedUnsupportedCall img rt enc cfg form query input error config elapsed receiver owner := by
  have eq (q : Val) (subject : String) (e : FrontendError) (parse : Nat) :
      ReportAssumptionsAdapter.unsupportedInvoke img rt enc (UnsupportedReport.frame q subject e cfg.settings parse) =
        UnsupportedReport.invoke img rt enc (UnsupportedReport.frame q subject e cfg.settings parse) :=
    ReportAssumptionsAdapter.unsupportedInvoke_same gate assumptions (nativeFit cfg) runtime
      (ReportAssumptionsAdapter.unsupported_kept q subject e cfg.settings parse)
  simp only [checkedNestedUnsupportedCall,checkedUnsupportedCall,eq]
  rfl

def installNestedUnsupportedCall (base : World) (img : Array String) (rt : Runtime) (enc : Value → Val)
    (cfg : NativeConfig) (form : ConfigForm) : World where
  tagNumber := base.tagNumber
  const := base.const
  call name args s :=
    if name = "unsupported_report" then
      match args with
      | [query,input,error,.ref 70 [],elapsed,receiver] => do
        let value ← checkedNestedUnsupportedCall img rt enc cfg form query input error (s 70) elapsed receiver (s 71)
        return (value,s)
      | _ => none
    else base.call name args s

/-- This is whole-world equality, not just equality on the successful
test case. The original frame validation and refusals remain in place. -/
theorem installNestedUnsupported_same {img rt enc cfg}
    (gate : UnsupportedReport.check img = true) (assumptions : ReportAssumptions.gate img = true)
    (runtime : RuntimeFits rt enc cfg.settings) (base : World) (form : ConfigForm) :
    installNestedUnsupportedCall base img rt enc cfg form = installUnsupportedCall base img rt enc cfg form := by
  simp only [installNestedUnsupportedCall,installUnsupportedCall,checkedNestedUnsupported_same gate assumptions runtime]
  rfl

theorem installedNestedUnsupported_exact {img rt enc cfg}
    (gate : UnsupportedReport.check img = true) (assumptions : ReportAssumptions.gate img = true)
    (runtime : RuntimeFits rt enc cfg.settings) (base : World) (form : ConfigForm)
    (e : FrontendError) (parse : Nat) (fits : parse < 2^128) (s : Store)
    (config : s 70 = form.packet cfg) (owner : s 71 = .node "AutomataBackend" []) :
    (installNestedUnsupportedCall base img rt enc cfg form).call "unsupported_report"
      [.node "Match" [],.str "regex",FrontendErrors.encoded e,.ref 70 [],.nat parse,matchReceiver] s =
      some (UnsupportedReport.expected rt enc (.node "Match" []) "regex" e cfg.settings parse,s) := by
  rw [installNestedUnsupported_same gate assumptions runtime base form]
  exact installedUnsupported_exact gate base rt enc cfg form e parse fits s config owner

def checkedNestedBuildRefusal (img : Array String) (r : Runtime) (enc : Value → Val)
    (cfg : NativeConfig) (form : ConfigForm) (query role kind count config elapsed receiver owner : Val)
    (s : Store) : Option (Val × Val) := do
  guard (ValueEquality.same query (.node "Match" []))
  guard (ValueEquality.same role (.str "regex"))
  let k ← decodeKind kind
  let .node "" [.nat left,.node "None" []] := count | none
  let .node "" [.nat parse,.nat build] := elapsed | none
  guard (ValueEquality.same config (form.packet cfg))
  guard (ValueEquality.same receiver matchReceiver && ValueEquality.same owner (.node "AutomataBackend" []))
  guard (decide (parse + build < 2^128))
  ReportAssumptionsAdapter.refusalInvoke img r enc s (input cfg k left parse build)

private theorem checked_budget_same {img r enc cfg}
    (gate : BuildRefusal.gate img = true) (assumptions : ReportAssumptions.gate img = true)
    (runtime : RuntimeFits r enc cfg.settings) (k : Kind) (left p b : Nat) (s : Store) :
    (guard (decide (p+b < 2^128)) : Option Unit).bind
      (fun _ => ReportAssumptionsAdapter.refusalInvoke img r enc s (input cfg k left p b)) =
    (guard (decide (p+b < 2^128)) : Option Unit).bind
      (fun _ => BuildRefusal.runRefusal img r enc s (input cfg k left p b)) := by
  by_cases fits : p+b < 2^128
  · have widths : BaseReport.WordInputs (BuildRefusal.baseArgs (input cfg k left p b)) := by
      change p < 2^128 ∧ b < 2^128 ∧ 0 < 2^128 ∧ 0 < 2^128
      exact ⟨by omega,by omega,by decide,by decide⟩
    have same := ReportAssumptionsAdapter.refusalInvoke_same (img := img) (r := r) (enc := enc) (s := s) (a := input cfg k left p b) gate assumptions (nativeFit cfg) runtime widths
    rw [same]
  · change ¬ p+b < 340282366920938463463374607431768211456 at fits
    simp [guard,fits]

theorem checkedNestedBuildRefusal_same {img r enc cfg}
    (gate : BuildRefusal.gate img = true) (assumptions : ReportAssumptions.gate img = true)
    (runtime : RuntimeFits r enc cfg.settings) (form : ConfigForm)
    (query role kind count config elapsed receiver owner : Val) (s : Store) :
    checkedNestedBuildRefusal img r enc cfg form query role kind count config elapsed receiver owner s =
      checkedBuildRefusal img r enc cfg form query role kind count config elapsed receiver owner s := by
  simp only [checkedNestedBuildRefusal,checkedBuildRefusal,bind,checked_budget_same gate assumptions runtime]
  rfl

def installNestedRefusal (base : World) (img : Array String) (r : Runtime) (enc : Value → Val)
    (cfg : NativeConfig) (form : ConfigForm) : World where
  tagNumber := base.tagNumber
  const := base.const
  call name args s :=
    if name = "build_refusal_report" then
      match args with
      | [q,role,k,c,.ref 70 [],t,receiver] => do
        let (report,log) ← checkedNestedBuildRefusal img r enc cfg form q role k c (s 70) t receiver (s 71) s
        return (report,s.set 74 log)
      | _ => none
    else if name = "@drop" then
      match args with
      | [.ref 6 [],expr] => some (.node "()" [],s.set 73 (MatchRoute.record (s 73) 6 expr))
      | _ => base.call name args s
    else base.call name args s

theorem installNestedRefusal_same {img r enc cfg}
    (gate : BuildRefusal.gate img = true) (assumptions : ReportAssumptions.gate img = true)
    (runtime : RuntimeFits r enc cfg.settings) (base : World) (form : ConfigForm) :
    installNestedRefusal base img r enc cfg form = installRefusal base img r enc cfg form := by
  simp only [installNestedRefusal,installRefusal,checkedNestedBuildRefusal_same gate assumptions runtime]
  rfl

theorem installedNestedRefusal_exact {img r enc cfg}
    (gate : BuildRefusal.gate img = true) (assumptions : ReportAssumptions.gate img = true)
    (runtime : RuntimeFits r enc cfg.settings) (base : World) (form : ConfigForm)
    (k : Kind) (left parse build : Nat) (fits : parse+build < 2^128) (s : Store)
    (conf : s 70 = form.packet cfg) (owner : s 71 = .node "AutomataBackend" []) :
    (installNestedRefusal base img r enc cfg form).call "build_refusal_report"
      [.node "Match" [],.str "regex",BuilderErrorMessage.tag k,counts left,.ref 70 [],times parse build,matchReceiver] s =
      some (BuildRefusal.shaped r enc (input cfg k left parse build)
        (.node "Some" [.str "regex"]) (.node "None" []),s.set 74 (BuildRefusal.expectedLog r enc)) := by
  rw [installNestedRefusal_same gate assumptions runtime base form]
  exact installedRefusal_exact gate base r enc cfg form k left parse build fits s conf owner

end RegexRel.OneReader.MatchNestedRefusalCalls
