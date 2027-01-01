import RegexRel.OneReader.ReportBackendMetadata
import RegexRel.OneReader.ReportAssumptionsRefusal
import RegexRel.OneReader.MatchOutcomeNested

/-! Combine the checked backend leaves with the existing nested assumptions
report worlds. Under the old runtime coherence, this is an exact world
replacement, retaining all prior report and journal theorems. -/
namespace RegexRel.OneReader.ReportBackendMetadata
open MatchRelA4BaseReport (Runtime Value)
open BuildRefusal BuildRefusalCapture
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def baseWorld (img : Array String) (r : Runtime) (enc : Value → Val) : World :=
  ReportAssumptionsAdapter.replace img (replace img (BaseReport.world img r enc))

def baseInvoke (img : Array String) (r : Runtime) (enc : Value → Val) (s : Store) : Option Store :=
  if BaseReport.admitted img then
    (compile BaseReport.body.capture.text).bind fun code => run (baseWorld img r enc) code code.length 0 s
  else none

theorem baseInvoke_same {img r enc} (gate : Gates img) (fits : Fits r enc) (s : Store) :
    baseInvoke img r enc s = ReportAssumptionsAdapter.baseInvoke img r enc s := by
  simp only [baseInvoke,baseWorld,ReportAssumptionsAdapter.baseInvoke,base_same gate fits]

def baseInvokeArgs (img : Array String) (r : Runtime) (enc : Value → Val)
    (caller : Store) (args : List Val) : Option Val :=
  (BaseReport.enterArgs caller args).bind fun nested => (baseInvoke img r enc nested).map (· 0)

theorem baseInvokeArgs_same {img r enc} (gate : Gates img) (fits : Fits r enc)
    (caller : Store) (args : List Val) :
    baseInvokeArgs img r enc caller args = ReportAssumptionsAdapter.baseInvokeArgs img r enc caller args := by
  simp only [baseInvokeArgs,ReportAssumptionsAdapter.baseInvokeArgs,baseInvoke_same gate fits]

def unsupportedWorld (img : Array String) (r : Runtime) (enc : Value → Val) : World :=
  ReportAssumptionsAdapter.replace img (replace img (UnsupportedReport.world img r enc))

def unsupportedInvoke (img : Array String) (r : Runtime) (enc : Value → Val) (s : Store) : Option Val :=
  if UnsupportedReport.check img then
    (run (unsupportedWorld img r enc) UnsupportedReport.code 15 0 s).map (· 0)
  else none

theorem unsupportedInvoke_same {img r enc} (gate : Gates img) (fits : Fits r enc) (s : Store) :
    unsupportedInvoke img r enc s = ReportAssumptionsAdapter.unsupportedInvoke img r enc s := by
  simp only [unsupportedInvoke,unsupportedWorld,ReportAssumptionsAdapter.unsupportedInvoke,unsupported_same gate fits]

def refusalWorld (img : Array String) (r : Runtime) (enc : Value → Val) : World where
  tagNumber := (BuildRefusal.world img r enc).tagNumber
  const := (BuildRefusal.world img r enc).const
  call name args s :=
    if name = "base_report" then
      (baseInvokeArgs img r enc s args).map (·,s)
    else (BuildRefusal.world img r enc).call name args s

theorem refusalWorld_same {img r enc} (gate : Gates img) (fits : Fits r enc) :
    refusalWorld img r enc = ReportAssumptionsAdapter.refusalWorld img r enc := by
  simp only [refusalWorld,ReportAssumptionsAdapter.refusalWorld,baseInvokeArgs_same gate fits]

def refusalInvoke (img : Array String) (r : Runtime) (enc : Value → Val) (s : Store) (a : Input) : Option (Val × Val) := do
  guard (BuildRefusal.gate img)
  let g ← refusalRead
  let t ← run (refusalWorld img r enc) g 8 0 (BuildRefusal.frame s a)
  return (t 0,t dropSlot)

theorem refusalInvoke_same {img r enc} (gate : Gates img) (fits : Fits r enc) (s : Store) (a : Input) :
    refusalInvoke img r enc s a = ReportAssumptionsAdapter.refusalInvoke img r enc s a := by
  simp only [refusalInvoke,ReportAssumptionsAdapter.refusalInvoke,refusalWorld_same gate fits]

def outcomeWorld (img : Array String) (r : Runtime) (enc : Value → Val) : World :=
  let old := MatchOutcome.world img r enc
  {old with call := fun name args s =>
    if name = "base_report" then (baseInvokeArgs img r enc s args).map (·,s)
    else old.call name args s}

theorem outcomeWorld_same {img r enc} (gate : Gates img) (fits : Fits r enc) :
    outcomeWorld img r enc = MatchOutcomeNested.nestedWorld img r enc := by
  simp only [outcomeWorld,MatchOutcomeNested.nestedWorld,baseInvokeArgs_same gate fits]

end RegexRel.OneReader.ReportBackendMetadata
