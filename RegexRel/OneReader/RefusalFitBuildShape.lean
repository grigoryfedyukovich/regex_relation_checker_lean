import RegexRel.OneReader.RefusalFitConfig
import RegexRel.OneReader.BuildRefusalSuffix

namespace RegexRel.OneReader.RefusalFit

open MatchRelA4BaseReport (Runtime Value)
open BuilderErrorMessage (Kind message)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

/-- Use the checked build-refusal report schema with the live query field. -/
def refusalReportValue (r : Runtime) (enc : Value → Val) (query : Val)
    (a : BuildRefusal.Input) (label selection : Val) : Val :=
  match BuildRefusal.shaped r enc a label selection with
  | .node "Report" (schema :: version :: metadataFit :: _ :: fields) =>
    .node "Report" (schema :: version :: metadataFit :: query :: fields)
  | other => other

def privateRefusalLog : Nat := 198

def buildBasePacket (q config backend : Val) (a : BuildRefusal.Input) : List Val :=
  [q,.node "Unknown" [],.node "None" [],.str (BuildRefusal.idOf a.kind),
   .str (message a.kind),.nat a.left,BaseReport.optionValue .nat a.right,
   BaseReport.outcomeValue (BuildRefusal.baseArgs a).outcome,
   config,.nat a.parseElapsed,.nat a.buildElapsed,backend]

def buildKindName : Kind → String
  | .stateLimit => "StateLimit"
  | .timeout => "Timeout"
  | .depthLimit => "DepthLimit"

theorem message_body_exact (w : World) (s : Store) (k : Kind) (fuel : Nat)
    (err : s 1 = BuilderErrorMessage.tag k)
    (num : w.tagNumber (buildKindName k) =
        BuildRefusal.errorNumber k)
    {bound : Nat} (wide : 2 < bound) :
    ∃ t, run w BuilderErrorMessage.code (fuel+3) 0 s = some t ∧
      t 0 = .str (message k) ∧ privateUpdate bound s t := by
  let t := (s.set 2 (.nat (BuildRefusal.errorNumber k))).set 0 (.str (message k))
  refine ⟨t,?_,rfl,private_set (private_set (private_refl bound s) wide _) (by omega : 0 < bound) _⟩
  cases k
  all_goals
    simp only [BuilderErrorMessage.tag,BuildRefusal.errorNumber,buildKindName] at err num
    iterate 2
      refusalStep [BuilderErrorMessage.code,err,num]
    refusalRet [BuilderErrorMessage.code,BuilderErrorMessage.message,BuildRefusal.errorNumber,t]

end RegexRel.OneReader.RefusalFit
