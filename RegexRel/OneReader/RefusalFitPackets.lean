import RegexRel.OneReader.ClosedInstall
import RegexRel.OneReader.RefusalFitBuildShape
import RegexRel.OneReader.UnsupportedReport

namespace RegexRel.OneReader.RefusalFit

open ClosedRegistry
open MatchRelA4Unsupported (FrontendError)

def refusalDestination : Portal → Nat
  | .membership => 74
  | _ => 992

def unsupportedArgs (q label : String) (e : FrontendError) (owner : Nat) (backend : Val) (parse : Nat) : List Val :=
  [.node q [],.str label,UnsupportedReport.failureValue e,.ref owner [],.nat parse,backend]

def buildArgs (q : String) (a : BuildRefusal.Input) (owner : Nat) (backend : Val) : List Val :=
  [.node q [],.str a.label,BuilderErrorMessage.tag a.kind,
    .node "" [.nat a.left,BaseReport.optionValue .nat a.right],
    .ref owner [],.node "" [.nat a.parseElapsed,.nat a.buildElapsed],backend]

end RegexRel.OneReader.RefusalFit
