module

public import RegexRel.SourceMatch.Trust.NestedFrames

/-! Reconstruction using the checked constructor and explicit hint
callbacks in FaultReturn. The default hint belongs to the outer call. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.LeafErrorExec

open MatchRelA4Unsupported (FrontendError)

structure Receipt where
  constructed : FrontendError
  site : Option SyntaxHints.Site
  output : FrontendError

def run (image : FaultReturn.Image mir) (report : MatchCLI.Rejection) : Option Receipt := do
  let base ← FaultReturn.construct image report
  let site := FaultReturn.hintSite report
  let value ← FaultReturn.attach image site base
  return ⟨base,site,value⟩

theorem run_exact (image : FaultReturn.Image mir) (fault : ParserSites.Fault) :
    (run image fault.report).map Receipt.output = FaultReturn.beforeDefault image fault := by
  unfold run FaultReturn.beforeDefault
  cases h : FaultReturn.construct image fault.report with
  | none => rfl
  | some e =>
    simp only [Bind.bind, Option.bind_some]
    cases FaultReturn.attach image (FaultReturn.hintSite fault.report) e <;> rfl

end RegexRel.SourceMatch.Trust.LeafErrorExec
