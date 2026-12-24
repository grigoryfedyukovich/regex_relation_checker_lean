module

public import RegexRel.SourceRelation.Checked.AuxRoute
public import RegexRel.MatchRelA4Unsupported

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Command42

/-- The reported fields for the forward Automata command, including the
optional diagnostic input and its frontend error. -/
structure RenderReport where
  fields : AuxRoute.ReportFields
  input : Option String
  error : Option MatchRelA4Unsupported.FrontendError

def RenderReport.phases (r : RenderReport) : MatchJSON.Phases :=
  let fields := r.fields.baseTimings
  ⟨fields[0]?.getD 0, fields[1]?.getD 0, fields[2]?.getD 0,
    fields[3]?.getD 0, fields[4]?.getD 0⟩

end RegexRel.SourceRelation.Checked.Command42
