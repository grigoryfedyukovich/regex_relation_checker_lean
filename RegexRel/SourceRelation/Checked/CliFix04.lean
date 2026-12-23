module

public import RegexRel.SourceMatch.Fix04.PublicPinBodies
public import RegexRel.SourceMatch.Fix04.ProcessPinBodies

/-! Selection of a complete Fix 04 command body from its relocated interval. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.CliFix04

open RegexRel.SourceMatch

def body (first : Nat) : Option PublicPin.Body :=
  (Fix04.PublicPin.cliBodies ++ Fix04.ProcessPin.cliBodies).find? (·.first == first)

def checkedCode (lines : List String) (first : Nat) : Option String := do
  let site ← body first
  guard (site.check lines)
  return site.codeAt lines

end RegexRel.SourceRelation.Checked.CliFix04
