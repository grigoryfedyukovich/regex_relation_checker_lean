import RegexRel.OneReader.ParserAtomNextNonGroupScc
import RegexRel.OneReader.GroupSccNextAtomGroupLocal
import RegexRel.OneReader.GroupSccNextRankCompose

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open RegexSourceLanguage (Policy)
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

/-- The last local SCC premise is discharged by complete actual atom
execution. The group branch invokes the actual direct child; every other
branch is proved against its source model independently. No parser outcome,
termination of the recursive interpreter, or child value is assumed. -/
theorem sccAtomWithAlt_checked {img : Array String}
    (gate : ParserAtomLeaves.groupCheck img = true) (p : Policy) (input : String)
    (a b c : Val) (rest : List Val)
    (len : (charIndices input).length < 2^64) (scalarFits : input.toList.length+2 < 2^64)
    (bytes : input.utf8ByteSize < 2^64) :
    SccAtomWithAlt img p input (ParserAtomLeaves.leafCfg p.alphabet a b c p.dotMatchesNewline rest) := by
  intro invoke pos fuel bounded enough child
  by_cases group : ∃ e, peek input pos = some e ∧ e.character = '('
  · obtain ⟨e,read,opening⟩ := group
    exact sccAtom_groupLocal gate p input pos a b c rest invoke fuel len scalarFits bytes e read opening enough child
  · have ng : ∀ e, peek input pos = some e → e.character ≠ '(' := by
      intro e read opening
      exact group ⟨e,read,opening⟩
    exact sccAtomNonGroupLocal gate p input a b c rest invoke pos fuel len scalarFits bytes bounded enough ng

/-- Unconditional all-phase local parser SCC refinement for the checked
configuration representation and existing machine-word bounds. One
depth-bounded actual dispatcher executes every parser phase and every
recursive edge; the existential schedule contains only local natural
execution budgets, not semantic answers. Exact AST/cursor on success,
raw source diagnostic with a canonical bounded owner on error. -/
theorem sccRanked_checked_leafCfg {img : Array String}
    (gate : sccCheck img = true) (p : Policy) (word : p.wordMax = Decimal.maximum)
    (input : String) (a b c : Val) (rest : List Val)
    (len : (charIndices input).length < 2^64) (scalarFits : input.toList.length+2 < 2^64)
    (bytes : input.utf8ByteSize < 2^64) :
    let cfg := ParserAtomLeaves.leafCfg p.alphabet a b c p.dotMatchesNewline rest
    ∃ schedule, ∀ id pos, pos ≤ input.toList.length →
      ∀ fuel, 6*(input.toList.length-pos)+3 ≤ fuel →
      SccSiteRefines p input cfg fuel id pos
        (checkedScc img p.maxRepeat schedule (4*input.toList.length+5) id (Owner input pos cfg)) := by
  have atomGate : ParserAtomLeaves.groupCheck img = true := by
    simp only [sccCheck,Bool.and_eq_true] at gate
    exact gate.2
  have clen : input.toList.length < Decimal.bound := by unfold Decimal.bound; omega
  exact sccRanked_checked gate p word input _ (sccAtomWithAlt_checked atomGate p input a b c rest len scalarFits bytes)
    len clen bytes

end RegexRel.OneReader.ParserGroup
