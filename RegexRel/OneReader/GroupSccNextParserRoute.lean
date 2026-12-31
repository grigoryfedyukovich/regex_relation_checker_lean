import RegexRel.OneReader.GroupSccNextParserPublic

namespace RegexRel.OneReader.ParserOuter
open RustParserStream
open MatchRelG3RawNfa (NativeConfig)
open SourceMatch
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

/-- Fuel for the complete captured public parser. This contains no model
AST, error, callback result, or resource success witness. -/
structure PublicParserBudget where
  schedule : ParserGroup.SccBudgetSchedule
  projection : Nat
  anchorBlocks : Nat
  anchorDepth : Nat
  innerBlocks : Nat
  guardBlocks : Nat
  outerBlocks : Nat

def parserPublicGate (img : Array String) : Bool :=
  parseGate img && innerGate img && ParserGroup.sccCheck img &&
    AnchorReader.validateCheck img && AnchorReader.nestedCheck img &&
    FrontendErrors.newCheck img && FrontendErrors.unsupportedCheck img

/-- One executable entry for release linkage. Unlike the local
conditional runParse helper, every parser capture is gated before
execution, even when a nesting refusal would not reach one of them. -/
def checkedRankedPublic (img : Array String) (budget : PublicParserBudget)
    (cfg : NativeConfig) (input : String) (rest : List Val := []) : Option Val :=
  if parserPublicGate img then
    runParse img budget.guardBlocks budget.outerBlocks
      (innerValue img budget.innerBlocks
        (rankedAlt img cfg.policy budget.schedule (4*input.toList.length+5))
        (runAnchorValue img budget.projection budget.anchorBlocks budget.anchorDepth))
      input (nativeParserCfg cfg rest)
  else none

/-- The complete parser result used by later release linkage is the full
public AST or exact final diagnostic, not an existential supplied result
from an assumed successful parser. Only the explicit natural budgets are
chosen, and every instruction result comes from the actual evaluator. -/
theorem checkedRankedPublic_exact {img : Array String} (gate : parserPublicGate img = true)
    (cfg : NativeConfig) (input : String) (rest : List Val)
    (len : (charIndices input).length < 2^64) (scalarFits : input.toList.length+2 < 2^64)
    (bytes : input.utf8ByteSize < 2^64) :
    ∃ budget, checkedRankedPublic img budget cfg input rest =
      some (publicParserValue (Guarded.parse cfg input)) := by
  have checks := gate
  simp only [parserPublicGate,Bool.and_eq_true] at checks
  obtain ⟨⟨⟨⟨⟨⟨parseOK,innerOK⟩,sccOK⟩,anchorOK⟩,nestedOK⟩,newOK⟩,unsupportedOK⟩ := checks
  obtain ⟨schedule,pf,ab,ad,inf,gf,ran⟩ :=
    rankedPublic_exact parseOK innerOK sccOK anchorOK nestedOK newOK unsupportedOK
      cfg input rest len scalarFits bytes
  obtain ⟨ofuel,run⟩ := ran 0
  exact ⟨⟨schedule,pf,ab,ad,inf,gf,ofuel⟩,by simpa [checkedRankedPublic,gate] using run 0⟩

theorem checkedRankedPublic_refused {img : Array String} (bad : parserPublicGate img = false)
    (budget : PublicParserBudget) (cfg : NativeConfig) (input : String) (rest : List Val) :
    checkedRankedPublic img budget cfg input rest = none := by simp [checkedRankedPublic,bad]

end RegexRel.OneReader.ParserOuter
