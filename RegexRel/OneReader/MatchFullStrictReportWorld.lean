import RegexRel.OneReader.MatchOutcomeVerdictCaller
import RegexRel.OneReader.MatchFullWorld
import RegexRel.OneReader.MatchValidatorLeafTail
namespace RegexRel.OneReader.MatchSizeBuilderCalls
open ParserOuter TimedWorker
open SourceMatch.Size SourceMatch.Trust BuilderRec BuilderRecRepeat
open RustNfaArena RustNfaCompile
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open MatchSource (Samples)
open MatchOutcomeCaller
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

def strictReportFullWorld (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf validation vf : Nat) : World :=
  MatchValidatorTail.installStrict
    (installOutcome (closedMIRWorld img samples pb cfg form r enc parse build sf B R d bf)
      img (ReportVerdictLeaf.world img r enc)) img validation vf

theorem strictReportFullWorld_prefix {img : Array String} (hop : BuilderDefault.body.check img = true)
    (worker : TimedWorker.check img = true) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf validation vf : Nat) (s : Store) :
    follow (strictReportFullWorld img samples pb cfg form r enc parse build sf B R d bf validation vf)
      MatchRoute.coreCode [0,1,2,5,12,13,15,17,18,19,21,22,24] s =
    follow (closedWorld img samples pb cfg form r enc parse build sf B R d bf)
      MatchRoute.coreCode [0,1,2,5,12,13,15,17,18,19,21,22,24] s := by
  unfold strictReportFullWorld
  rw [closedMIRWorld_same hop worker]
  change follow _ _ ([0,1,2,5,12,13,15,17,18,19,21,22] ++ [24]) _ =
    follow _ _ ([0,1,2,5,12,13,15,17,18,19,21,22] ++ [24]) _
  apply follow_congr_before
  intro p member c found t
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [MatchRoute.coreCode] at found <;> subst c <;> rfl

theorem strictReportFullOutcome_edge {img : Array String} (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf validation vf : Nat) (s : Store) :
    advance (strictReportFullWorld img samples pb cfg form r enc parse build sf B R d bf validation vf)
      MatchRoute.coreCode[24] s =
    advance (installOutcome (closedMIRWorld img samples pb cfg form r enc parse build sf B R d bf)
      img (ReportVerdictLeaf.world img r enc)) MatchRoute.coreCode[24] s := rfl

end RegexRel.OneReader.MatchSizeBuilderCalls
