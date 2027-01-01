import RegexRel.OneReader.MatchClosedSuccess
import RegexRel.OneReader.MatchGraphWorkerMIR
import RegexRel.OneReader.MatchOutcomeLinked
import RegexRel.OneReader.MatchValidatorTail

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

/-- Closed frontend with the actual two-block dynamic dispatch and entire
50-block MIR worker, not the high-level typed worker evaluator. -/
def closedMIRBase (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build : Nat) : World :=
  installGraphWorkerMIR (installBudget
    (MatchParserRefusal.world (externalWorld parse build) img pb cfg form r enc parse) img cfg form) img samples

def closedMIRWorld (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf : Nat) : World :=
  MatchSizeRefusal.timeoutWorld (closedMIRBase img samples pb cfg form r enc parse build)
    img r enc cfg form sf B R d bf

theorem closedMIRWorld_same {img : Array String} (hop : BuilderDefault.body.check img = true)
    (worker : TimedWorker.check img = true) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf : Nat) :
    closedMIRWorld img samples pb cfg form r enc parse build sf B R d bf =
      closedWorld img samples pb cfg form r enc parse build sf B R d bf := by
  simp only [closedMIRWorld,closedWorld,closedMIRBase,closedBase,installGraphWorkerMIR_exact hop worker]

/-- All successful Match first-party service calls are installed together.
The outcome constructor uses its actual nested BaseReport/assumptions
service. Validation reads the resulting raw report and actual graph. -/
def fullWorld (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf validation vf : Nat) : World :=
  MatchValidatorTail.install
    (installOutcome (closedMIRWorld img samples pb cfg form r enc parse build sf B R d bf)
      img (MatchOutcomeNested.nestedWorld img r enc)) img validation vf

theorem closedMIRWorld_e3 (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf : Nat) :
    MatchValidatorTail.TailE3
      (installOutcome (closedMIRWorld img samples pb cfg form r enc parse build sf B R d bf)
        img (MatchOutcomeNested.nestedWorld img r enc)) := by
  constructor
  · rfl
  · rfl
  · intro s v; rfl
  · intro s v; rfl
  · intro s v; rfl
  · intro s k v
    by_cases h : k = 6
    · subst k; rfl
    by_cases h' : k = 37
    · subst k; rfl
    simp [installOutcome,closedMIRWorld,closedMIRBase,MatchSizeRefusal.timeoutWorld,
      MatchSizeRefusal.sizeWorld,MatchSizeRefusal.installRefusal,MatchSizeRefusal.baseWithZero,
      MatchSizeRefusal.graphDrop,install,installGraphWorkerMIR,installBudget,MatchParserRefusal.world,
      MatchParserRefusal.clock,installUnsupportedCall,installReportErrorLeaves,installReportParser,externalWorld,h,h']

theorem fullWorld_prefix {img : Array String} (hop : BuilderDefault.body.check img = true)
    (worker : TimedWorker.check img = true) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf validation vf : Nat) (s : Store) :
    follow (fullWorld img samples pb cfg form r enc parse build sf B R d bf validation vf)
      MatchRoute.coreCode [0,1,2,5,12,13,15,17,18,19,21,22,24] s =
    follow (closedWorld img samples pb cfg form r enc parse build sf B R d bf)
      MatchRoute.coreCode [0,1,2,5,12,13,15,17,18,19,21,22,24] s := by
  unfold fullWorld
  rw [closedMIRWorld_same hop worker]
  change follow _ _ ([0,1,2,5,12,13,15,17,18,19,21,22] ++ [24]) _ =
    follow _ _ ([0,1,2,5,12,13,15,17,18,19,21,22] ++ [24]) _
  apply follow_congr_before
  intro p member c found t
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [MatchRoute.coreCode] at found <;> subst c <;> rfl

theorem fullOutcome_edge {img : Array String} (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf validation vf : Nat) (s : Store) :
    advance (fullWorld img samples pb cfg form r enc parse build sf B R d bf validation vf)
      MatchRoute.coreCode[24] s =
    advance (installOutcome (closedMIRWorld img samples pb cfg form r enc parse build sf B R d bf)
      img (MatchOutcomeNested.nestedWorld img r enc)) MatchRoute.coreCode[24] s := rfl

end RegexRel.OneReader.MatchSizeBuilderCalls
