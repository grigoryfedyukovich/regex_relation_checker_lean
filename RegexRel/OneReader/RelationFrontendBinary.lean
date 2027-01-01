import RegexRel.OneReader.RelationFrontendBinaryParse
import RegexRel.OneReader.RelationFrontendBinaryBuild
import RegexRel.OneReader.RelationFrontendEmpty

/-! Canonical funded binary relation frontend: both independently
confirmed source-language graphs reach the actual worker call with their
original forward owner paths and one remaining-budget value. The first
query gate, both parse and size calls, both graph builds, timer and option
switch all run on the pinned caller. -/
namespace RegexRel.OneReader.RelationFrontend

open ParserOuter
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Nfa NfaWF interpret Resources)
open RustSearchMachine (ProductQuery)
open TimedWorker (canonicalGraph graphReserve)
open SourceMatch.Size (required)
open SourceMatch.Trust
open MatchSizeBuilderCalls (checkedBudgetRaw_exact follow run_resume)
open RelationValidatorCaller (binaryBody binaryCapture binaryCode)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def binaryPrefixCheck (image : Array String) : Bool :=
  binaryBody.check image && childCheck image

def binaryPCs : List Nat := [0,2,3,9,10,11,14,21,23,30,31,33,35,37,39,40,41,42,44,45]

def runBinaryPrefix (image : Array String) (base : World) (cfg : NativeConfig) (form : ConfigForm)
    (p : FrontendPlan) (parse build : Nat) (s : Store) (q : ProductQuery)
    (left right : String) (backend : Val) : Option Store := do
  guard (binaryPrefixCheck image)
  let code ← compile binaryCapture.text
  follow (world base image cfg form p parse build) code binaryPCs (initialBinary s cfg form q left right backend)

theorem runBinaryPrefix_denied {image base cfg form p parse build s q left right backend}
    (bad : binaryPrefixCheck image = false) :
    runBinaryPrefix image base cfg form p parse build s q left right backend = none := by
  simp [runBinaryPrefix,guard,bad]

theorem canonicalBinaryPrefix {image : Array String} {cfg worker : NativeConfig}
    {left right : String} {lt rt : Parsed} {ln rn : Nat}
    (gate : binaryPrefixCheck image = true) (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (leftMember : left ∈ texts) (rightMember : right ∈ texts)
    (leftParsed : SourceMatch.Guarded.parse cfg left = .ok lt)
    (rightParsed : SourceMatch.Guarded.parse cfg right = .ok rt)
    (leftSized : required lt.expr cfg.cap.toNat = .ok ln)
    (rightSized : required rt.expr cfg.cap.toNat = .ok rn)
    (base : World) (form : ConfigForm) (s : Store) (q : ProductQuery) (backend : Val)
    (lextra rextra parse build : Nat) (width : build < 2^128)
    (funded : SourceMatch.Guarded.remaining cfg build = some worker) :
    ∃ lp rp lg rg t, ∃ lwf : NfaWF (graphReserve lg) lg, ∃ rwf : NfaWF (graphReserve rg) rg,
      let plan := binaryPlan left right lp rp (operandFuel lt lextra) (operandFuel rt rextra)
      let w := world base image cfg form plan parse build
      SourceMatch.Build.run (ArenaPlan.reserve lt) lt = some lg ∧
      SourceMatch.Build.run (ArenaPlan.reserve rt) rt = some rg ∧
      lg.states.length = ln ∧ rg.states.length = rn ∧
      (∀ word, word ∈ (interpret lg lwf).toMathlib.accepts ↔
        word ∈ RegexSourceLanguage.PatternLanguage cfg.policy left.toList) ∧
      (∀ word, word ∈ (interpret rg rwf).toMathlib.accepts ↔
        word ∈ RegexSourceLanguage.PatternLanguage cfg.policy right.toList) ∧
      BinaryReady s t q left right cfg form backend (ParserGroup.modelValue lt.expr)
        (ParserGroup.modelValue rt.expr) (BuilderEntry.encodeNfa lg) (BuilderEntry.encodeNfa rg)
        (form.packet worker) ln rn parse build ∧
      runBinaryPrefix image base cfg form plan parse build s q left right backend = some t ∧
      (∀ fuel, run w binaryCode (19+fuel) 0 (initialBinary s cfg form q left right backend) =
        run w binaryCode fuel 45 t) ∧
      assignAll w t binaryCode[45].body = some (binaryWorkerBorrowed t (form.packet worker)) := by
  have checks := childChecks_of_check (Bool.and_eq_true_iff.mp gate).2
  obtain ⟨lp,hpl⟩ := checkedReportParse_accepts checks.parser cfg form texts scope left leftMember lt leftParsed
  obtain ⟨rp,hpr0⟩ := checkedReportParse_accepts checks.parser cfg form texts scope right rightMember rt rightParsed
  have hpr := rightParser_accepts form leftParsed rightParsed hpl hpr0
  obtain ⟨lg,lb,lwf,lreserve,llanguage⟩ := canonicalGraph leftParsed leftSized scope.cap.2
  obtain ⟨rg,rb,rwf,rreserve,rlanguage⟩ := canonicalGraph rightParsed rightSized scope.cap.2
  let lf := operandFuel lt lextra
  let rf := operandFuel rt rextra
  have sl := operand_required checks.size cfg lt lextra ln leftSized
  have sr := operand_required checks.size cfg rt rextra rn rightSized
  have bl := operand_builder leftParsed leftSized scope.cap.2 checks.builderEntry checks.builderBody lextra lb
  have br := operand_builder rightParsed rightSized scope.cap.2 checks.builderEntry checks.builderBody rextra rb
  have budget := checkedBudgetRaw_exact checks.budget cfg form build width
  rw [funded] at budget
  change MatchSizeBuilderCalls.checkedBudgetRaw image cfg form (form.packet cfg) (.nat build) =
    some (some (form.packet worker)) at budget
  let w := world base image cfg form (binaryPlan left right lp rp lf rf) parse build
  have reach : Reaches w binaryCode binaryPCs (initialBinary s cfg form q left right backend)
      (fun t => BinaryReady s t q left right cfg form backend (ParserGroup.modelValue lt.expr)
        (ParserGroup.modelValue rt.expr) (BuilderEntry.encodeNfa lg) (BuilderEntry.encodeNfa rg)
        (form.packet worker) ln rn parse build) := by
    change Reaches w binaryCode ([0,2,3] ++ 9::[10,11,14,21,23,30,31,33,35,37,39,40,41,42,44,45]) _ _
    apply Reaches.splice (binary_start base image cfg form s q left right backend lp rp lf rf parse build)
    intro t kept
    change Reaches w binaryCode ([9,10,11,14,21,23] ++ 30::[31,33,35,37,39,40,41,42,44,45]) t _
    apply Reaches.splice (binary_parse_path base image cfg form s t q left right backend
      (ParserGroup.modelValue lt.expr) (ParserGroup.modelValue rt.expr) lp rp lf rf parse build kept hpl hpr)
    intro u parsed
    exact binary_build_path base image cfg form s u q left right backend (ParserGroup.modelValue lt.expr)
      (ParserGroup.modelValue rt.expr) (BuilderEntry.encodeNfa lg) (BuilderEntry.encodeNfa rg)
      (form.packet worker) lp rp lf rf ln rn parse build parsed sl sr bl br budget
  obtain ⟨t,followed,ready⟩ := reach
  have ltight : NfaWF (graphReserve lg) lg := lreserve.symm ▸ lwf
  have rtight : NfaWF (graphReserve rg) rg := rreserve.symm ▸ rwf
  have compiled : compile binaryCapture.text = some binaryCode :=
    ReportHelpers.CheckedBody.compiled (Bool.and_eq_true_iff.mp gate).1
  refine ⟨lp,rp,lg,rg,t,ltight,rtight,lb,rb,graph_size leftSized lreserve,graph_size rightSized rreserve,
    llanguage,rlanguage,ready,?_,?_,?_⟩
  · simpa [runBinaryPrefix,guard,gate,compiled,w,lf,rf] using followed
  · intro f
    exact run_resume [2,3,9,10,11,14,21,23,30,31,33,35,37,39,40,41,42,44] 0 45 f followed
  · exact binaryWorkerBorrowed_exact _ _ _ ready.remaining

end RegexRel.OneReader.RelationFrontend
