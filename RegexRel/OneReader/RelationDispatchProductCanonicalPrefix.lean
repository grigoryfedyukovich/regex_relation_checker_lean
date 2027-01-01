import RegexRel.OneReader.RelationDispatchProductModeledWorker
import RegexRel.OneReader.RelationDispatchPrefixJoin
import RegexRel.OneReader.RelationFrontendBinary

namespace RegexRel.OneReader.RelationDispatch
open ParserOuter
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Nfa NfaWF interpret)
open RustSearchMachine (ProductQuery)
open TimedWorker (graphReserve)
open SourceMatch.Size (required)
open SourceMatch.Trust
open MatchSizeBuilderCalls (follow)
open RelationFrontend (FrontendPlan BinaryReady binaryPrefixCheck binaryPCs)
open RelationValidatorCaller (binaryBody binaryCapture binaryCode)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

theorem binaryEntered_receiver (s : Store) (q : ProductQuery) (l r : String) (cfg : NativeConfig) (form : ConfigForm) :
    (binaryEntered s (RelationValidator.queryValue q) (.str l) (.str r) (form.packet cfg)) backendOwner = backendValue := by
  simp [binaryEntered,binaryEntryFrame,backendOwner,Store.set]

/-- Directly from the canonical source parser, required sizing, builder,
and computed remaining-budget facts, obtain the exact live product
caller and actual followed prefix of the original core body. -/
theorem canonicalBinaryPublicPrefix {image : Array String} {cfg worker : NativeConfig}
    {left right : String} {lt rt : Parsed} {ln rn : Nat}
    (gate : binaryPrefixCheck image = true) (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (leftMember : left ∈ texts) (rightMember : right ∈ texts)
    (leftParsed : SourceMatch.Guarded.parse cfg left = .ok lt)
    (rightParsed : SourceMatch.Guarded.parse cfg right = .ok rt)
    (leftSized : required lt.expr cfg.cap.toNat = .ok ln)
    (rightSized : required rt.expr cfg.cap.toNat = .ok rn)
    (base : World) (form : ConfigForm) (s : Store) (q : ProductQuery)
    (lextra rextra parse build : Nat) (width : build < 2^128)
    (funded : SourceMatch.Guarded.remaining cfg build = some worker) :
    ∃ plan lg rg t, ∃ lwf : NfaWF (graphReserve lg) lg, ∃ rwf : NfaWF (graphReserve rg) rg,
      let entered := binaryEntered s (RelationValidator.queryValue q) (.str left) (.str right) (form.packet cfg)
      SourceMatch.Build.run (ArenaPlan.reserve lt) lt = some lg ∧
      SourceMatch.Build.run (ArenaPlan.reserve rt) rt = some rg ∧
      lg.states.length = ln ∧ rg.states.length = rn ∧
      (∀ word, word ∈ (interpret lg lwf).toMathlib.accepts ↔
        word ∈ RegexSourceLanguage.PatternLanguage cfg.policy left.toList) ∧
      (∀ word, word ∈ (interpret rg rwf).toMathlib.accepts ↔
        word ∈ RegexSourceLanguage.PatternLanguage cfg.policy right.toList) ∧
      BinaryReady entered t q left right cfg form backendReceiver (ParserGroup.modelValue lt.expr)
        (ParserGroup.modelValue rt.expr) (BuilderEntry.encodeNfa lg) (BuilderEntry.encodeNfa rg)
        (form.packet worker) ln rn parse build ∧
      follow (RelationFrontend.world base image cfg form plan parse build) binaryCode binaryPCs
        (RelationFrontend.initialBinary entered cfg form q left right backendReceiver) = some t := by
  let entered := binaryEntered s (RelationValidator.queryValue q) (.str left) (.str right) (form.packet cfg)
  obtain ⟨lp,rp,lg,rg,t,lwf,rwf,lb,rb,ls,rs,ll,rl,ready,reached,_,_⟩ :=
    RelationFrontend.canonicalBinaryPrefix gate texts scope leftMember rightMember leftParsed rightParsed leftSized rightSized
      base form entered q backendReceiver lextra rextra parse build width funded
  let plan := RelationFrontend.binaryPlan left right lp rp
    (RelationFrontend.operandFuel lt lextra) (RelationFrontend.operandFuel rt rextra)
  have compiled : compile binaryCapture.text = some binaryCode :=
    ReportHelpers.CheckedBody.compiled (Bool.and_eq_true_iff.mp gate).1
  refine ⟨plan,lg,rg,t,lwf,rwf,lb,rb,ls,rs,ll,rl,ready,?_⟩
  simpa [RelationFrontend.runBinaryPrefix,guard,gate,compiled,plan,entered] using reached

end RegexRel.OneReader.RelationDispatch
