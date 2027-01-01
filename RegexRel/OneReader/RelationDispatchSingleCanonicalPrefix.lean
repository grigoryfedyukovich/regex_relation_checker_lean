import RegexRel.OneReader.RelationDispatchSinglePublicAbsent
import RegexRel.OneReader.RelationDispatchSinglePublicPresent

namespace RegexRel.OneReader.RelationDispatch
open RelationSearch
open RustNfaArena (Nfa NfaWF interpret)
open RustParserRecursive (Parsed)
open RustSearchDriver (Report)
open MatchRelG3RawNfa (NativeConfig)
open ParserOuter (ConfigForm)
open SourceMatch.Size (required)
open SourceMatch.Trust
open RelationFrontend (EmptyReady emptyPrefixCheck emptyPlan operandFuel runEmptyPrefix)
open RelationValidatorCaller (emptyBody emptyCode emptyCapture)
open MatchSizeBuilderCalls (follow)
open TimedWorker (graphReserve)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

/-- Canonical frontend produces the actual graph and the reached continuation
store for the original public Empty entry. It no longer takes a reached
prefix, graph, or parser callback result as an independent witness. -/
theorem empty_canonical_public_prefix {img cfg worker pattern tree n}
    (gate : emptyPrefixCheck img = true)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (member : pattern ∈ texts) (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (sized : required tree.expr cfg.cap.toNat = .ok n)
    (base : World) (form : ConfigForm) (s : Store)
    (extra parse build : Nat) (width : build < 2^128)
    (funded : SourceMatch.Guarded.remaining cfg build = some worker) :
    ∃ pb g t, ∃ wf : NfaWF (graphReserve g) g,
      let plan := emptyPlan pattern pb (operandFuel tree extra)
      let entered := emptyEntered s (.str pattern) (form.packet cfg)
      SourceMatch.Build.run (ArenaPlan.reserve tree) tree = some g ∧ g.states.length = n ∧
      (∀ word, word ∈ (interpret g wf).toMathlib.accepts ↔
        word ∈ RegexSourceLanguage.PatternLanguage cfg.policy pattern.toList) ∧
      EmptyReady entered t pattern cfg form backendReceiver (ParserGroup.modelValue tree.expr)
        (BuilderEntry.encodeNfa g) (form.packet worker) n parse build ∧
      follow (RelationFrontend.world base img cfg form plan parse build) emptyCode RelationFrontend.emptyPCs
        (RelationFrontend.initialEmpty entered cfg form pattern backendReceiver) = some t := by
  obtain ⟨pb,g,t,wf,built,count,lang,ready,ran,_,_⟩ :=
    RelationFrontend.canonicalEmptyPrefix gate texts scope member parsed sized base form
      (emptyEntered s (.str pattern) (form.packet cfg)) backendReceiver extra parse build width funded
  have compiled : compile emptyCapture.text = some emptyCode :=
    ReportHelpers.CheckedBody.compiled (Bool.and_eq_true_iff.mp gate).1
  refine ⟨pb,g,t,wf,built,count,lang,ready,?_⟩
  simpa [runEmptyPrefix,guard,gate,compiled] using ran

end RegexRel.OneReader.RelationDispatch
