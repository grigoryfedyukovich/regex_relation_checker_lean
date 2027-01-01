import RegexRel.OneReader.MatchFullStrictReportOutcome
import RegexRel.OneReader.MatchFinalStrictReportWorld
import RegexRel.OneReader.MatchCanonicalFunded
import RegexRel.OneReader.MatchFinalStrictWorld
import RegexRel.OneReader.MatchFullStrictOutcome
import RegexRel.OneReader.MatchValidatorLeafCanonical
namespace RegexRel.OneReader.MatchSizeBuilderCalls
open ParserOuter TimedWorker
open SourceMatch.Size SourceMatch.Trust BuilderRec BuilderRecRepeat
open RustNfaArena RustNfaCompile
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig observedRaw)
open MatchRelA4BaseReport (Runtime Value)
open MatchSource (Samples clock)
open MatchOutcomeCaller MatchValidatorService MatchValidatorTail
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
@[local simp] private theorem setSame (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem setOther (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) : s.set k v j = s j := by simp [Store.set,ne]

theorem closedMIRWorld_strictReport_e3 (img : Array String) (samples : Samples) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf : Nat) :
    MatchValidatorTail.TailE3
      (installOutcome (closedMIRWorld img samples pb cfg form r enc parse build sf B R d bf)
        img (ReportVerdictLeaf.world img r enc)) := by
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

/-- Closure of the canonical funded core, conditional only on the body
captures, independent source preflight and E3 timing/runtime contracts.
The actual source worker, report, validator outcome and all caller return
steps are derived. The caller and all nested reports use the same final
closed service table, with no externally supplied first-party answers. -/
theorem canonicalStrictReportFundedReturns {img : Array String} {cfg worker : NativeConfig} {pattern : String}
    {tree : Parsed} {n : Nat} (gate : FullMatchGates img) (validatorGate : strictCheck img = true)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (member : pattern ∈ texts) (input : String) (subjectMember : input ∈ texts)
    (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (sized : required tree.expr cfg.cap.toNat = .ok n)
    (form : ConfigForm) (s : Store) (samples : Samples) (r : Runtime) (enc : Value → Val)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (metadata : ReportBackendMetadata.Gates img) (metaFits : ReportBackendMetadata.Fits r enc)
    (extra parse build validation : Nat) (width : ∀ i, parse+build+clock samples i+validation < 2^128)
    (funded : SourceMatch.Guarded.remaining cfg build = some worker)
    (owner : s 71 = graphWorkerBackend) :
    ∃ pb g logical out, ∃ (report : Val × ReportDropJournal.Journal) (vf : Nat),
      SourceWorkerContract img cfg pattern input worker.deadline.toNat samples tree g logical out ∧
      Returns (finalStrictReportWorld img samples pb cfg form r enc parse build (2*sizeOf tree.expr+2)
        (bodyFuel tree.expr).1 (bodyFuel tree.expr).2 (plan (ArenaPlan.reserve tree).wordMax tree.expr).depth
        (3+extra) validation vf) MatchRoute.coreCode 0
        (callerInitial s cfg form pattern input graphWorkerReceiver)
        (fun t => t 0 = .node "Ok" [finalReport r enc cfg g input out parse build validation] ∧
          t 37 = .released ∧ t 6 = .released ∧
          t 73 = afterOwners (s 73) (BuilderEntry.encodeNfa g) (ParserGroup.modelValue tree.expr) ∧
          t 70 = form.packet cfg ∧ t 74 = ReportDropJournal.asValue report.2 ∧
          t 94 = graphWorkerJournal out ∧
          t 95 = appendRetirement (s 95) (finalRetirement cfg g input out parse build)) := by
  let sf := 2*sizeOf tree.expr+2
  let B := (bodyFuel tree.expr).1
  let R := (bodyFuel tree.expr).2
  let d := (plan (ArenaPlan.reserve tree).wordMax tree.expr).depth
  let bf := 3+extra
  have wb : ∀ i, parse+build+clock samples i < 2^128 := by intro i; have := width i; omega
  obtain ⟨pb,g,logical,out,report,contract,reportEq,resume⟩ := strictReportFullOutcomePrefix
    gate.caller gate.parser gate.size gate.builderEntry gate.builderBody gate.budget gate.workerMethods
    gate.defaultBody gate.workerBody gate.report gate.assumptions metadata texts scope member input subjectMember
    parsed sized form s samples r enc runtime metaFits (strictCheck_parts validatorGate).2.1 extra parse build wb funded owner
  let p : MatchReport.Parameters := ⟨cfg.settings,g.states.length,parse,build⟩
  have time : out.report.analysis = clock samples logical.polls := by
    rw [contract.2.2.2.2.1]; rfl
  have extract : out.report.extraction = 0 := by rw [contract.2.2.2.2.1]; rfl
  have fit : (MatchReport.afterCheck p input out.report validation).total < 2^128 := by
    by_cases claims : (MatchReport.claim out.report.code).isSome = true
    · simp [MatchReport.afterCheck,claims,MatchReport.assemble,p,MatchReport.commitCheck,
        MatchReport.baseReport,MatchReport.basePhases,MatchJSON.sum,time,extract]
      exact width logical.polls
    · simp [MatchReport.afterCheck,claims,MatchReport.assemble,p,MatchReport.baseReport,
        MatchReport.basePhases,MatchJSON.sum,time,extract]
      exact wb logical.polls
  obtain ⟨hit,vf,_,_,validated⟩ := canonical_source_invoke_strict validatorGate gate.replay gate.refresh gate.typedRefresh
    parsed sized scope.cap.2 contract r enc p validation fit
  let before := successfulStore s cfg worker form pattern input tree n parse build g out
  let t := outcomeAfter before report
  obtain ⟨_,_,_,graph,subject,_,config,_,_,log,journal,expr,retirement⟩ :=
    successfulStore_fields s cfg worker form pattern input tree n parse build g out
  have actual : invokeStrict img validation (t 55) (t 37) input vf =
      some (.node "Ok" [.node "()" []],finalReport r enc cfg g input out parse build validation,
        finalRetirement cfg g input out parse build) := by
    have value := validated 0
    simp only [Nat.add_zero] at value
    simpa [t,before,outcomeAfter,outcomeFrame,reportEq,graph,p,finalReport,finalRetirement] using value
  have inputEq : t 2 = .str input := by simp [t,before,outcomeAfter,outcomeFrame,subject]
  let base := installOutcome (closedMIRWorld img samples pb cfg form r enc parse build sf B R d bf)
    img (ReportVerdictLeaf.world img r enc)
  have tail := strict_success_returns_reportJournal base img validation vf
    (closedMIRWorld_strictReport_e3 img samples pb cfg form r enc parse build sf B R d bf)
    t input (finalReport r enc cfg g input out parse build validation)
    (finalRetirement cfg g input out parse build) inputEq actual
  obtain ⟨fuel,last,post,ran⟩ := tail
  refine ⟨pb,g,logical,out,report,vf,contract,13+fuel,last,?_,fun k => ?_⟩
  · simpa [t,before,outcomeAfter,outcomeFrame,graph,config,log,journal,expr,retirement] using post
  · rw [finalStrictReportWorld_same gate.defaultBody gate.workerBody gate.unsupported gate.refusal gate.assumptions
      samples pb cfg form r enc runtime]
    rw [show 13+fuel+k = 13+(fuel+k) by omega,resume validation vf (fuel+k)]
    exact ran k

/-- The actual public Match entry returns the validated independent report
on the funded canonical branch. This is a value-level source execution
theorem, not a claim about native allocation cuts or the CLI. -/
theorem finalPublicStrictReportFunded {img : Array String} {cfg worker : NativeConfig} {tree : Parsed} {n : Nat}
    (gate : FullMatchGates img) (validatorGate : strictCheck img = true) (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (pattern input : String) (member : pattern ∈ texts) (subjectMember : input ∈ texts)
    (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (sized : required tree.expr cfg.cap.toNat = .ok n)
    (form : ConfigForm) (s : Store) (samples : Samples) (r : Runtime) (enc : Value → Val)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (metadata : ReportBackendMetadata.Gates img) (metaFits : ReportBackendMetadata.Fits r enc)
    (extra parse build validation : Nat) (width : ∀ i, parse+build+clock samples i+validation < 2^128)
    (funded : SourceMatch.Guarded.remaining cfg build = some worker) :
    ∃ pb g logical out, ∃ report : Val × ReportDropJournal.Journal, ∃ vf fuel obs,
      SourceWorkerContract img cfg pattern input worker.deadline.toNat samples tree g logical out ∧
      obs.result = .node "Ok" [finalReport r enc cfg g input out parse build validation] ∧
      obs.callerDrops = afterOwners (s 73) (BuilderEntry.encodeNfa g) (ParserGroup.modelValue tree.expr) ∧
      obs.reportDrops = ReportDropJournal.asValue report.2 ∧
      obs.worker = graphWorkerJournal out ∧
      obs.validationDrops = appendRetirement (s 95) (finalRetirement cfg g input out parse build) ∧
      ∀ k, MatchCheckedEntry.runPublic img (finalStrictReportWorld img samples pb cfg form r enc parse build
        (2*sizeOf tree.expr+2) (bodyFuel tree.expr).1 (bodyFuel tree.expr).2
        (plan (ArenaPlan.reserve tree).wordMax tree.expr).depth (3+extra) validation vf)
        s (.str pattern) (.str input) (form.packet cfg) (fuel+k) = some obs := by
  let t := MatchCheckedEntry.entered s (.str pattern) (.str input) (form.packet cfg)
  have fields := MatchCheckedEntry.promotion_seed s (.str pattern) (.str input) (form.packet cfg)
  have owner : t 71 = graphWorkerBackend := fields.1
  obtain ⟨pb,g,logical,out,report,vf,contract,body⟩ :=
    canonicalStrictReportFundedReturns gate validatorGate texts scope member input subjectMember parsed sized form t samples r enc
      runtime metadata metaFits extra parse build validation width funded owner
  obtain ⟨fuel,last,post,ran⟩ := MatchCheckedEntry.returns_public gate.caller gate.promoted _ s
    (.str pattern) (.str input) (form.packet cfg) _ body
  refine ⟨pb,g,logical,out,report,vf,fuel,MatchCheckedEntry.observe last,contract,post.1,?_,
    post.2.2.2.2.2.1, post.2.2.2.2.2.2.1,?_,ran⟩
  · exact post.2.2.2.1.trans (congrArg (fun x => afterOwners x (BuilderEntry.encodeNfa g)
      (ParserGroup.modelValue tree.expr)) fields.2.2.1)
  · exact post.2.2.2.2.2.2.2.trans (congrArg (fun x => appendRetirement x
      (finalRetirement cfg g input out parse build)) fields.2.2.2.2)

end RegexRel.OneReader.MatchSizeBuilderCalls
