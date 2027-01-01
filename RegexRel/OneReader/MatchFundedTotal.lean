import RegexRel.OneReader.MatchFundedPrefix
import RegexRel.OneReader.MatchPathRun

namespace RegexRel.OneReader.MatchSizeBuilderCalls
open ParserOuter TimedWorker
open SourceMatch.Size SourceMatch.Trust BuilderRec BuilderRecRepeat
open RustNfaArena RustNfaCompile
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open MatchSource (Samples clock)
open RustPublicParsedMatch (sourceWord)
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-- Successful Match caller reaches bb24 with the exact independently
proved source worker result. Existence of graph, worker, and actual
returned report is derived, not supplied. Both capture admission and the
canonical scope remain explicit; allocation funding and clock services
are still at the value-memory boundary. -/
theorem canonicalFundedTotal {img : Array String} {cfg worker : NativeConfig} {pattern : String}
    {tree : Parsed} {n : Nat}
    (callerGate : MatchRoute.check img = true) (parserGate : parserPublicGate img = true)
    (sizeGate : SizeRec.check img = true) (entryGate : BuilderEntry.check img = true)
    (builderGate : repeatGate img = true) (budgetGate : RemainingBudget.admitted img = true)
    (workerGate : checkNfa img = true)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (member : pattern ∈ texts) (input : String) (subjectMember : input ∈ texts)
    (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (sized : required tree.expr cfg.cap.toNat = .ok n)
    (e : MatchRoute.Calls) (form : ConfigForm) (s : Store) (samples : Samples)
    (extra ms parseMs : Nat) (buildClock : e.buildTime = .nat ms) (width : ms < 2^128)
    (parseClock : e.parseTime = .nat parseMs)
    (funded : SourceMatch.Guarded.remaining cfg ms = some worker)
    (owner : s 71 = graphWorkerBackend) :
    ∃ pb g logical out, SourceMatch.Build.run (ArenaPlan.reserve tree) tree = some g ∧
      SourceWorkerContract img cfg pattern input worker.deadline.toNat samples tree g logical out ∧
      (executeTightBuilderGraph img (BuilderEntry.encodeNfa g) worker.cap.toNat
        worker.deadline.toNat input samples = some out) ∧
      fundedPrefixRun img e samples pb cfg form (2*sizeOf tree.expr+2) (bodyFuel tree.expr).1
        (bodyFuel tree.expr).2 (plan (ArenaPlan.reserve tree).wordMax tree.expr).depth (3+extra)
        s pattern input [0,1,2,5,12,13,15,17,18,19,21,22,24] =
        some (graphWorkerAfter (fundedBefore e s cfg form pattern input tree n ms g)
          (form.packet worker) out) := by
  obtain ⟨pb,joined⟩ := canonicalFundedPrefix callerGate parserGate sizeGate entryGate builderGate budgetGate texts
    scope member parsed sized e form s input samples extra ms buildClock width funded owner
  obtain ⟨_,same⟩ := canonicalBudgetedFrontend parserGate sizeGate entryGate builderGate budgetGate workerGate
    cfg pattern input ⟨parseMs,ms⟩ samples width texts scope member subjectMember
  simp only [parsed,sized,funded] at same
  obtain ⟨g,built,_,_,logical,out,_,_,_,contract⟩ := same
  obtain ⟨_,cap,_,_⟩ := remainingSettings_narrow funded
  have rawOK : checkedBuilderGraph (graphReserve g) g.states.length (BuilderEntry.encodeNfa g) = some g := by
    obtain ⟨g',built',wf,reserve,_⟩ := canonicalGraph parsed sized scope.cap.2
    have eq : g' = g := Option.some.inj (built'.symm.trans built)
    subst g'
    rw [reserve]
    exact checkedBuilderGraph_exact _ _ _ wf (Nat.le_refl _)
  have actual : executeTightBuilderGraph img (BuilderEntry.encodeNfa g) worker.cap.toNat
      worker.deadline.toNat input samples = some out := by
    rw [show worker.cap.toNat = cfg.cap.toNat from cap,executeTightBuilderGraph_exact,
      executeBuilderGraph_checked workerGate _ _ _ _ rawOK]
    exact contract.2.2.2.1
  refine ⟨pb,g,logical,out,built,contract,actual,?_⟩
  rw [joined,built]
  simp [actual]

/-- The same successful checked prefix is a theorem about unrestricted
caller execution: whatever the real continuation does at bb24, after
twelve more blocks of fuel the original entry performs that continuation
on exactly the proved store. No schedule of PCs is supplied to run. -/
theorem fundedRun_resume {img : Array String} {cfg : NativeConfig}
    (gate : MatchRoute.check img = true) (e : MatchRoute.Calls) (samples : Samples)
    (pb : PublicParserBudget) (form : ConfigForm) (sf B R d bf : Nat)
    (s : Store) (pattern input : String) (before : Store)
    (reached : fundedPrefixRun img e samples pb cfg form sf B R d bf s pattern input
      [0,1,2,5,12,13,15,17,18,19,21,22,24] = some before) (fuel : Nat) :
    run (fundedCallerWorld e img samples pb cfg form sf B R d bf) MatchRoute.coreCode (12+fuel)
      0 (callerInitial s cfg form pattern input graphWorkerReceiver) =
    run (fundedCallerWorld e img samples pb cfg form sf B R d bf) MatchRoute.coreCode fuel 24 before := by
  have compiled := gate
  simp only [MatchRoute.check,Bool.and_eq_true,decide_eq_true_eq] at compiled
  unfold fundedPrefixRun at reached
  rw [gate,compiled.2.1] at reached
  change follow _ _ (0::[1,2,5,12,13,15,17,18,19,21,22] ++ [24]) _ = some before at reached
  exact run_resume [1,2,5,12,13,15,17,18,19,21,22] 0 24 fuel reached

end RegexRel.OneReader.MatchSizeBuilderCalls
