import RegexRel.OneReader.MatchClosedWorld

namespace RegexRel.OneReader.MatchSizeBuilderCalls
open ParserOuter TimedWorker
open SourceMatch.Size SourceMatch.Trust BuilderRec BuilderRecRepeat
open RustNfaArena RustNfaCompile
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open MatchSource (Samples)
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-- A closed caller reaches the exact independently computed worker result.
The only legacy record is an internal proof artifact with deliberately
unusable first-party callbacks; execution only uses the closed services. -/
theorem closedFundedTotal {img : Array String} {cfg worker : NativeConfig} {pattern : String}
    {tree : Parsed} {n : Nat}
    (callerGate : MatchRoute.check img = true) (parserGate : parserPublicGate img = true)
    (sizeGate : SizeRec.check img = true) (entryGate : BuilderEntry.check img = true)
    (builderGate : repeatGate img = true) (budgetGate : RemainingBudget.admitted img = true)
    (workerGate : checkNfa img = true)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (member : pattern ∈ texts) (input : String) (subjectMember : input ∈ texts)
    (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (sized : required tree.expr cfg.cap.toNat = .ok n)
    (form : ConfigForm) (s : Store) (samples : Samples) (r : Runtime) (enc : Value → Val)
    (extra parse build : Nat) (width : build < 2^128)
    (funded : SourceMatch.Guarded.remaining cfg build = some worker)
    (owner : s 71 = graphWorkerBackend) :
    ∃ pb g logical out, SourceMatch.Build.run (ArenaPlan.reserve tree) tree = some g ∧
      SourceWorkerContract img cfg pattern input worker.deadline.toNat samples tree g logical out ∧
      executeTightBuilderGraph img (BuilderEntry.encodeNfa g) worker.cap.toNat
        worker.deadline.toNat input samples = some out ∧
      let w := closedWorld img samples pb cfg form r enc parse build (2*sizeOf tree.expr+2) (bodyFuel tree.expr).1
        (bodyFuel tree.expr).2 (plan (ArenaPlan.reserve tree).wordMax tree.expr).depth (3+extra)
      let t := graphWorkerAfter (fundedBefore (clockCalls parse build) s cfg form pattern input tree n build g)
        (form.packet worker) out
      ∀ fuel, run w MatchRoute.coreCode (12+fuel) 0
        (callerInitial s cfg form pattern input graphWorkerReceiver) = run w MatchRoute.coreCode fuel 24 t := by
  obtain ⟨pb,g,logical,out,built,contract,actual,reached⟩ :=
    canonicalFundedTotal callerGate parserGate sizeGate entryGate builderGate budgetGate workerGate
      texts scope member input subjectMember parsed sized (clockCalls parse build) form s samples
      extra build parse rfl width rfl funded owner
  have compiled := callerGate
  simp only [MatchRoute.check,Bool.and_eq_true,decide_eq_true_eq] at compiled
  unfold fundedPrefixRun at reached
  rw [callerGate,compiled.2.1] at reached
  refine ⟨pb,g,logical,out,built,contract,actual,fun fuel => ?_⟩
  have closed := (closedFunded_path img samples pb cfg form r enc parse build (2*sizeOf tree.expr+2)
    (bodyFuel tree.expr).1 (bodyFuel tree.expr).2 (plan (ArenaPlan.reserve tree).wordMax tree.expr).depth
    (3+extra) (callerInitial s cfg form pattern input graphWorkerReceiver)).trans reached
  exact run_resume [1,2,5,12,13,15,17,18,19,21,22] 0 24 fuel closed

end RegexRel.OneReader.MatchSizeBuilderCalls
