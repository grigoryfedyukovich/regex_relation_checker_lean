import RegexRel.OneReader.MatchFullWorld

namespace RegexRel.OneReader.MatchSizeBuilderCalls
open ParserOuter TimedWorker
open SourceMatch.Size SourceMatch.Trust BuilderRec BuilderRecRepeat
open RustNfaArena RustNfaCompile
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig observedRaw)
open MatchRelA4BaseReport (Runtime Value)
open MatchSource (Samples clock)
open MatchOutcomeCaller
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
@[local simp] private theorem setSame (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem setOther (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) : s.set k v j = s j := by simp [Store.set,ne]

def successfulStore (s : Store) (cfg worker : NativeConfig) (form : ConfigForm)
    (pattern input : String) (tree : Parsed) (n parse build : Nat) (g : Nfa) (out : Output) : Store :=
  graphWorkerAfter (fundedBefore (clockCalls parse build) s cfg form pattern input tree n build g)
    (form.packet worker) out

theorem successfulStore_fields (s : Store) (cfg worker : NativeConfig) (form : ConfigForm)
    (pattern input : String) (tree : Parsed) (n parse build : Nat) (g : Nfa) (out : Output) :
    let t := successfulStore s cfg worker form pattern input tree n parse build g out
    t 3 = .ref 70 [] ∧ t 4 = graphWorkerReceiver ∧ t 71 = s 71 ∧
    t 37 = BuilderEntry.encodeNfa g ∧ t 2 = .str input ∧ t 51 = BaseReport.outcomeValue out.report ∧
    t 70 = form.packet cfg ∧ t 22 = .nat parse ∧ t 39 = .nat build ∧
    t 73 = s 73 ∧ t 94 = graphWorkerJournal out ∧ t 6 = ParserGroup.modelValue tree.expr ∧ t 95 = s 95 := by
  simp [successfulStore,graphWorkerAfter,graphWorkerFrame,fundedBefore,afterBudget,budgetBranchStore,
    budgetAfter,buildElapsedAfter,buildElapsedFrame,builderAfter,builderFrame,builtBefore,afterSize,
    requiredAfter,requiredFrame,beforeSize,sizeStart,timedAt,acceptedAt,parsedAt,started,callerInitial,
    MatchRoute.initial,clockCalls]

/-- Original Match caller, actual parser/size/build/remaining-budget, actual
50-block MIR worker plus its two-block dispatch, and actual nested report
construction. The ordinary numeric-fuel interpreter reaches the real
validator boundary with a complete, independently proved report. -/
theorem fullOutcomePrefix {img : Array String} {cfg worker : NativeConfig} {pattern : String}
    {tree : Parsed} {n : Nat}
    (callerGate : MatchRoute.check img = true) (parserGate : parserPublicGate img = true)
    (sizeGate : SizeRec.check img = true) (entryGate : BuilderEntry.check img = true)
    (builderGate : repeatGate img = true) (budgetGate : RemainingBudget.admitted img = true)
    (workerGate : checkNfa img = true) (hopGate : BuilderDefault.body.check img = true)
    (workerBody : TimedWorker.check img = true) (reportGate : MatchOutcome.admitted img = true)
    (assumptions : ReportAssumptions.gate img = true)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (member : pattern ∈ texts) (input : String) (subjectMember : input ∈ texts)
    (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (sized : required tree.expr cfg.cap.toNat = .ok n)
    (form : ConfigForm) (s : Store) (samples : Samples) (r : Runtime) (enc : Value → Val)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (extra parse build : Nat) (width : ∀ i, parse+build+clock samples i < 2^128)
    (funded : SourceMatch.Guarded.remaining cfg build = some worker)
    (owner : s 71 = graphWorkerBackend) :
    ∃ pb g logical out, ∃ report : Val × ReportDropJournal.Journal, SourceWorkerContract img cfg pattern input worker.deadline.toNat samples tree g logical out ∧
      report.1 = BaseReport.encodeRecord r enc .«match» none
        (MatchReport.fromOutcome ⟨cfg.settings,g.states.length,parse,build⟩ input out.report) ∧
      ∀ validation vf,
      let w := fullWorld img samples pb cfg form r enc parse build (2*sizeOf tree.expr+2) (bodyFuel tree.expr).1
        (bodyFuel tree.expr).2 (plan (ArenaPlan.reserve tree).wordMax tree.expr).depth (3+extra) validation vf
      let t := outcomeAfter (successfulStore s cfg worker form pattern input tree n parse build g out) report
      ∀ fuel, run w MatchRoute.coreCode (13+fuel) 0
        (callerInitial s cfg form pattern input graphWorkerReceiver) = run w MatchRoute.coreCode fuel 25 t := by
  let sf := 2*sizeOf tree.expr+2
  let B := (bodyFuel tree.expr).1
  let R := (bodyFuel tree.expr).2
  let d := (plan (ArenaPlan.reserve tree).wordMax tree.expr).depth
  let bf := 3+extra
  have bwidth : build < 2^128 := by have := width 0; omega
  obtain ⟨pb,g,logical,out,built,contract,actual,reached⟩ :=
    canonicalFundedTotal callerGate parserGate sizeGate entryGate builderGate budgetGate workerGate
      texts scope member input subjectMember parsed sized (clockCalls parse build) form s samples
      extra build parse rfl bwidth rfl funded owner
  let t := successfulStore s cfg worker form pattern input tree n parse build g out
  let before := callerInitial s cfg form pattern input graphWorkerReceiver
  have compiled := callerGate
  simp only [MatchRoute.check,Bool.and_eq_true,decide_eq_true_eq] at compiled
  unfold fundedPrefixRun at reached
  rw [callerGate,compiled.2.1] at reached
  obtain ⟨g',built',wf,reserve,_⟩ := canonicalGraph parsed sized scope.cap.2
  have eq : g' = g := Option.some.inj (built'.symm.trans built)
  subst g'
  have wf' : NfaWF (graphReserve g) g := by rw [reserve]; exact wf
  have total : parse+build+out.report.analysis+out.report.extraction < 2^128 := by
    rw [contract.2.2.2.2.1]
    change parse+build+clock samples logical.polls+0 < 2^128
    simpa using width logical.polls
  obtain ⟨ref,recv,own,graph,subject,raw,config,p,b,_⟩ := successfulStore_fields s cfg worker form pattern input tree n parse build g out
  obtain ⟨report,step,model⟩ := outcome_edge_exists
    (w:=closedMIRWorld img samples pb cfg form r enc parse build sf B R d bf) reportGate assumptions
    r enc g input out.report cfg form parse build wf' total runtime ref recv (own.trans owner) graph subject raw config p b
  refine ⟨pb,g,logical,out,report,contract,model,fun validation vf fuel => ?_⟩
  let w := fullWorld img samples pb cfg form r enc parse build sf B R d bf validation vf
  have path := (fullWorld_prefix hopGate workerBody samples pb cfg form r enc parse build sf B R d bf validation vf before).trans
    ((closedFunded_path img samples pb cfg form r enc parse build sf B R d bf before).trans reached)
  have resume (fuel : Nat) : run w MatchRoute.coreCode (12+fuel) 0 before = run w MatchRoute.coreCode fuel 24 t :=
    run_resume [1,2,5,12,13,15,17,18,19,21,22] 0 24 fuel path
  have actualStep : advance w MatchRoute.coreCode[24] t = some (25,outcomeAfter t report) :=
    (fullOutcome_edge samples pb cfg form r enc parse build sf B R d bf validation vf t).trans step
  rw [show 13+fuel = 12+(fuel+1) by omega,resume,run_advance (by rfl) actualStep fuel]

end RegexRel.OneReader.MatchSizeBuilderCalls
