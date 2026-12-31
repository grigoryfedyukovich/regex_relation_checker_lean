import RegexRel.OneReader.WorkerGraphFrontend
import RegexRel.OneReader.BudgetedEntry

/-! Connect the actual two-stage timed frontend to the actual captured
remaining_budget call after construction. The worker takes ONLY the narrowed
config value returned by that call; the report-side settings and both
frontend elapsed observations keep their original values. -/
namespace RegexRel.OneReader.TimedWorker
open MatchRelG3RawNfa (NativeConfig observedRaw)
open MatchJSON (Settings)
open SourceMatch.Trust
open SourceMatch.Size
open RustNfaArena (Nfa NfaWF Resources)
open RustPublicParsedMatch (sourceWord)
open ParserOuter
open MatchSource (Samples clock)
open RustParserRecursive (Parsed)
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

/-- `none` means interpreter refusal; `some none` is a genuine Rust
budget exhaustion. A successful worker settings packet is decoded rather
than recomputed from the supplied mathematical configuration. -/
def checkedRemaining (img : Array String) (cfg : NativeConfig) (buildMs : Nat) : Option (Option Settings) := do
  let answer ← BudgetedEntry.callback img cfg.ciExit (BaseReport.configValue cfg.settings) (.nat buildMs)
  match answer with
  | none => return none
  | some raw => return some (← BaseReport.configModel raw)

theorem checkedRemaining_exact {img : Array String} (gate : RemainingBudget.admitted img = true)
    (cfg : NativeConfig) (buildMs : Nat) (valid : buildMs < 2^128) :
    checkedRemaining img cfg buildMs = some ((SourceMatch.Guarded.remaining cfg buildMs).map NativeConfig.settings) := by
  unfold checkedRemaining
  rw [BudgetedEntry.exact gate cfg buildMs valid]
  cases h : SourceMatch.Guarded.remaining cfg buildMs <;> simp [bind,Option.bind,pure,BaseReport.configModel_value]

structure FrontendTimes where
  parsingMs : Nat
  buildMs : Nat

/-- Refusal reports retain original timing/configuration fields. The
successful stage retains exact worker output, and distinct worker/public
settings. Report construction and witness validation are not performed here. -/
inductive BudgetedFrontendResult where
  | parserError (diagnostic : Val)
  | sizeError (why : Refusal) (parsingMs : Nat) (original : Settings)
  | buildTimeout (raw : Val) (states : Nat) (times : FrontendTimes) (original : Settings)
  | searched (raw : Val) (output : Output) (times : FrontendTimes) (worker original : Settings)

def finishBudgetedFrontend (img : Array String) (cfg : NativeConfig) (subject : String)
    (times : FrontendTimes) (samples : Samples) : RankedFrontend.Result → Option BudgetedFrontendResult
  | .parserError e => some (.parserError e)
  | .sizeError why => some (.sizeError why times.parsingMs cfg.settings)
  | .built raw => do
      let funding ← checkedRemaining img cfg times.buildMs
      match funding with
      | none =>
        let decoded ← decodeBuilderGraph raw
        let graph ← checkedBuilderGraph (graphReserve decoded) decoded.states.length raw
        return .buildTimeout raw graph.states.length times cfg.settings
      | some settings =>
        let out ← executeTightBuilderGraph img raw settings.cap settings.timeout subject samples
        return .searched raw out times settings cfg.settings

def runBudgetedFrontend (img : Array String) (budget : FrontendWorkerBudget)
    (cfg : NativeConfig) (pattern subject : String) (times : FrontendTimes) (samples : Samples) : Option BudgetedFrontendResult :=
  (RankedFrontend.run img budget.parser cfg pattern [] budget.sizeFuel budget.bodyFuel budget.repeatFuel
    budget.depth budget.entryFuel).bind (finishBudgetedFrontend img cfg subject times samples)

/-- All non-deadline settings are preserved by the actual captured budget
call. Only build elapsed milliseconds are subtracted; parsing time is not
subtracted from the worker's deadline. -/
theorem remainingSettings_narrow {cfg w : NativeConfig} {buildMs : Nat}
    (funded : SourceMatch.Guarded.remaining cfg buildMs = some w) :
    w.settings = {cfg.settings with timeout := cfg.deadline.toNat-buildMs} ∧
      w.settings.cap = cfg.cap.toNat ∧ w.settings.timeout = cfg.deadline.toNat-buildMs ∧
      ∀ elapsed, 0 < w.settings.timeout ∧
        (elapsed < w.settings.timeout ↔ buildMs+elapsed < cfg.deadline.toNat) ∧
        (w.settings.timeout ≤ elapsed ↔ cfg.deadline.toNat ≤ buildMs+elapsed) := by
  obtain ⟨_,deadline,cap,policy,_⟩ := SourceMatch.Guarded.remaining_some funded
  refine ⟨?_,?_,?_,?_⟩
  · simp [NativeConfig.settings,MatchJSON.settings,policy,cap,deadline]
  · exact congrArg UInt64.toNat cap
  · exact deadline
  · intro elapsed
    exact SourceMatch.Guarded.worker_polls funded elapsed

/-- Exact two-stage frontend plus actual `remaining_budget` and compiled
Nfa-method worker. Both parser and size refusals bypass funding entirely;
the late build branch executes the builder and funding but not the worker.
The successful worker receives the decoded narrowed settings. The
original public settings and parsing/build elapsed observations are
retained. Clock observations and numeric evaluator fuel remain explicit. -/
theorem canonicalBudgetedFrontend {img : Array String} (parserGate : parserPublicGate img = true)
    (sizeGate : SizeRec.check img = true) (entryGate : BuilderEntry.check img = true)
    (buildGate : BuilderRecRepeat.repeatGate img = true) (budgetGate : RemainingBudget.admitted img = true)
    (workerGate : checkNfa img = true) (cfg : NativeConfig) (pattern subject : String)
    (times : FrontendTimes) (samples : Samples) (valid : times.buildMs < 2^128)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (patternMember : pattern ∈ texts) (subjectMember : subject ∈ texts) :
    ∃ budget,
      match SourceMatch.Guarded.parse cfg pattern with
      | .error err => runBudgetedFrontend img budget cfg pattern subject times samples =
          some (.parserError (FrontendErrors.encoded err))
      | .ok tree =>
        match required tree.expr cfg.cap.toNat with
        | .error why => runBudgetedFrontend img budget cfg pattern subject times samples =
            some (.sizeError why times.parsingMs cfg.settings)
        | .ok n => ∃ g, SourceMatch.Build.run (ArenaPlan.reserve tree) tree = some g ∧
          graphReserve g = ArenaPlan.reserve tree ∧ g.states.length = n ∧
          match SourceMatch.Guarded.remaining cfg times.buildMs with
          | none => runBudgetedFrontend img budget cfg pattern subject times samples =
              some (.buildTimeout (BuilderEntry.encodeNfa g) n times cfg.settings)
          | some w => ∃ worker out,
              runBudgetedFrontend img budget cfg pattern subject times samples =
                some (.searched (BuilderEntry.encodeNfa g) out times w.settings cfg.settings) ∧
              w.settings = {cfg.settings with timeout := cfg.deadline.toNat-times.buildMs} ∧
              (∀ elapsed, 0 < w.settings.timeout ∧
                (elapsed < w.settings.timeout ↔ times.buildMs+elapsed < cfg.deadline.toNat) ∧
                (w.settings.timeout ≤ elapsed ↔ cfg.deadline.toNat ≤ times.buildMs+elapsed)) ∧
              SourceWorkerContract img cfg pattern subject w.deadline.toNat samples tree g worker out := by
  obtain ⟨pb,sz,B,R,depth,fuel,front⟩ := RankedFrontend.canonical_exact
    parserGate sizeGate entryGate buildGate cfg pattern texts scope patternMember
  let budget : FrontendWorkerBudget := ⟨pb,sz,B,R,depth,fuel⟩
  refine ⟨budget,?_⟩
  have runner : runBudgetedFrontend img budget cfg pattern subject times samples =
      (RankedFrontend.model ArenaPlan.reserve cfg pattern).bind (finishBudgetedFrontend img cfg subject times samples) := by
    unfold runBudgetedFrontend
    exact congrArg (fun front => front.bind (finishBudgetedFrontend img cfg subject times samples)) front
  cases parsed : SourceMatch.Guarded.parse cfg pattern with
  | error err => simpa [RankedFrontend.model,parsed,finishBudgetedFrontend] using runner
  | ok tree =>
    cases sized : required tree.expr cfg.cap.toNat with
    | error why => simpa [RankedFrontend.model,parsed,sized,finishBudgetedFrontend] using runner
    | ok n =>
      obtain ⟨g,built,wf,reserve,meaning⟩ := canonicalGraph parsed sized scope.cap.2
      have rawOK : checkedBuilderGraph (graphReserve g) g.states.length (BuilderEntry.encodeNfa g) = some g := by
        rw [reserve]
        exact checkedBuilderGraph_exact _ _ g wf (Nat.le_refl _)
      have stateCount : g.states.length = n := by
        have count := congrArg Resources.stateSlots reserve
        change g.states.length = RustNfaCompile.stateCost MatchRelG3CliEndpoint.wordMax tree.expr at count
        exact count.trans (required_sound sized).1.symm
      have rawOKn : checkedBuilderGraph (graphReserve g) n (BuilderEntry.encodeNfa g) = some g := stateCount ▸ rawOK
      have ready := checkedRemaining_exact budgetGate cfg times.buildMs valid
      simp only [sized]
      refine ⟨g,built,reserve,stateCount,?_⟩
      cases funded : SourceMatch.Guarded.remaining cfg times.buildMs with
      | none =>
        rw [runner]
        simp [RankedFrontend.model,parsed,sized,built,finishBudgetedFrontend,ready,funded,
          decodeBuilderGraph_exact,rawOKn,stateCount,bind,Option.bind,pure]
      | some w =>
        obtain ⟨narrow,cap,deadline,polls⟩ := remainingSettings_narrow funded
        obtain ⟨_,width,_⟩ := ParserGroup.nativeParserScopeFits cfg texts scope subject subjectMember
        have fits : (sourceWord subject).length < 2^64 := by
          simpa [sourceWord] using (show subject.toList.length < 2^64 by omega)
        obtain ⟨_,worker,out,ran,actual,fields,reads⟩ := executeBuilderGraph_total_decoded workerGate
          (graphReserve g) g.states.length (BuilderEntry.encodeNfa g) g rawOK cfg.cap.toNat w.deadline.toNat subject samples fits
        have actualCall := executeBuilderGraph_checked workerGate (graphReserve g) g.states.length (BuilderEntry.encodeNfa g) g
          rawOK cfg.cap.toNat w.deadline.toNat subject samples
        have real : execute (compiledOps img g g.states.length)
            (ofInvocation (builderInvocation g g.states.length cfg.cap.toNat w.deadline.toNat subject samples)) = some out :=
          actualCall.symm.trans actual
        have ⟨terminal,ordered⟩ := published_time (builderInvocation g g.states.length cfg.cap.toNat w.deadline.toNat subject samples) fields reads
        refine ⟨worker,out,?_,narrow,polls,built,reserve,ran,real,fields,reads,terminal,ordered,?_,?_,?_⟩
        · rw [runner]
          have timeout : w.settings.timeout = w.deadline.toNat := rfl
          simp [RankedFrontend.model,parsed,sized,built,finishBudgetedFrontend,ready,funded,cap,timeout,
            executeTightBuilderGraph_exact,actual,bind,Option.bind,pure]
        · intro answer claim
          rw [fields] at claim
          exact ((RustNfaMatch.match_input_contract wf (Nat.le_refl _) ran).2.2.2.2.2 answer
            ((MatchOrient.nfa_claim worker.stop answer).mp claim)).1.trans (meaning _)
        · rw [fields]; rfl
        · rw [fields]; rfl

end RegexRel.OneReader.TimedWorker
