import RegexRel.OneReader.WorkerGraphExecute
import RegexRel.OneReader.RankedFrontendScoped

/-! The complete captured frontend now hands its checked raw Nfa packet to
actual compiled Nfa methods, preserving the independent timed worker model.
No typed graph, accepted parser result, or search outcome is supplied to the
runtime. The external deadline argument is the unspent worker deadline; no
claim about capture of the outer timing subtraction is made here. -/
namespace RegexRel.OneReader.TimedWorker
open RustNfaArena (Nfa NfaWF Resources edgeCount interpret)
open RustNfaCompile (stateCost edgeCost)
open MatchRelG3RawNfa (NativeConfig observedRaw native_parse_sound)
open RustPublicParsedMatch (sourceWord)
open RustParserRecursive (Parsed)
open SourceMatch.Trust
open SourceMatch.Size
open ParserOuter
open MatchSource (Samples clock)
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

/-- Resources are derived from the packet itself; the subsequent decoder
still checks all arena and scratch conditions on that exact packet. -/
def graphReserve (g : Nfa) : Resources :=
  ⟨g.states.length,edgeCount g.states,MatchRelG3CliEndpoint.wordMax⟩

def executeTightBuilderGraph (img : Array String) (raw : Val) (cap deadline : Nat)
    (subject : String) (samples : Samples) : Option Output := do
  let g ← decodeBuilderGraph raw
  executeBuilderGraph img (graphReserve g) g.states.length raw cap deadline subject samples

theorem executeTightBuilderGraph_exact (img : Array String) (g : Nfa) (cap deadline : Nat)
    (subject : String) (samples : Samples) :
    executeTightBuilderGraph img (BuilderEntry.encodeNfa g) cap deadline subject samples =
      executeBuilderGraph img (graphReserve g) g.states.length (BuilderEntry.encodeNfa g) cap deadline subject samples := by
  simp [executeTightBuilderGraph,decodeBuilderGraph_exact]

structure FrontendWorkerBudget where
  parser : PublicParserBudget
  sizeFuel : Nat
  bodyFuel : Nat
  repeatFuel : Nat
  depth : Nat
  entryFuel : Nat

inductive FrontendWorkerResult where
  | parserError (diagnostic : Val)
  | sizeError (why : Refusal)
  | searched (graph : Val) (output : Output)

def runFrontendWorker (img : Array String) (budget : FrontendWorkerBudget)
    (cfg : NativeConfig) (pattern subject : String) (deadline : Nat) (samples : Samples) : Option FrontendWorkerResult := do
  let result ← RankedFrontend.run img budget.parser cfg pattern [] budget.sizeFuel budget.bodyFuel
    budget.repeatFuel budget.depth budget.entryFuel
  match result with
  | .parserError e => return .parserError e
  | .sizeError why => return .sizeError why
  | .built raw =>
    let output ← executeTightBuilderGraph img raw cfg.cap.toNat deadline subject samples
    return .searched raw output

/-- On successful preflight the exact builder reserve equals the reserve
derived from the actual graph value, and the graph language is the old
public source language. Both follow from existing independent compiler
and guarded parser theorems. No success hypothesis on the builder. -/
theorem canonicalGraph {cfg : NativeConfig} {pattern : String} {tree : Parsed} {n : Nat}
    (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (sized : required tree.expr cfg.cap.toNat = .ok n) (small : cfg.cap.toNat ≤ 2^20) :
    ∃ g, SourceMatch.Build.run (ArenaPlan.reserve tree) tree = some g ∧
      ∃ wf : NfaWF (ArenaPlan.reserve tree) g,
        graphReserve g = ArenaPlan.reserve tree ∧
        (∀ word, word ∈ (interpret g wf).toMathlib.accepts ↔
          word ∈ RegexSourceLanguage.PatternLanguage cfg.policy pattern.toList) := by
  have ⟨_,envelope⟩ := BuilderRecRepeat.reserve_fit (BuilderRecRepeat.reserve_small sized small)
  have admitted := BuilderRecRepeat.guarded_admitted parsed
  obtain ⟨g,ran,wf,states,edges,meaning⟩ := RustNfaCompile.from_expr_contract
    (ArenaPlan.reserve tree) tree.expr admitted envelope
  have built : SourceMatch.Build.run (ArenaPlan.reserve tree) tree = some g := by
    rw [SourceMatch.Build.run,SourceMatch.Build.fromExpr_eq]
    exact ran
  have direct : SourceMatch.Parse.run cfg pattern = .ok tree := by
    rw [SourceMatch.Guarded.parse_guarded] at parsed
    split at parsed
    · contradiction
    · exact parsed
  have language := (native_parse_sound cfg pattern tree ((SourceMatch.Parse.run_ok ..).mp direct)).2
  refine ⟨g,built,wf,?_,?_⟩
  · change (⟨g.states.length,edgeCount g.states,MatchRelG3CliEndpoint.wordMax⟩ : Resources) = _
    rw [states,edges]
    rfl
  · intro word
    rw [← FinENFA.accepts_iff_mathlib,meaning,language]

/-- Exact independent observable condition of the successful branch; in
particular both YES and NO claims satisfy the source-language contract and
witness/relationship fields come only from the compiled-method worker. -/
def SourceWorkerContract (img : Array String) (cfg : NativeConfig) (pattern subject : String)
    (deadline : Nat) (samples : Samples) (tree : Parsed) (g : Nfa)
    (worker : RustNfaMatch.Report) (out : Output) : Prop :=
  SourceMatch.Build.run (ArenaPlan.reserve tree) tree = some g ∧
  graphReserve g = ArenaPlan.reserve tree ∧
  RustNfaMatch.run g g.states.length cfg.cap.toNat deadline (clock samples) (sourceWord subject) = some worker ∧
  execute (compiledOps img g g.states.length)
    (ofInvocation (builderInvocation g g.states.length cfg.cap.toNat deadline subject samples)) = some out ∧
  out.report = observedRaw samples subject worker ∧ out.reads = worker.polls + 1 ∧
  out.report.analysis = clock samples worker.polls ∧
  (∀ i < out.reads, clock samples i ≤ out.report.analysis) ∧
  (∀ answer, MatchReport.claim out.report.code = some answer →
    (answer = true ↔ sourceWord subject ∈ RegexSourceLanguage.PatternLanguage cfg.policy pattern.toList)) ∧
  out.report.witness = (if out.report.code = .found then some subject else none) ∧
  out.report.relation = (if out.report.code = .found then some "in_language" else none)

/-- One theorem links the parsed packet, size gate, recursive builder packet,
actual compiled Nfa methods and the independent timed report. The early
error branches stop before the worker; on success neither packet nor search
result is a premise. Numeric evaluator fuel and explicit clocks remain. -/
theorem canonicalFrontendWorker {img : Array String} (parserGate : parserPublicGate img = true)
    (sizeGate : SizeRec.check img = true) (entryGate : BuilderEntry.check img = true)
    (buildGate : BuilderRecRepeat.repeatGate img = true) (workerGate : checkNfa img = true)
    (cfg : NativeConfig) (pattern subject : String) (deadline : Nat) (samples : Samples)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (patternMember : pattern ∈ texts) (subjectMember : subject ∈ texts) :
    ∃ budget,
      match SourceMatch.Guarded.parse cfg pattern with
      | .error err => runFrontendWorker img budget cfg pattern subject deadline samples =
          some (.parserError (FrontendErrors.encoded err))
      | .ok tree =>
        match required tree.expr cfg.cap.toNat with
        | .error why => runFrontendWorker img budget cfg pattern subject deadline samples = some (.sizeError why)
        | .ok _ => ∃ g worker out,
            runFrontendWorker img budget cfg pattern subject deadline samples = some (.searched (BuilderEntry.encodeNfa g) out) ∧
            SourceWorkerContract img cfg pattern subject deadline samples tree g worker out := by
  obtain ⟨pb,sz,B,R,depth,fuel,front⟩ := RankedFrontend.canonical_exact
    parserGate sizeGate entryGate buildGate cfg pattern texts scope patternMember
  let budget : FrontendWorkerBudget := ⟨pb,sz,B,R,depth,fuel⟩
  refine ⟨budget,?_⟩
  have runner : runFrontendWorker img budget cfg pattern subject deadline samples =
      (RankedFrontend.model ArenaPlan.reserve cfg pattern).bind fun result =>
        match result with
        | .parserError e => some (.parserError e)
        | .sizeError why => some (.sizeError why)
        | .built raw => (executeTightBuilderGraph img raw cfg.cap.toNat deadline subject samples).map
          (fun output => .searched raw output) := by
    unfold runFrontendWorker
    change (RankedFrontend.run img pb cfg pattern [] sz B R depth fuel).bind _ = _
    rw [front]
    cases RankedFrontend.model ArenaPlan.reserve cfg pattern with
    | none => rfl
    | some result =>
      cases result with
      | parserError | sizeError => rfl
      | built raw =>
        simp only [Option.bind_some]
        cases h : executeTightBuilderGraph img raw cfg.cap.toNat deadline subject samples <;> simp [bind,Option.bind,pure]
  cases parsed : SourceMatch.Guarded.parse cfg pattern with
  | error err => simpa [RankedFrontend.model,parsed] using runner
  | ok tree =>
    cases sized : required tree.expr cfg.cap.toNat with
    | error why => simpa [RankedFrontend.model,parsed,sized] using runner
    | ok n =>
      obtain ⟨g,built,wf,reserve,meaning⟩ := canonicalGraph parsed sized scope.cap.2
      obtain ⟨_,width,bytes⟩ := ParserGroup.nativeParserScopeFits cfg texts scope subject subjectMember
      have fits : (sourceWord subject).length < 2^64 := by
        simpa [sourceWord] using (show subject.toList.length < 2^64 by omega)
      have sameRaw : checkedBuilderGraph (graphReserve g) g.states.length (BuilderEntry.encodeNfa g) = some g := by
        rw [reserve]
        exact checkedBuilderGraph_exact _ _ g wf (Nat.le_refl _)
      obtain ⟨_,worker,out,ran,actual,fields,reads⟩ := executeBuilderGraph_total_decoded workerGate
        (graphReserve g) g.states.length (BuilderEntry.encodeNfa g) g sameRaw cfg.cap.toNat deadline subject samples fits
      have executed := executeBuilderGraph_checked workerGate (graphReserve g) g.states.length (BuilderEntry.encodeNfa g) g
        sameRaw cfg.cap.toNat deadline subject samples
      have real : execute (compiledOps img g g.states.length)
          (ofInvocation (builderInvocation g g.states.length cfg.cap.toNat deadline subject samples)) = some out :=
        executed.symm.trans actual
      have ⟨time,ordered⟩ := published_time (builderInvocation g g.states.length cfg.cap.toNat deadline subject samples) fields reads
      simp only [sized]
      refine ⟨g,worker,out,?_,built,reserve,ran,real,fields,reads,time,ordered,?_,?_,?_⟩
      · rw [runner]
        simp [RankedFrontend.model,parsed,sized,built,executeTightBuilderGraph_exact,actual]
      · intro answer claim
        rw [fields] at claim
        exact ((RustNfaMatch.match_input_contract wf (Nat.le_refl _) ran).2.2.2.2.2 answer
          ((MatchOrient.nfa_claim worker.stop answer).mp claim)).1.trans (meaning _)
      · rw [fields]; rfl
      · rw [fields]; rfl

end RegexRel.OneReader.TimedWorker
