import RegexRel.OneReader.MatchCanonicalFunded
import RegexRel.OneReader.MatchFinalRefusalPublic

namespace RegexRel.OneReader.MatchSizeBuilderCalls
open ParserOuter TimedWorker
open SourceMatch.Size SourceMatch.Trust BuilderRec BuilderRecRepeat
open RustNfaArena RustNfaCompile
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open MatchSource (Samples clock)
open MatchCheckedEntry MatchValidatorTail
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-- Evaluation fuel bounds, not Rust allocation-success assumptions.
The elapsed validation service is unused on every early-return branch. -/
structure PublicVMPlan where
  parser : PublicParserBudget
  sizeFuel : Nat
  builderFuel : Nat
  repeatFuel : Nat
  depth : Nat
  entryFuel : Nat
  validationMs : Nat
  validationFuel : Nat

def runPlan (img : Array String) (samples : Samples) (cfg : NativeConfig)
    (form : ConfigForm) (r : Runtime) (enc : Value → Val) (parse build : Nat)
    (budget : PublicVMPlan) (s : Store) (pattern input : String) (fuel : Nat) :
    Option MatchCheckedEntry.Observation :=
  runPublic img (finalWorld img samples budget.parser cfg form r enc parse build
    budget.sizeFuel budget.builderFuel budget.repeatFuel budget.depth budget.entryFuel
    budget.validationMs budget.validationFuel)
    s (.str pattern) (.str input) (form.packet cfg) fuel

/-- The independent source branch specification. No model branch success
is an input to runPlan. On the funded branch the source-worker contract
includes the exact source-language YES/NO equivalence and witness. -/
def PublicVMSpec (img : Array String) (samples : Samples) (cfg : NativeConfig)
    (r : Runtime) (enc : Value → Val) (parse build validation : Nat) (s : Store)
    (pattern input : String) (obs : MatchCheckedEntry.Observation) : Prop :=
  match SourceMatch.Guarded.parse cfg pattern with
  | .error e => obs.result = MatchParserRefusal.expected r enc cfg parse e ∧
      obs.callerDrops = s 73 ∧ obs.worker = MatchParserRefusal.noWorker
  | .ok tree =>
    match required tree.expr cfg.cap.toNat with
    | .error why => obs.result = .node "Ok" [MatchSizeRefusal.reportValue r enc cfg why parse] ∧
        obs.callerDrops = MatchRoute.record (s 73) 6 (ParserGroup.modelValue tree.expr) ∧
        obs.reportDrops = BuildRefusal.expectedLog r enc ∧ obs.worker = MatchParserRefusal.noWorker
    | .ok n =>
      match SourceMatch.Guarded.remaining cfg build with
      | none => ∃ g, SourceMatch.Build.run (ArenaPlan.reserve tree) tree = some g ∧
          obs.result = .node "Ok" [MatchSizeRefusal.timeoutReportValue r enc cfg n parse build] ∧
          obs.callerDrops = MatchRoute.record (MatchRoute.record (s 73) 37 (BuilderEntry.encodeNfa g))
            6 (ParserGroup.modelValue tree.expr) ∧ obs.reportDrops = BuildRefusal.expectedLog r enc ∧
          obs.worker = MatchParserRefusal.noWorker
      | some worker => ∃ g logical out, ∃ report : Val × ReportDropJournal.Journal,
          SourceWorkerContract img cfg pattern input worker.deadline.toNat samples tree g logical out ∧
          obs.result = .node "Ok" [finalReport r enc cfg g input out parse build validation] ∧
          obs.callerDrops = afterOwners (s 73) (BuilderEntry.encodeNfa g) (ParserGroup.modelValue tree.expr) ∧
          obs.reportDrops = ReportDropJournal.asValue report.2 ∧ obs.worker = graphWorkerJournal out ∧
          obs.validationDrops = appendRetirement (s 95) (finalRetirement cfg g input out parse build)

/-- Complete public Match value-level execution on the pinned certified
canonical scope. All parser, size, budget and search branches are covered
by the same actual service table. Neither the parser success nor its
branch, graph, worker answer, report value or validator result is supplied.
The theorem does not certify physical allocation or Rust memory itself. -/
theorem canonicalPublicMatch {img : Array String} {cfg : NativeConfig}
    (gate : FullMatchGates img) (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (pattern input : String) (member : pattern ∈ texts) (subjectMember : input ∈ texts)
    (form : ConfigForm) (s : Store) (samples : Samples) (r : Runtime) (enc : Value → Val)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (extra parse build validation : Nat) (width : ∀ i, parse+build+clock samples i+validation < 2^128) :
    ∃ budget fuel obs, PublicVMSpec img samples cfg r enc parse build validation s pattern input obs ∧
      ∀ k, runPlan img samples cfg form r enc parse build budget s pattern input (fuel+k) = some obs := by
  have fit : parse+build < 2^128 := by have := width 0; omega
  cases parsed : SourceMatch.Guarded.parse cfg pattern with
  | error e =>
    obtain ⟨pb,fuel,obs,result,drops,worker,ran⟩ := finalPublicParseRefusal gate texts scope pattern input
      member e parsed samples form s r enc runtime parse build (by omega)
    refine ⟨⟨pb,0,0,0,0,0,0,0⟩,fuel,obs,?_,ran⟩
    simp only [PublicVMSpec,parsed]
    exact ⟨result,drops,worker⟩
  | ok tree =>
    cases sized : required tree.expr cfg.cap.toNat with
    | error why =>
      obtain ⟨pb,fuel,obs,result,drops,journal,worker,ran⟩ := finalPublicSizeRefusal gate texts scope pattern input
        member parsed why sized samples form s r enc runtime parse build (by omega)
      refine ⟨⟨pb,2*sizeOf tree.expr+2,0,0,0,0,0,0⟩,fuel,obs,?_,ran⟩
      simp only [PublicVMSpec,parsed,sized]
      exact ⟨result,drops,journal,worker⟩
    | ok n =>
      let sf := 2*sizeOf tree.expr+2
      let B := (bodyFuel tree.expr).1
      let R := (bodyFuel tree.expr).2
      let d := (plan (ArenaPlan.reserve tree).wordMax tree.expr).depth
      let bf := 3+extra
      cases funded : SourceMatch.Guarded.remaining cfg build with
      | none =>
        obtain ⟨pb,g,fuel,obs,built,result,drops,journal,worker,ran⟩ :=
          finalPublicTimeout gate texts scope pattern input member parsed sized samples form s r enc runtime
            extra parse build fit funded
        refine ⟨⟨pb,sf,B,R,d,bf,0,0⟩,fuel,obs,?_,ran⟩
        simp only [PublicVMSpec,parsed,sized,funded]
        exact ⟨g,built,result,drops,journal,worker⟩
      | some worker =>
        obtain ⟨pb,g,logical,out,report,vf,fuel,obs,contract,result,drops,journal,trace,retire,ran⟩ :=
          finalPublicFunded gate texts scope pattern input member subjectMember parsed sized form s samples
            r enc runtime extra parse build validation width funded
        refine ⟨⟨pb,sf,B,R,d,bf,validation,vf⟩,fuel,obs,?_,ran⟩
        simp only [PublicVMSpec,parsed,sized,funded]
        exact ⟨g,logical,out,report,contract,result,drops,journal,trace,retire⟩

end RegexRel.OneReader.MatchSizeBuilderCalls
