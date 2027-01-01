import RegexRel.OneReader.MatchCanonicalStrictReportFunded
import RegexRel.OneReader.MatchFinalStrictReportRefusals
import RegexRel.OneReader.MatchCanonicalPublic
import RegexRel.OneReader.MatchCanonicalStrictFunded
import RegexRel.OneReader.MatchFinalStrictRefusals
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

def runStrictReportPlan (img : Array String) (samples : Samples) (cfg : NativeConfig)
    (form : ConfigForm) (r : Runtime) (enc : Value → Val) (parse build : Nat)
    (budget : PublicVMPlan) (s : Store) (pattern input : String) (fuel : Nat) :
    Option MatchCheckedEntry.Observation :=
  runPublic img (finalStrictReportWorld img samples budget.parser cfg form r enc parse build
    budget.sizeFuel budget.builderFuel budget.repeatFuel budget.depth budget.entryFuel
    budget.validationMs budget.validationFuel)
    s (.str pattern) (.str input) (form.packet cfg) fuel

/-- Complete public Match value-level execution on the pinned certified
canonical scope. All parser, size, budget and search branches are covered
by the same actual service table, including strict validator equality and promotion. Neither the parser success nor its
branch, graph, worker answer, report value or validator result is supplied.
The theorem does not certify physical allocation or Rust memory itself. -/
def PublicVMPlan.UsesClock (budget : PublicVMPlan) (validation : Nat) : Prop :=
  budget.validationMs = validation ∨ budget.validationFuel = 0

theorem canonicalStrictReportPublicMatch_clock {img : Array String} {cfg : NativeConfig}
    (gate : FullMatchGates img) (validatorGate : MatchValidatorService.strictCheck img = true) (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (pattern input : String) (member : pattern ∈ texts) (subjectMember : input ∈ texts)
    (form : ConfigForm) (s : Store) (samples : Samples) (r : Runtime) (enc : Value → Val)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (metadata : ReportBackendMetadata.Gates img) (metaFits : ReportBackendMetadata.Fits r enc)
    (extra parse build validation : Nat) (width : ∀ i, parse+build+clock samples i+validation < 2^128) :
    ∃ budget fuel obs, PublicVMPlan.UsesClock budget validation ∧
      PublicVMSpec img samples cfg r enc parse build validation s pattern input obs ∧
      ∀ k, runStrictReportPlan img samples cfg form r enc parse build budget s pattern input (fuel+k) = some obs := by
  have fit : parse+build < 2^128 := by have := width 0; omega
  cases parsed : SourceMatch.Guarded.parse cfg pattern with
  | error e =>
    obtain ⟨pb,fuel,obs,result,drops,worker,ran⟩ := finalStrictReportPublicParseRefusal gate texts scope pattern input
      member e parsed samples form s r enc runtime parse build (by omega)
    refine ⟨⟨pb,0,0,0,0,0,0,0⟩,fuel,obs,Or.inr rfl,?_,ran⟩
    simp only [PublicVMSpec,parsed]
    exact ⟨result,drops,worker⟩
  | ok tree =>
    cases sized : required tree.expr cfg.cap.toNat with
    | error why =>
      obtain ⟨pb,fuel,obs,result,drops,journal,worker,ran⟩ := finalStrictReportPublicSizeRefusal gate texts scope pattern input
        member parsed why sized samples form s r enc runtime parse build (by omega)
      refine ⟨⟨pb,2*sizeOf tree.expr+2,0,0,0,0,0,0⟩,fuel,obs,Or.inr rfl,?_,ran⟩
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
          finalStrictReportPublicTimeout gate texts scope pattern input member parsed sized samples form s r enc runtime
            extra parse build fit funded
        refine ⟨⟨pb,sf,B,R,d,bf,0,0⟩,fuel,obs,Or.inr rfl,?_,ran⟩
        simp only [PublicVMSpec,parsed,sized,funded]
        exact ⟨g,built,result,drops,journal,worker⟩
      | some worker =>
        obtain ⟨pb,g,logical,out,report,vf,fuel,obs,contract,result,drops,journal,trace,retire,ran⟩ :=
          finalPublicStrictReportFunded gate validatorGate texts scope pattern input member subjectMember parsed sized form s samples
            r enc runtime metadata metaFits extra parse build validation width funded
        refine ⟨⟨pb,sf,B,R,d,bf,validation,vf⟩,fuel,obs,Or.inl rfl,?_,ran⟩
        simp only [PublicVMSpec,parsed,sized,funded]
        exact ⟨g,logical,out,report,contract,result,drops,journal,trace,retire⟩

theorem canonicalStrictReportPublicMatch {img : Array String} {cfg : NativeConfig}
    (gate : FullMatchGates img) (validatorGate : MatchValidatorService.strictCheck img = true) (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (pattern input : String) (member : pattern ∈ texts) (subjectMember : input ∈ texts)
    (form : ConfigForm) (s : Store) (samples : Samples) (r : Runtime) (enc : Value → Val)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (metadata : ReportBackendMetadata.Gates img) (metaFits : ReportBackendMetadata.Fits r enc)
    (extra parse build validation : Nat) (width : ∀ i, parse+build+clock samples i+validation < 2^128) :
    ∃ budget fuel obs, PublicVMSpec img samples cfg r enc parse build validation s pattern input obs ∧
      ∀ k, runStrictReportPlan img samples cfg form r enc parse build budget s pattern input (fuel+k) = some obs := by
  obtain ⟨p,k,o,_,spec,ran⟩ := canonicalStrictReportPublicMatch_clock gate validatorGate texts scope pattern input
    member subjectMember form s samples r enc runtime metadata metaFits extra parse build validation width
  exact ⟨p,k,o,spec,ran⟩

end RegexRel.OneReader.MatchSizeBuilderCalls
