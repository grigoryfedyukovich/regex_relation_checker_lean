import RegexRel.OneReader.RelationDispatchCanonicalPublicSpec
import RegexRel.OneReader.RelationDispatchEmptyBudgetRefusal

namespace RegexRel.OneReader.RelationDispatch
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open ParserOuter (ConfigForm)
open RelationSearch (Services)
open RelationFrontend (emptyPlan operandFuel)
open SourceMatch.Size (required)
open RelationValidatorCaller (TailE3)
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

/-- Every canonical Empty request, including parser syntax/unsupported,
size refusal, build deadline exhaustion, and all funded worker outcomes.
The branch is selected by the independent source models, not assumed.
Each return is whole actual pinned public execution under one installed
service table. All residual assumptions are explicit capture/E3/clock
contracts; physical E9 remains outside this result. -/
theorem canonical_empty_public_complete {img : Array String} {cfg : NativeConfig}
    (gate : CanonicalEmptyGates img) (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (pattern : String) (member : pattern ∈ texts)
    (base : World) (e3 : TailE3 base) (form : ConfigForm) (s : Store)
    (r : Runtime) (enc : Value → Val)
    (metaFit : ReportBackendMetadata.Fits r enc)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (svc : Services) (address : Nat) (services : CanonicalRelationServices svc address cfg)
    (extra parse build elapsed : Nat) (width : CanonicalRelationWidth svc parse build elapsed) :
    ∃ plan fuel obs, EmptyPublicSpec cfg r enc svc parse build elapsed s pattern obs ∧
      ∀ k, runCanonicalEmpty img base cfg form r enc svc address elapsed plan s pattern (fuel+k) = some obs := by
  let checked := RelationAlphabet.checkedServices img address svc
  let fallback := relationServiceBase base img checked 0 r enc elapsed 0 0
  have fallbackE3 : TailE3 fallback := relationServiceBase_e3 e3 img checked 0 r enc elapsed 0 0
  have children := RelationFrontend.childChecks_of_check (Bool.and_eq_true_iff.mp gate.frontGate).2
  have timing : parse+build < 2^128 := by have h := width 0; omega
  have parseFit : parse < 2^128 := by omega
  cases parsed : SourceMatch.Guarded.parse cfg pattern with
  | error e =>
    obtain ⟨pb,fuel,obs,result,drops,validLog,repLog,worker,ran⟩ :=
      canonical_empty_parse_refusal gate.publicEntry children.parser gate.parserRefusal texts scope pattern member e parsed
        (buildRefusalBase fallback img cfg form r enc) form s r enc metaFit runtime parse build parseFit
    refine ⟨earlyRelationPlan (emptyPlan pattern pb noOperandFuel) parse build,fuel,obs,?_,?_⟩
    · simp only [EmptyPublicSpec,parsed]
      exact ⟨result,drops,validLog,repLog,worker⟩
    · intro k
      unfold runCanonicalEmpty
      rw [canonical_world_parse_refusal]
      exact ran k
  | ok tree =>
    cases sized : required tree.expr cfg.cap.toNat with
    | error why =>
      obtain ⟨pb,fuel,obs,result,drops,validLog,repLog,worker,ran⟩ :=
        canonical_empty_size_refusal gate.publicEntry children.parser children.size gate.buildRefusal texts scope
          pattern member tree parsed why sized fallback fallbackE3 form s r enc metaFit runtime extra parse build parseFit
      refine ⟨earlyRelationPlan (emptyPlan pattern pb (operandFuel tree extra)) parse build,fuel,obs,?_,?_⟩
      · simp only [EmptyPublicSpec,parsed,sized]
        exact ⟨result,drops,validLog,repLog,worker⟩
      · intro k
        unfold runCanonicalEmpty
        rw [canonical_world_build_refusal]
        exact ran k
    | ok n =>
      cases funded : SourceMatch.Guarded.remaining cfg build with
      | none =>
        obtain ⟨pb,g,fuel,obs,built,result,drops,validLog,repLog,worker,ran⟩ :=
          canonical_empty_budget_refusal gate.publicEntry children gate.buildRefusal texts scope pattern member tree parsed n sized
            fallback fallbackE3 form s r enc metaFit runtime extra parse build timing funded
        refine ⟨earlyRelationPlan (emptyPlan pattern pb (operandFuel tree extra)) parse build,fuel,obs,?_,?_⟩
        · simp only [EmptyPublicSpec,parsed,sized,funded]
          exact ⟨g,built,result,drops,validLog,repLog,worker⟩
        · intro k
          unfold runCanonicalEmpty
          rw [canonical_world_build_refusal]
          exact ran k
      | some worker =>
        obtain ⟨pb,g,wf,built,report,model,workerFuel,journal,vf,gas,final,count,semantic,valid,payload,kept,ran⟩ :=
          canonical_empty_public_admitted gate.frontGate texts scope member parsed sized
            (buildRefusalBase base img cfg form r enc) form (refusalSeed s) extra parse build funded svc address
            gate.worker services gate.publicEntry (buildRefusalBase_e3 e3 img cfg form r enc) gate.trait gate.impl
            r enc elapsed 0 gate.report gate.tail gate.replay gate.refresh gate.typed metaFit runtime width
        let plan : CanonicalRelationPlan :=
          ⟨emptyPlan pattern pb (operandFuel tree extra),singleCallerTimes svc report parse build,workerFuel,0,vf⟩
        refine ⟨plan,11+gas,observe final,?_,?_⟩
        · simp only [EmptyPublicSpec,parsed,sized,funded]
          exact ⟨g,wf,report,built,count,model,semantic,valid,canonical_single_timing_fit width report,payload⟩
        · intro k
          exact ran k

end RegexRel.OneReader.RelationDispatch
