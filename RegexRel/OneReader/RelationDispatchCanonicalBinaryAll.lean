import RegexRel.OneReader.RelationDispatchCanonicalPublicSpec
import RegexRel.OneReader.RelationDispatchBinaryBudgetRefusal

namespace RegexRel.OneReader.RelationDispatch
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open ParserOuter (ConfigForm)
open RelationSearch (Services)
open RustSearchMachine (ProductQuery)
open RelationFrontend (binaryPlan operandFuel)
open SourceMatch.Size (required)
open RelationValidatorCaller (TailE3)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

/-- All canonical Inclusion, Equivalence and Overlap requests. The complete
source parser/sizing/deadline/search case split is derived, with exact
original public execution and independent old semantic report on the
funded branches. No source parse success, search outcome or report/validator
return value is assumed. One actual service table covers all branches. -/
theorem canonical_binary_public_complete {img : Array String} {cfg : NativeConfig}
    (gate : CanonicalBinaryGates img) (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (q : ProductQuery) (left right : String) (lm : left ∈ texts) (rm : right ∈ texts)
    (base : World) (e3 : TailE3 base) (form : ConfigForm) (s : Store)
    (r : Runtime) (enc : Value → Val)
    (metaFit : ReportBackendMetadata.Fits r enc)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (svc : Services) (address : Nat) (services : CanonicalRelationServices svc address cfg)
    (lextra rextra parse build elapsed : Nat) (width : CanonicalRelationWidth svc parse build elapsed) :
    ∃ plan fuel obs, BinaryPublicSpec cfg r enc svc parse build elapsed s q left right obs ∧
      ∀ k, runCanonicalBinary img base cfg form r enc svc address elapsed plan s q left right (fuel+k) = some obs := by
  let checked := RelationAlphabet.checkedServices img address svc
  let fallback := relationServiceBase base img checked 0 r enc elapsed 0 0
  have fallbackE3 : TailE3 fallback := relationServiceBase_e3 e3 img checked 0 r enc elapsed 0 0
  have children := RelationFrontend.childChecks_of_check (Bool.and_eq_true_iff.mp gate.frontGate).2
  have timing : parse+build < 2^128 := by have h := width 0; omega
  have parseFit : parse < 2^128 := by omega
  cases leftParsed : SourceMatch.Guarded.parse cfg left with
  | error e =>
    obtain ⟨pb,fuel,obs,result,drops,validLog,repLog,worker,ran⟩ :=
      canonical_binary_left_parse_refusal gate.publicEntry children.parser gate.parserRefusal texts scope q left right lm e leftParsed
        (buildRefusalBase fallback img cfg form r enc) form s r enc metaFit runtime parse build parseFit
    refine ⟨earlyRelationPlan (binaryPlan left right pb pb noOperandFuel noOperandFuel) parse build,fuel,obs,?_,?_⟩
    · simp only [BinaryPublicSpec,leftParsed]
      exact ⟨result,drops,validLog,repLog,worker⟩
    · intro k
      unfold runCanonicalBinary
      rw [canonical_world_parse_refusal]
      exact ran k
  | ok lt =>
    cases rightParsed : SourceMatch.Guarded.parse cfg right with
    | error e =>
      obtain ⟨lp,rp,fuel,obs,result,drops,validLog,repLog,worker,ran⟩ :=
        canonical_binary_right_parse_refusal gate.publicEntry children.parser gate.parserRefusal texts scope q left right lm rm lt e leftParsed rightParsed
          (buildRefusalBase fallback img cfg form r enc) (buildRefusalBase_e3 fallbackE3 img cfg form r enc)
          form s r enc metaFit runtime parse build parseFit
      refine ⟨earlyRelationPlan (binaryPlan left right lp rp noOperandFuel noOperandFuel) parse build,fuel,obs,?_,?_⟩
      · simp only [BinaryPublicSpec,leftParsed,rightParsed]
        exact ⟨result,drops,validLog,repLog,worker⟩
      · intro k
        unfold runCanonicalBinary
        rw [canonical_world_parse_refusal]
        exact ran k
    | ok rt =>
      cases leftSized : required lt.expr cfg.cap.toNat with
      | error why =>
        obtain ⟨lp,rp,fuel,obs,result,drops,validLog,repLog,worker,ran⟩ :=
          canonical_binary_size_refusal gate.publicEntry children.parser children.size gate.buildRefusal texts scope q left right lm rm lt rt
            leftParsed rightParsed .left why leftSized fallback fallbackE3 form s r enc metaFit runtime lextra rextra parse build parseFit
        refine ⟨earlyRelationPlan (binaryPlan left right lp rp (operandFuel lt lextra) (operandFuel rt rextra)) parse build,
          fuel,obs,?_,?_⟩
        · simp only [BinaryPublicSpec,leftParsed,rightParsed,leftSized]
          exact ⟨result,drops,validLog,repLog,worker⟩
        · intro k
          unfold runCanonicalBinary
          rw [canonical_world_build_refusal]
          exact ran k
      | ok ln =>
        cases rightSized : required rt.expr cfg.cap.toNat with
        | error why =>
          obtain ⟨lp,rp,fuel,obs,result,drops,validLog,repLog,worker,ran⟩ :=
            canonical_binary_size_refusal gate.publicEntry children.parser children.size gate.buildRefusal texts scope q left right lm rm lt rt
              leftParsed rightParsed (.right ln) why ⟨leftSized,rightSized⟩ fallback fallbackE3 form s r enc metaFit runtime lextra rextra parse build parseFit
          refine ⟨earlyRelationPlan (binaryPlan left right lp rp (operandFuel lt lextra) (operandFuel rt rextra)) parse build,
            fuel,obs,?_,?_⟩
          · simp only [BinaryPublicSpec,leftParsed,rightParsed,leftSized,rightSized]
            exact ⟨result,drops,validLog,repLog,worker⟩
          · intro k
            unfold runCanonicalBinary
            rw [canonical_world_build_refusal]
            exact ran k
        | ok rn =>
          cases funded : SourceMatch.Guarded.remaining cfg build with
          | none =>
            obtain ⟨lp,rp,lg,rg,fuel,obs,lBuilt,rBuilt,result,drops,validLog,repLog,worker,ran⟩ :=
              canonical_binary_budget_refusal gate.publicEntry children gate.buildRefusal texts scope q left right lm rm lt rt
                leftParsed rightParsed ln rn leftSized rightSized fallback fallbackE3 form s r enc metaFit runtime lextra rextra parse build timing funded
            refine ⟨earlyRelationPlan (binaryPlan left right lp rp (operandFuel lt lextra) (operandFuel rt rextra)) parse build,
              fuel,obs,?_,?_⟩
            · simp only [BinaryPublicSpec,leftParsed,rightParsed,leftSized,rightSized,funded]
              exact ⟨lg,rg,lBuilt,rBuilt,result,drops,validLog,repLog,worker⟩
            · intro k
              unfold runCanonicalBinary
              rw [canonical_world_build_refusal]
              exact ran k
          | some worker =>
            obtain ⟨frontend,lg,rg,lw,rw,lBuilt,rBuilt,report,model,workerFuel,journal,vf,gas,final,payload,ls,rs,ll,rl,
              sound,valid,expected,result,kept,ran⟩ :=
              canonical_binary_public_admitted gate.frontGate texts scope lm rm leftParsed rightParsed leftSized rightSized
                (buildRefusalBase base img cfg form r enc) form (refusalSeed s) q lextra rextra parse build funded svc address
                gate.worker services gate.publicEntry (buildRefusalBase_e3 e3 img cfg form r enc) gate.trait gate.impl
                r enc elapsed 0 gate.report gate.tail gate.replay gate.refresh gate.typed metaFit runtime width
            let plan : CanonicalRelationPlan :=
              ⟨frontend,productCallerTimes svc report parse build,workerFuel,vf,0⟩
            refine ⟨plan,19+gas,observe final,?_,?_⟩
            · simp only [BinaryPublicSpec,leftParsed,rightParsed,leftSized,rightSized,funded]
              exact ⟨lg,rg,lw,rw,report,lBuilt,rBuilt,ls,rs,model,ll,rl,sound,valid,canonical_product_timing_fit width report,payload,expected,result⟩
            · intro k
              exact ran k

end RegexRel.OneReader.RelationDispatch
