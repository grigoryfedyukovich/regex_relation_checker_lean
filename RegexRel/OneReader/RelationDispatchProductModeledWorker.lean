import RegexRel.OneReader.RelationDispatchProductConfigLink

/-! Actual report caller, with its worker equation supplied by the
whole product worker theorem rather than by an assumed native return. -/
namespace RegexRel.OneReader.RelationDispatch
open RelationSearch
open RustNfaArena (Nfa NfaWF)
open RustSearchMachine (ProductQuery Side)
open RustSearchDriver (Report)
open RustNfaBackend (BackendReport binaryTag)
open MatchJSON (Phases)
open MatchRelA4BaseReport (Runtime Value)
open MatchRelG3RawNfa (NativeConfig)
open ParserOuter (ConfigForm)
open RegexRel.SourceRelation.Checked
open RegexRel.SourceRelation.Rendering (tagName)
open RegexAbsenceCertificate (Prepared)
open RelationFrontend (FrontendPlan BinaryReady)
open RelationOutcomeCaller (ReportInputs validatorRecord validatorTiming)
open RelationValidatorCaller (TailE3 binaryCode binaryTailCheck binaryPost)
open RelationValidator (binaryExpected okValue)
open MatchValidatorService (ReplayChecks)
open RelationSearchCapture (Kind)
open TimedWorker (graphReserve)
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

structure ProductWorkerAdmitted (img : Array String) (q : ProductQuery) (l r : Nfa)
    (svc : Services) (address : Nat) (cfg : NativeConfig) : Prop where
  gate : RelationSearch.gate img (.product q l r) = true
  body : Kind.product.body.check img = true
  alpha : RelationAlphabet.representativeGate img = true
  addressOK : RelationAlphabet.AddressOK address
  positive : 0 < cfg.cap.toNat
  box : ∃ b, svc.box = some b ∧ BoxAdmissible b
  monotone : ∀ i, svc.now i ≤ svc.now (i+1)
  word : cfg.cap.toNat*RustSearchResources.fanout (.product q l r) < 2^64
  reconstruct : 4*cfg.cap.toNat+4 ≤ svc.reconstructFuel

/-- Source report equality is sufficient: the actual worker is derived,
including the uniform fuel and native receipt journal. -/
theorem product_worker_cfg_from_model {img q l r svc address cfg parse build} {form : ConfigForm}
    (adm : ProductWorkerAdmitted img q l r svc address cfg)
    (lv : NfaWF (graphReserve l) l) (rv : NfaWF (graphReserve r) r)
    (report : Report (.product q l r))
    (model : SourceRelation.Search.run (query:=.product q l r) (tightSide l lv,tightSide r rv)
      cfg.cap.toNat (cfg.deadline.toNat*1000000) (productObservation svc) = some report) :
    ∃ fuel journal, ∀ k, workerRun img (RelationAlphabet.checkedServices img address svc) (fuel+k)
      (.product q l r) (form.packet cfg) =
      some (BaseReport.outcomeValue (AuxRoute.outcome (RustNfaBackend.project (tightSide l lv,tightSide r rv) report)
        (productCallerTimes svc report parse build)),journal) := by
  obtain ⟨b,bsvc,box⟩ := adm.box
  obtain ⟨actual,fuel,journal,ran,worker⟩ := product_worker_cfg_total cfg form parse build adm.gate adm.body adm.alpha
    adm.addressOK lv rv adm.positive bsvc box adm.monotone adm.word adm.reconstruct
  rw [model] at ran
  cases ran
  exact ⟨fuel,journal,worker⟩


end RegexRel.OneReader.RelationDispatch
