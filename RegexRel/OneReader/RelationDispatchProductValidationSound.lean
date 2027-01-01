import RegexRel.OneReader.RelationDispatchProductModeledWorker

namespace RegexRel.OneReader.RelationDispatch
open RelationSearch
open RustSearchMachine (ProductQuery)
open RustNfaArena (NfaWF)
open RustSearchDriver (Report)
open TimedWorker (graphReserve)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

/-- Source-generated product witnesses are accepted by the independent
validation model; no validator-success hypothesis is needed. -/
theorem product_source_validate {img q l r svc address cfg}
    (adm : ProductWorkerAdmitted img q l r svc address cfg)
    (lw : NfaWF (graphReserve l) l) (rw : NfaWF (graphReserve r) r)
    (report : Report (.product q l r))
    (model : SourceRelation.Search.run (query:=.product q l r) (tightSide l lw,tightSide r rw)
      cfg.cap.toNat (cfg.deadline.toNat*1000000) (productObservation svc) = some report) :
    SourceRelation.Validation.validate (query:=.product q l r) (tightSide l lw,tightSide r rw)
      (RustNfaBackend.project (tightSide l lw,tightSide r rw) report) =
        .ok (RustNfaBackend.project (tightSide l lw,tightSide r rw) report) := by
  let profile : RustSearchMachine.Profile (.product q l r) := (tightSide l lw,tightSide r rw)
  have native := (SourceRelation.Search.run_exact profile cfg.cap.toNat (cfg.deadline.toNat*1000000)
    (productObservation svc) adm.positive).symm.trans model
  have fits : cfg.cap.toNat*RustSearchResources.fanout (.product q l r) ≤ 2^64-1 := by
    have b := adm.word
    omega
  change SourceRelation.Validation.validate profile (RustNfaBackend.project profile report) =
    .ok (RustNfaBackend.project profile report)
  cases reason : report.reason with
  | found word =>
    have accepted := (RustNfaBackend.found_report_minimum profile cfg.cap.toNat (cfg.deadline.toNat*1000000)
      (2^64-1) (productObservation svc) adm.positive fits report word native reason).2.1
    rw [← SourceRelation.Validation.validate_exact] at accepted
    cases h : SourceRelation.Validation.validate profile (RustNfaBackend.project profile report) with
    | error e => simp [h,Except.toOption] at accepted
    | ok out => simp [h,Except.toOption] at accepted; rw [accepted]
  | exhausted | timeoutHead | timeoutExpansion | stateLimit =>
    simp [SourceRelation.Validation.validate,RustNfaBackend.project,reason]

theorem product_present_decided {q l r profile report word}
    (present : (RustNfaBackend.project (query:=.product q l r) profile report).witness = some word) :
    (RustNfaBackend.project profile report).status = .decided := by
  cases reason : report.reason <;> simp [RustNfaBackend.project,reason] at present ⊢

end RegexRel.OneReader.RelationDispatch
