import RegexRel.OneReader.RelationDispatchSingleCanonicalPrefix

namespace RegexRel.OneReader.RelationDispatch
open RelationSearch
open RustNfaArena (Nfa NfaWF)
open RustSearchMachine (Side)
open RustSearchDriver (Report)
open TimedWorker (graphReserve)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem single_source_validate {img g svc address cfg}
    (adm : SingleWorkerAdmitted img g svc address cfg)
    (wf : NfaWF (graphReserve g) g)
    (report : Report (.single g))
    (model : SourceRelation.Search.run (query:=.single g) (tightSide g wf)
      cfg.cap.toNat (cfg.deadline.toNat*1000000) (singleObservation svc) = some report) :
    SourceRelation.Validation.validate (query:=.single g) (tightSide g wf)
      (RustNfaBackend.project (tightSide g wf) report) =
        .ok (RustNfaBackend.project (tightSide g wf) report) := by
  let profile : Side g := tightSide g wf
  have native := (SourceRelation.Search.run_exact (query:=.single g) profile cfg.cap.toNat (cfg.deadline.toNat*1000000)
    (singleObservation svc) adm.positive).symm.trans model
  have fits := Nat.le_pred_of_lt adm.word
  change SourceRelation.Validation.validate (query:=.single g) profile (RustNfaBackend.project (query:=.single g) profile report) =
    .ok (RustNfaBackend.project (query:=.single g) profile report)
  cases reason : report.reason with
  | found word =>
    have accepted := (RustNfaBackend.found_report_minimum (query:=.single g) profile cfg.cap.toNat (cfg.deadline.toNat*1000000)
      (2^64-1) (singleObservation svc) adm.positive fits report word native reason).2.1
    rw [← SourceRelation.Validation.validate_exact] at accepted
    cases h : SourceRelation.Validation.validate (query:=.single g) profile (RustNfaBackend.project (query:=.single g) profile report) with
    | error e => simp [h,Except.toOption] at accepted
    | ok out => simp [h,Except.toOption] at accepted; rw [accepted]
  | exhausted | timeoutHead | timeoutExpansion | stateLimit =>
    simp [SourceRelation.Validation.validate,RustNfaBackend.project,reason]

theorem single_present_decided {g profile report word}
    (present : (RustNfaBackend.project (query:=.single g) profile report).witness = some word) :
    (RustNfaBackend.project (query:=.single g) profile report).status = .decided := by
  cases reason : report.reason <;> simp [RustNfaBackend.project,reason] at present ⊢

end RegexRel.OneReader.RelationDispatch
