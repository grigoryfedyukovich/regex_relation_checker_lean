import RegexRel.OneReader.RelationDispatchProductValidationSound

namespace RegexRel.OneReader.RelationDispatch
open RelationSearch
open RustSearchMachine (ProductQuery eNfa)
open RustNfaArena (Nfa NfaWF interpret)
open RustSearchDriver (Report)
open TimedWorker (graphReserve)
open MatchRelG3RawNfa (NativeConfig)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

/-- The old semantic relation language is exactly the source regex pair
on the newly linked child's canonical graphs. -/
theorem product_pattern_language {q l r} {cfg : NativeConfig} {left right : String}
    (lw : NfaWF (graphReserve l) l) (rw : NfaWF (graphReserve r) r)
    (ll : ∀ word, word ∈ (interpret l lw).toMathlib.accepts ↔
      word ∈ RegexSourceLanguage.PatternLanguage cfg.policy left.toList)
    (rl : ∀ word, word ∈ (interpret r rw).toMathlib.accepts ↔
      word ∈ RegexSourceLanguage.PatternLanguage cfg.policy right.toList) :
    RustSearchFound.witnessLanguage (.product q l r) (tightSide l lw,tightSide r rw) =
      RustNfaBackend.relationLanguage q (RegexSourceLanguage.PatternLanguage cfg.policy left.toList)
        (RegexSourceLanguage.PatternLanguage cfg.policy right.toList) := by
  ext word
  have contract := RustSearchFound.product_witness_language l r (tightSide l lw) (tightSide r rw) q word
  have leftEq : word ∈ (eNfa l (tightSide l lw)).accepts ↔
      word ∈ RegexSourceLanguage.PatternLanguage cfg.policy left.toList := ll word
  have rightEq : word ∈ (eNfa r (tightSide r rw)).accepts ↔
      word ∈ RegexSourceLanguage.PatternLanguage cfg.policy right.toList := rl word
  cases q with
  | overlap =>
    change _ ↔ word ∈ RegexSourceLanguage.PatternLanguage cfg.policy left.toList ∧
      word ∈ RegexSourceLanguage.PatternLanguage cfg.policy right.toList
    simpa [leftEq,rightEq] using contract
  | inclusion =>
    change _ ↔ word ∈ RegexSourceLanguage.PatternLanguage cfg.policy left.toList ∧
      word ∉ RegexSourceLanguage.PatternLanguage cfg.policy right.toList
    simpa [leftEq,rightEq] using contract
  | equivalence =>
    change _ ↔ (word ∈ RegexSourceLanguage.PatternLanguage cfg.policy left.toList ∧
      word ∉ RegexSourceLanguage.PatternLanguage cfg.policy right.toList) ∨
      (word ∈ RegexSourceLanguage.PatternLanguage cfg.policy right.toList ∧
       word ∉ RegexSourceLanguage.PatternLanguage cfg.policy left.toList)
    simpa [leftEq,rightEq,and_comm] using contract

/-- Source-generated report satisfies the existing definitive YES/NO,
minimum witness and unknown-status theorem for the source pattern pair. -/
theorem product_source_pattern_sound {img q l r svc address worker} {cfg : NativeConfig} {left right : String}
    (adm : ProductWorkerAdmitted img q l r svc address worker)
    (lw : NfaWF (graphReserve l) l) (rw : NfaWF (graphReserve r) r)
    (ll : ∀ word, word ∈ (interpret l lw).toMathlib.accepts ↔ word ∈ RegexSourceLanguage.PatternLanguage cfg.policy left.toList)
    (rl : ∀ word, word ∈ (interpret r rw).toMathlib.accepts ↔ word ∈ RegexSourceLanguage.PatternLanguage cfg.policy right.toList)
    (report : Report (.product q l r))
    (model : SourceRelation.Search.run (query:=.product q l r) (tightSide l lw,tightSide r rw)
      worker.cap.toNat (worker.deadline.toNat*1000000) (productObservation svc) = some report) :
    RustNfaBackend.SoundReport
      (RustNfaBackend.relationLanguage q (RegexSourceLanguage.PatternLanguage cfg.policy left.toList)
        (RegexSourceLanguage.PatternLanguage cfg.policy right.toList))
      (RustNfaBackend.foundVerdict (.product q l r))
      (RustNfaBackend.project (tightSide l lw,tightSide r rw) report) := by
  let profile : RustSearchMachine.Profile (.product q l r) := (tightSide l lw,tightSide r rw)
  have native := (SourceRelation.Search.run_exact profile worker.cap.toNat (worker.deadline.toNat*1000000)
    (productObservation svc) adm.positive).symm.trans model
  have fits : worker.cap.toNat*RustSearchResources.fanout (.product q l r) ≤ 2^64-1 := by
    have b := adm.word
    omega
  exact RustNfaBackend.backend_report_sound profile worker.cap.toNat (worker.deadline.toNat*1000000)
    (2^64-1) (productObservation svc) adm.positive fits report native _ (product_pattern_language lw rw ll rl)

end RegexRel.OneReader.RelationDispatch
