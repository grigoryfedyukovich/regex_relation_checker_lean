import RegexRel.OneReader.RelationDispatchProductWorkerExact
import RegexRel.OneReader.RelationDispatchFullSuffix

namespace RegexRel.OneReader.RelationDispatch
open RelationSearch
open RustSearchMachine (Query ProductQuery)
open RustNfaArena
open RustSearchDriver (Report)
open TimedWorker (graphReserve)
open RelationSearchCapture (Kind)
open ParserOuter (ConfigForm)
open MatchRelG3RawNfa (NativeConfig)
open SourceRelation.Checked
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

/-- Both existing public config packet forms expose the same cap and
remaining deadline to the actual product worker. -/
theorem product_config_packet (cfg : NativeConfig) (form : ConfigForm) :
    ∃ a rest, form.packet cfg = .node "Config" (a::.nat cfg.cap.toNat::.nat cfg.deadline.toNat::rest) := by
  cases form with
  | report =>
    exact ⟨BaseReport.alphabetValue cfg.settings.ascii,[.nat cfg.settings.repeatBound,.bool cfg.settings.dotNewline],rfl⟩
  | native =>
    refine ⟨ScalarIntervals.tag cfg.policy.alphabet,[.nat cfg.repeatLimit.toNat,.bool cfg.policy.dotMatchesNewline,.int cfg.ciExit.toInt],?_⟩
    rfl

def productCallerTimes (svc : Services) (report : Report (.product q l r)) (parse build : Nat) : MatchJSON.Phases :=
  { productDriverPhases svc report with parse := parse, build := build }

theorem productTerminalRaw_caller (profile : RustSearchMachine.Profile (.product q l r))
    (svc : Services) (report : Report (.product q l r)) (parse build : Nat) :
    productTerminalRaw profile svc report =
      AuxRoute.outcome (RustNfaBackend.project profile report) (productCallerTimes svc report parse build) := by
  cases report.reason <;> rfl

/-- Worker theorem in the exact caller configuration form and phases.
The raw worker packet contains neither parser nor builder timing, so
those reached caller observations compose without rewriting the worker. -/
theorem product_worker_cfg_total {img q l r svc address b}
    (cfg : NativeConfig) (form : ConfigForm) (parse build : Nat)
    (gate : RelationSearch.gate img (.product q l r) = true)
    (body : Kind.product.body.check img = true)
    (alphaGate : RelationAlphabet.representativeGate img = true) (ok : RelationAlphabet.AddressOK address)
    (lv : NfaWF (graphReserve l) l) (rv : NfaWF (graphReserve r) r)
    (positive : 0 < cfg.cap.toNat) (bsvc : svc.box = some b) (adm : BoxAdmissible b)
    (mono : ∀ i, svc.now i ≤ svc.now (i+1))
    (bound : cfg.cap.toNat*RustSearchResources.fanout (.product q l r) < 2^64)
    (enough : 4*cfg.cap.toNat+4 ≤ svc.reconstructFuel) :
    ∃ report : Report (.product q l r), ∃ fuel journal,
      SourceRelation.Search.run (query:=.product q l r) (tightSide l lv,tightSide r rv)
        cfg.cap.toNat (cfg.deadline.toNat*1000000) (productObservation svc) = some report ∧
      ∀ k, workerRun img (RelationAlphabet.checkedServices img address svc) (fuel+k)
        (.product q l r) (form.packet cfg) =
          some (BaseReport.outcomeValue (AuxRoute.outcome (RustNfaBackend.project (tightSide l lv,tightSide r rv) report)
            (productCallerTimes svc report parse build)),journal) := by
  obtain ⟨a,rest,packet⟩ := product_config_packet cfg form
  obtain ⟨report,fuel,journal,model,ran⟩ := product_worker_total (a:=a) (rest:=rest)
    (ms:=cfg.deadline.toNat) gate body alphaGate ok lv rv positive bsvc adm mono bound enough
  refine ⟨report,fuel,journal,model,?_⟩
  intro k
  rw [packet,ran k,productTerminalRaw_caller (tightSide l lv,tightSide r rv) svc report parse build]

end RegexRel.OneReader.RelationDispatch
