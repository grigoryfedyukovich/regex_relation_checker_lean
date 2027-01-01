import RegexRel.OneReader.RelationWorkerValueTotal
import RegexRel.OneReader.RelationDispatchProductConfigLink

namespace RegexRel.OneReader.RelationDispatch
open RelationSearch RustNfaArena
open RustSearchMachine (Query)
open RustSearchDriver (Report)
open TimedWorker (graphReserve)
open ParserOuter (ConfigForm)
open MatchRelG3RawNfa (NativeConfig)
open SourceRelation.Checked
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

def singleCallerTimes (svc : Services) (report : Report (.single g)) (parse build : Nat) : MatchJSON.Phases :=
  { singleDriverPhases svc report with parse := parse, build := build }

theorem singleTerminalRaw_caller (profile : RustSearchMachine.Side g) (svc : Services)
    (report : Report (.single g)) (parse build : Nat) :
    singleTerminalRaw profile svc report =
      AuxRoute.outcome (RustNfaBackend.project profile report) (singleCallerTimes svc report parse build) := by
  cases report.reason <;> rfl

structure SingleWorkerAdmitted (img : Array String) (g : Nfa) (svc : Services) (address : Nat)
    (cfg : NativeConfig) : Prop where
  gate : workerValueGate img (.single g) = true
  addressOK : RelationAlphabet.AddressOK address
  positive : 0 < cfg.cap.toNat
  box : ∃ b, svc.box = some b ∧ BoxAdmissible b
  monotone : ∀ i, svc.now i ≤ svc.now (i+1)
  word : cfg.cap.toNat*RustSearchResources.fanout (.single g) < 2^64
  reconstruct : 4*cfg.cap.toNat+4 ≤ svc.reconstructFuel

theorem single_worker_cfg_total {img g svc address}
    (cfg : NativeConfig) (form : ConfigForm) (parse build : Nat)
    (admitted : SingleWorkerAdmitted img g svc address cfg)
    (valid : NfaWF (graphReserve g) g) :
    ∃ report : Report (.single g), ∃ fuel journal,
      SourceRelation.Search.run (query:=.single g) (tightSide g valid)
        cfg.cap.toNat (cfg.deadline.toNat*1000000) (singleObservation svc) = some report ∧
      ∀ k, workerValueRun img svc address (fuel+k) (.single g) (form.packet cfg) =
          some (BaseReport.outcomeValue (AuxRoute.outcome (RustNfaBackend.project (tightSide g valid) report)
            (singleCallerTimes svc report parse build)),journal) := by
  obtain ⟨a,rest,packet⟩ := product_config_packet cfg form
  obtain ⟨b,bsvc,adm⟩ := admitted.box
  obtain ⟨report,fuel,journal,model,ran⟩ := workerValue_single_total (a:=a) (rest:=rest)
    (ms:=cfg.deadline.toNat) admitted.gate admitted.addressOK valid admitted.positive bsvc adm
    admitted.monotone admitted.word admitted.reconstruct
  refine ⟨report,fuel,journal,model,?_⟩
  intro k
  rw [packet,ran k,singleTerminalRaw_caller (tightSide g valid) svc report parse build]

/-- The source model picks the report. At the caller's actual remaining
configuration, the independent report determines the compiled worker
result without a native worker equation assumption. -/
theorem single_worker_cfg_source {img g svc address cfg} {form : ConfigForm}
    (parse build : Nat) (admitted : SingleWorkerAdmitted img g svc address cfg)
    (valid : NfaWF (graphReserve g) g) (report : Report (.single g))
    (model : SourceRelation.Search.run (query:=.single g) (tightSide g valid)
      cfg.cap.toNat (cfg.deadline.toNat*1000000) (singleObservation svc) = some report) :
    ∃ fuel journal, ∀ k,
      workerRun img (RelationAlphabet.checkedServices img address svc) (fuel+k) (.single g) (form.packet cfg) =
        some (BaseReport.outcomeValue (AuxRoute.outcome (RustNfaBackend.project (tightSide g valid) report)
          (singleCallerTimes svc report parse build)),journal) := by
  obtain ⟨actual,fuel,journal,source,ran⟩ := single_worker_cfg_total cfg form parse build admitted valid
  have eq := Option.some.inj (source.symm.trans model)
  subst report
  refine ⟨fuel,journal,fun k => ?_⟩
  exact (workerValueRun_exact admitted.gate).symm.trans (ran k)

end RegexRel.OneReader.RelationDispatch
