import RegexRel.OneReader.RelationOutcomeCallerModel

namespace RegexRel.OneReader.RelationOutcomeCaller
open RelationOutcome
open RustSearchMachine (ProductQuery Side)
open RustNfaArena (Nfa NfaWF)
open RustNfaBackend (BackendReport)
open RegexAbsenceCertificate (Prepared)
open MatchJSON (Phases Settings)
open MatchRelA4BaseReport (Runtime Value)
open MatchRelG3RawNfa (NativeConfig)
open ParserOuter (ConfigForm)
open RegexRel.SourceRelation.Checked
open RelationFrontend (configOwner)
open ReportDropJournal (Journal)
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

/-- Actual binary report call from the live forward graph packets, with the
actual raw worker outcome and original caller config. The validator packet
and journal exist; no report-service result is a premise. -/
theorem binary_source_edge {img} (base : World) (r : Runtime) (enc : Value → Val) (s : Store)
    (kind : ProductQuery) (leftText rightText : String) (l right : Nfa) (sideL : Side l) (sideR : Side right)
    (out : BackendReport) (times : Phases) (cfg : NativeConfig) (form : ConfigForm)
    (lw : NfaWF (TimedWorker.graphReserve l) l) (rw : NfaWF (TimedWorker.graphReserve right) right)
    (gate : admitted img (.product kind l right) = true) (metaFits : ReportBackendMetadata.Fits r enc)
    (fit : ReportAssumptions.WordFit cfg.settings) (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (widths : Widths (AuxRoute.outcome out times) times.parse times.build) (total : AuxRoute.baseTotal times < 2^128)
    (query : s 1 = RelationValidator.queryValue kind)
    (lg : s 74 = BuilderEntry.encodeNfa l) (rg : s 76 = BuilderEntry.encodeNfa right)
    (raw : s 89 = BaseReport.outcomeValue (AuxRoute.outcome out times))
    (configRef : s 4 = .ref configOwner []) (config : s configOwner = form.packet cfg)
    (receiver : s 5 = backendReceiver) (owner : s backendOwner = backendValue)
    (parse : s 49 = .nat times.parse) (build : s 78 = .nat times.build) :
    ∃ j, let v := validatorRecord (.pair kind leftText rightText) cfg.settings (⟨.product kind l right,(sideL,sideR)⟩ : Prepared) out times
      advance (install base img r enc) RelationValidatorCaller.binaryCode[47] s =
        some (48,binaryAfter s (Validate.report v (Validate.times v.timings),j)) := by
  let built : Prepared := ⟨.product kind l right,(sideL,sideR)⟩
  let x : RelationModel.Request := .pair kind leftText rightText
  have wordInputs : BaseReport.WordInputs (baseInput (fromSource cfg.settings built out times)) := widths
  obtain ⟨j,ran⟩ := source_report_exists r enc x cfg.settings built out times (by rfl) gate metaFits fit runtime wordInputs total
  refine ⟨j,?_⟩
  rw [binary_edge configRef receiver owner,query,lg,rg,raw,config,parse,build]
  have decoded := readBinary_exact kind l right (AuxRoute.outcome out times) cfg form times.parse times.build lw rw widths
  simp only [binaryService,decoded,bind,Option.bind_some]
  change (invokeLogged img r enc (fromSource cfg.settings built out times)).map _ = _
  rw [ran]
  rfl

/-- Actual Empty report call, using the same checked construction service
and original configuration as the binary routes. -/
theorem empty_source_edge {img} (base : World) (r : Runtime) (enc : Value → Val) (s : Store)
    (text : String) (g : Nfa) (side : Side g) (out : BackendReport) (times : Phases) (cfg : NativeConfig) (form : ConfigForm)
    (wf : NfaWF (TimedWorker.graphReserve g) g) (gate : admitted img (.single g) = true)
    (metaFits : ReportBackendMetadata.Fits r enc) (fit : ReportAssumptions.WordFit cfg.settings)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (widths : Widths (AuxRoute.outcome out times) times.parse times.build) (total : AuxRoute.baseTotal times < 2^128)
    (graph : s 36 = BuilderEntry.encodeNfa g) (raw : s 50 = BaseReport.outcomeValue (AuxRoute.outcome out times))
    (configRef : s 2 = .ref configOwner []) (config : s configOwner = form.packet cfg)
    (receiver : s 3 = backendReceiver) (owner : s backendOwner = backendValue)
    (parse : s 21 = .nat times.parse) (build : s 38 = .nat times.build) :
    ∃ j, let v := validatorRecord (.empty text) cfg.settings ⟨.single g,side⟩ out times
      advance (install base img r enc) RelationValidatorCaller.emptyCode[24] s =
        some (25,emptyAfter s (Validate.report v (Validate.times v.timings),j)) := by
  let built : Prepared := ⟨.single g,side⟩
  let x : RelationModel.Request := .empty text
  have wordInputs : BaseReport.WordInputs (baseInput (fromSource cfg.settings built out times)) := widths
  obtain ⟨j,ran⟩ := source_report_exists r enc x cfg.settings built out times (by trivial) gate metaFits fit runtime wordInputs total
  refine ⟨j,?_⟩
  rw [empty_edge configRef receiver owner,graph,raw,config,parse,build]
  have decoded := readEmpty_exact g (AuxRoute.outcome out times) cfg form times.parse times.build wf widths
  simp only [emptyService,decoded,bind,Option.bind_some]
  change (invokeLogged img r enc (fromSource cfg.settings built out times)).map _ = _
  rw [ran]
  rfl

end RegexRel.OneReader.RelationOutcomeCaller
