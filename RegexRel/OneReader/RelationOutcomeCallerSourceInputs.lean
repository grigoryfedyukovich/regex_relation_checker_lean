import RegexRel.OneReader.RelationOutcomeCallerValidation

namespace RegexRel.OneReader.RelationOutcomeCaller
open RustSearchMachine (ProductQuery)
open RustNfaArena (Nfa)
open RustNfaBackend (BackendReport)
open MatchJSON (Phases)
open MatchRelA4BaseReport (Runtime Value)
open MatchRelG3RawNfa (NativeConfig)
open ParserOuter (ConfigForm)
open RegexRel.SourceRelation.Checked
open RelationFrontend (configOwner)

structure ReportInputs (r : Runtime) (enc : Value → Val) (cfg : NativeConfig)
    (out : BackendReport) (times : Phases) : Prop where
  metadata : ReportBackendMetadata.Fits r enc
  configFit : ReportAssumptions.WordFit cfg.settings
  runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings
  widths : Widths (AuxRoute.outcome out times) times.parse times.build
  total : AuxRoute.baseTotal times < 2^128

structure LiveEmpty (s : Store) (g : Nfa) (cfg : NativeConfig) (form : ConfigForm)
    (out : BackendReport) (times : Phases) : Prop where
  graph : s 36 = BuilderEntry.encodeNfa g
  raw : s 50 = BaseReport.outcomeValue (AuxRoute.outcome out times)
  configRef : s 2 = .ref configOwner []
  config : s configOwner = form.packet cfg
  receiver : s 3 = backendReceiver
  owner : s backendOwner = backendValue
  parse : s 21 = .nat times.parse
  build : s 38 = .nat times.build

structure LiveBinary (s : Store) (kind : ProductQuery) (l right : Nfa) (cfg : NativeConfig)
    (form : ConfigForm) (out : BackendReport) (times : Phases) : Prop where
  query : s 1 = RelationValidator.queryValue kind
  leftGraph : s 74 = BuilderEntry.encodeNfa l
  rightGraph : s 76 = BuilderEntry.encodeNfa right
  raw : s 89 = BaseReport.outcomeValue (AuxRoute.outcome out times)
  configRef : s 4 = .ref configOwner []
  config : s configOwner = form.packet cfg
  receiver : s 5 = backendReceiver
  owner : s backendOwner = backendValue
  parse : s 49 = .nat times.parse
  build : s 78 = .nat times.build

end RegexRel.OneReader.RelationOutcomeCaller
