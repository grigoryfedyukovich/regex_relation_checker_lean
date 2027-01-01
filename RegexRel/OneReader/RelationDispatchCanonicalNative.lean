import RegexRel.OneReader.RelationDispatchCanonicalRouteGate
import RegexRel.OneReader.RelationDispatchCanonicalEmptyAll
import RegexRel.OneReader.RelationDispatchCanonicalBinaryAll

/-! Native forward Automata value-level entry with executable capture
qualification and the explicit E3 allocation/clock receipts. The old
runtime metadata/assumptions are derived from the fixed runtime and
ordinary encoder equations; reconstruction fuel is computed. This is
the release-facing canonical value-execution theorem, not a proof of
physical Rust memory, allocator success, or strict E9. -/
namespace RegexRel.OneReader.RelationDispatch
open MatchRelA4BaseReport (Runtime Value invocationRuntime)
open MatchRelG3RawNfa (NativeConfig)
open ParserOuter (ConfigForm)
open RustSearchMachine (ProductQuery)
open RelationValidatorCaller (minimalBase minimalBase_E3)
set_option maxRecDepth 20000
set_option maxHeartbeats 4200000

theorem canonical_native_empty_complete {img : Array String} {cfg : NativeConfig}
    (gate : canonicalEmptyExecutionGate img = true)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (pattern : String) (member : pattern ∈ texts) (form : ConfigForm) (s : Store)
    (enc : Value → Val) (absent : enc .absent = .node "None" [])
    (strings : ∀ xs, enc (.strings xs) = .node "slice" (xs.map Val.str))
    (receipts : CanonicalRelationReceipts) (valid : receipts.Valid)
    (extra parse build elapsed : Nat) (width : receipts.Width parse build elapsed) :
    let r := invocationRuntime cfg.settings .automata .forward
    let svc := receipts.services cfg
    ∃ plan fuel obs, EmptyPublicSpec cfg r enc svc parse build elapsed s pattern obs ∧
      ∀ k, qualifiedCanonicalEmpty img minimalBase cfg form r enc svc receipts.alphabetAddress elapsed plan s pattern (fuel+k) = some obs := by
  let r := invocationRuntime cfg.settings .automata .forward
  obtain ⟨plan,fuel,obs,spec,ran⟩ := canonical_empty_public_complete (canonicalEmptyExecutionChecks gate)
    texts scope pattern member minimalBase minimalBase_E3 form s r enc
    (ReportBackendMetadata.native_fits cfg.settings enc absent)
    (ReportAssumptionsAdapter.native_runtime_fit cfg.settings .automata .forward enc strings)
    (receipts.services cfg) receipts.alphabetAddress (canonicalReceiptServices valid cfg) extra parse build elapsed (canonicalReceiptWidth width cfg)
  exact ⟨plan,fuel,obs,spec,fun k => (qualifiedCanonicalEmpty_exact gate).trans (ran k)⟩

theorem canonical_native_binary_complete {img : Array String} {cfg : NativeConfig}
    (gate : canonicalBinaryExecutionGate img = true)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (q : ProductQuery) (left right : String) (lm : left ∈ texts) (rm : right ∈ texts)
    (form : ConfigForm) (s : Store)
    (enc : Value → Val) (absent : enc .absent = .node "None" [])
    (strings : ∀ xs, enc (.strings xs) = .node "slice" (xs.map Val.str))
    (receipts : CanonicalRelationReceipts) (valid : receipts.Valid)
    (lextra rextra parse build elapsed : Nat) (width : receipts.Width parse build elapsed) :
    let r := invocationRuntime cfg.settings .automata .forward
    let svc := receipts.services cfg
    ∃ plan fuel obs, BinaryPublicSpec cfg r enc svc parse build elapsed s q left right obs ∧
      ∀ k, qualifiedCanonicalBinary img minimalBase cfg form r enc svc receipts.alphabetAddress elapsed plan s q left right (fuel+k) = some obs := by
  let r := invocationRuntime cfg.settings .automata .forward
  obtain ⟨plan,fuel,obs,spec,ran⟩ := canonical_binary_public_complete (canonicalBinaryExecutionChecks gate)
    texts scope q left right lm rm minimalBase minimalBase_E3 form s r enc
    (ReportBackendMetadata.native_fits cfg.settings enc absent)
    (ReportAssumptionsAdapter.native_runtime_fit cfg.settings .automata .forward enc strings)
    (receipts.services cfg) receipts.alphabetAddress (canonicalReceiptServices valid cfg) lextra rextra parse build elapsed (canonicalReceiptWidth width cfg)
  exact ⟨plan,fuel,obs,spec,fun k => (qualifiedCanonicalBinary_exact gate).trans (ran k)⟩

end RegexRel.OneReader.RelationDispatch
