module

public import RegexRel.MatchRelF3Json

@[expose] public section
namespace RegexRel.MatchRelA4CliJson

structure JsonFlow where
  renderingKey : String
  totalKey : String

structure Field where
  source : Nat
  key : String
  optional : Bool
  deriving DecidableEq

structure Schema where
  typeName : String
  fields : List Field
  deriving DecidableEq

def Schema.keys (schema : Schema) (present : Nat → Bool) : List String :=
  (schema.fields.filter fun field => !field.optional || present field.source).map Field.key

-- CLI MIR SHA-256 1b5c6d186679c8a9563f9a7af8f0928491a70c81b6a18c04d73ff64b9bcf1e83
-- Library MIR SHA-256 415a276cf0046ed99c85d227a07698430ec788b53f1d6e26cce1ce9931dd91be

def pinnedJson : JsonFlow := ⟨"rendering_ms", "total_ms"⟩

def wrongTotalKey : JsonFlow := ⟨"rendering_ms", "total_us"⟩

def reportFields : Schema := ⟨"Report", [
    ⟨0, "schema_version", false⟩,
    ⟨1, "tool_version", false⟩,
    ⟨2, "backend", false⟩,
    ⟨3, "query", false⟩,
    ⟨4, "verdict", false⟩,
    ⟨5, "witness", true⟩,
    ⟨6, "diagnostic", false⟩,
    ⟨7, "statistics", false⟩,
    ⟨8, "semantics", false⟩ ]⟩

def backendFields : Schema := ⟨"BackendInfo", [
    ⟨0, "name", false⟩,
    ⟨1, "version", false⟩,
    ⟨2, "orientation", false⟩,
    ⟨3, "orientation_selection", true⟩ ]⟩

def witnessFields : Schema := ⟨"Witness", [
    ⟨0, "value", false⟩,
    ⟨1, "relation", false⟩,
    ⟨2, "codepoints", false⟩ ]⟩

def diagnosticFields : Schema := ⟨"Diagnostic", [
    ⟨0, "id", false⟩,
    ⟨1, "message", false⟩,
    ⟨2, "input", true⟩,
    ⟨3, "error", true⟩,
    ⟨4, "assumptions", false⟩ ]⟩

def statisticsFields : Schema := ⟨"Statistics", [
    ⟨0, "left_nfa_states", false⟩,
    ⟨1, "right_nfa_states", true⟩,
    ⟨2, "visited_product_states", false⟩,
    ⟨3, "generated_transitions", false⟩,
    ⟨4, "max_product_states", false⟩,
    ⟨5, "timeout_ms", false⟩,
    ⟨6, "alphabet", false⟩,
    ⟨7, "timings", false⟩ ]⟩

def wrongTimingSchema : Schema := ⟨"Timings", [
    ⟨0, "parsing_ms", false⟩,
    ⟨1, "automata_build_ms", false⟩,
    ⟨2, "backend_ms", false⟩,
    ⟨3, "witness_extraction_ms", false⟩,
    ⟨4, "witness_validation_ms", false⟩,
    ⟨5, "rendering_us", false⟩,
    ⟨6, "total_ms", false⟩ ]⟩

def timingFields : Schema := ⟨"Timings", [
    ⟨0, "parsing_ms", false⟩,
    ⟨1, "automata_build_ms", false⟩,
    ⟨2, "backend_ms", false⟩,
    ⟨3, "witness_extraction_ms", false⟩,
    ⟨4, "witness_validation_ms", false⟩,
    ⟨5, "rendering_ms", false⟩,
    ⟨6, "total_ms", false⟩ ]⟩

def semanticsFields : Schema := ⟨"Semantics", [
    ⟨0, "match_mode", false⟩,
    ⟨1, "witness_order", false⟩,
    ⟨2, "shorthand_classes", false⟩,
    ⟨3, "dot_matches_newline", false⟩,
    ⟨4, "bounded", false⟩ ]⟩

def frontendFields : Schema := ⟨"FrontendError", [
    ⟨0, "kind", false⟩,
    ⟨1, "message", false⟩,
    ⟨2, "span_start", false⟩,
    ⟨3, "span_end", false⟩,
    ⟨4, "hint", false⟩ ]⟩

theorem pinned_serde_timing_keys : timingFields.keys (fun _ => true) =
    ["parsing_ms", "automata_build_ms", "backend_ms", "witness_extraction_ms",
      "witness_validation_ms", "rendering_ms", "total_ms"] := by decide +kernel

end RegexRel.MatchRelA4CliJson
