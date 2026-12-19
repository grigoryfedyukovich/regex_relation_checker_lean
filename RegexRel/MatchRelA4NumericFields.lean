module

public import RegexRel.MatchRelA4NumericPublish

@[expose] public section
namespace RegexRel.MatchRelA4Numeric

inductive Width where
  | u64 | u128 | flag
  deriving DecidableEq

def fieldWidths : List (String × String × Width) :=
  [
    ("Witness", "codepoints", .u64),
    ("Statistics", "left_nfa_states", .u64),
    ("Statistics", "right_nfa_states", .u64),
    ("Statistics", "visited_product_states", .u64),
    ("Statistics", "generated_transitions", .u64),
    ("Statistics", "max_product_states", .u64),
    ("Statistics", "timeout_ms", .u64),
    ("Timings", "parsing_ms", .u128),
    ("Timings", "automata_build_ms", .u128),
    ("Timings", "backend_ms", .u128),
    ("Timings", "witness_extraction_ms", .u128),
    ("Timings", "witness_validation_ms", .u128),
    ("Timings", "rendering_ms", .u128),
    ("Timings", "total_ms", .u128),
    ("Semantics", "dot_matches_newline", .flag),
    ("Semantics", "bounded", .flag),
    ("FrontendError", "span_start", .u64),
    ("FrontendError", "span_end", .u64)
  ]

theorem timing_field_widths :
    (fieldWidths.filter (fun field => field.1 == "Timings")).map (fun field => field.2) =
      [("parsing_ms", .u128), ("automata_build_ms", .u128), ("backend_ms", .u128),
       ("witness_extraction_ms", .u128), ("witness_validation_ms", .u128),
       ("rendering_ms", .u128), ("total_ms", .u128)] := by
  decide +kernel

end RegexRel.MatchRelA4Numeric
