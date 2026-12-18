module

public import RegexRel.AnalysisReport

@[expose] public section
namespace RegexRel.AnalysisDispatch

open SliceGrammar
open AnalysisReport (Kind Data)
open RustNfaMatch (Stop Report)

def statusGrammar : Codec (Bool × Bool × Bool × Bool × Bool) :=
  pair (frame "fn report_from_match_outcome(\n    nfa: &Nfa,\n    input: &str,\n    outcome: BackendResult,\n    config: &Config,\n    parse_elapsed: Duration,\n    build_elapsed: Duration,\n    backend: &dyn RelationBackend,\n) -> Report {\n    let (verdict, witness, id, message) = match outcome.status {\n        BackendStatus::Found => (\n            Verdict::"
    (branch 'Y' 'N' "es," "o,") "")
  (pair (frame "\n            outcome\n                .witness\n                .clone()\n                .map(|w| Witness::new(w, relation::IN_LANGUAGE)),\n            \"match.yes\",\n            \"input belongs to the language\",\n        ),\n        BackendStatus::Exhausted => (\n            Verdict::"
    (branch 'N' 'Y' "o," "es,") "")
  (pair (frame "\n            None,\n            \"match.no\",\n            \"input does not belong to the language\",\n        ),\n        BackendStatus::StateLimit => (\n            Verdict::Unknown,\n            None,\n            \"match."
    (branch 's' 't' "tate_limit" "imeout") "")
  (pair (frame "\",\n            \"analysis reached the configured product-state limit\",\n        ),\n        BackendStatus::Timeout => (\n            Verdict::Unknown,\n            None,\n            \"match."
    (branch 't' 's' "imeout" "tate_limit") "")
  (frame "\",\n            \"analysis reached the configured timeout\",\n        ),\n        BackendStatus::Unsupported => (\n            Verdict::Unknown,\n            None,\n            \"match.unsupported\",\n            \"this backend does not implement this entry point directly (internal error)\",\n        ),\n    };\n    let mut report = base_report(\n        Query::Match,\n        verdict,\n        witness,\n        id,\n        message,\n        nfa.states.len(),\n        None,\n        outcome,\n        config,\n        parse_elapsed,\n        build_elapsed,\n        backend,\n    );\n    if report.verdict == Verdict::"
    (branch 'N' 'Y' "o" "es") " {\n        report.diagnostic.input = Some(input.to_owned());\n    }\n    report\n}\n"))))

def statusText := printCode statusGrammar (true,true,true,true,true)

def baseGrammar : Codec (Bool × Bool) :=
  pair (frame "fn base_report(\n    query: Query,\n    verdict: Verdict,\n    witness: Option<Witness>,\n    id: &str,\n    message: &str,\n    left_states: usize,\n    right_states: Option<usize>,\n    outcome: BackendResult,\n    config: &Config,\n    parse_elapsed: Duration,\n    build_elapsed: Duration,\n    backend: &dyn RelationBackend,\n) -> Report {\n    let mut timings = Timings {\n        parsing_ms: parse_elapsed.as_millis(),\n        automata_build_ms: build_elapsed.as_millis(),\n        backend_ms: outcome.analysis_ms,\n        witness_extraction_ms: outcome.witness_extraction_ms,\n        ..Timings::default()\n    };\n    timings.refresh_total();\n    Report {\n        schema_version: \"1\",\n        tool_version: env!(\"CARGO_PKG_VERSION\"),\n        backend: BackendInfo {\n            name: backend.name().to_owned(),\n            version: backend.version().to_owned(),\n            orientation: backend.orientation().to_owned(),\n            orientation_selection: backend.orientation_selection(),\n        },\n        query,\n        verdict,\n        witness,\n        diagnostic: Diagnostic {\n            id: id.to_owned(),\n            message: message.to_owned(),\n            input: None,\n            error: None,\n            assumptions: assumptions(config),\n        },\n        statistics: Statistics {\n            left_nfa_states: left_states,\n            right_nfa_states: right_states,\n            visited_product_states: outcome."
    (branch 'v' 'g' "isited_states," "enerated_transitions,") "")
  (frame "\n            generated_transitions: outcome."
    (branch 'g' 'v' "enerated_transitions," "isited_states,") "\n            max_product_states: config.max_product_states,\n            timeout_ms: config.timeout_ms,\n            alphabet: config.alphabet,\n            timings,\n        },\n        semantics: semantics(config, backend),\n    }\n}\n")

def baseText := printCode baseGrammar (true,true)

def unsupportedGrammar : Codec (Bool × Bool) :=
  pair (frame "fn unsupported_report(\n    query: Query,\n    input: &str,\n    error: FrontendError,\n    config: &Config,\n    parse_elapsed: Duration,\n    backend: &dyn RelationBackend,\n) -> Report {\n    Report {\n        schema_version: \"1\",\n        tool_version: env!(\"CARGO_PKG_VERSION\"),\n        backend: BackendInfo {\n            name: backend.name().to_owned(),\n            version: backend.version().to_owned(),\n            orientation: backend.orientation().to_owned(),\n            orientation_selection: None,\n        },\n        query,\n        verdict: Verdict::Un"
    (branch 's' 'k' "upported" "nown") "")
  (frame ",\n        witness: None,\n        diagnostic: Diagnostic {\n            id: \"RR_UNSUPPORTED\".to_owned(),\n            message: error.message.clone(),\n            input: "
    (branch 'S' 'N' "ome(input.to_owned())" "one") ",\n            error: Some(error),\n            assumptions: assumptions(config),\n        },\n        statistics: Statistics {\n            left_nfa_states: 0,\n            right_nfa_states: None,\n            visited_product_states: 0,\n            generated_transitions: 0,\n            max_product_states: config.max_product_states,\n            timeout_ms: config.timeout_ms,\n            alphabet: config.alphabet,\n            timings: {\n                let mut timings = Timings {\n                    parsing_ms: parse_elapsed.as_millis(),\n                    ..Timings::default()\n                };\n                timings.refresh_total();\n                timings\n            },\n        },\n        semantics: semantics(config, backend),\n    }\n}\n")

def unsupportedText := printCode unsupportedGrammar (true,true)

abbrev StatusCode := Bool × Bool × Bool × Bool × Bool
abbrev Program := StatusCode × (Bool × Bool) × (Bool × Bool)
def original : Program := ((true,true,true,true,true),(true,true),(true,true))

structure Output where
  verdict : Kind
  witness : Option Data
  id : String
  input : Option String
  left : Nat
  visited : Nat
  generated : Nat
  cap : Nat
  deadline : Nat

def claim : Kind → Option Bool
  | .yes => some true
  | .no => some false
  | _ => none

def fields (p : StatusCode) (q : AnalysisReport.Program) (s : String) :
    Stop → Kind × Option Data × String
  | .decided true => (if p.1 then .yes else .no, some (AnalysisReport.witness q s), "match.yes")
  | .decided false => (if p.2.1 then .no else .yes, none, "match.no")
  | .stateLimit _ => (.unknown, none, if p.2.2.1 then "match.state_limit" else "match.timeout")
  | .timeout => (.unknown, none, if p.2.2.2.1 then "match.timeout" else "match.state_limit")

def render (p : Program) (q : AnalysisReport.Program) (left cap d : Nat)
    (s : String) (r : Report) : Output :=
  let (v,w,id) := fields p.1 q s r.stop
  let mention := if p.1.2.2.2.2 then v == .no else v == .yes
  ⟨v,w,id,if mention then some s else none,left,
    if p.2.1.1 then r.position.seen.card else r.transitions,
    if p.2.1.2 then r.transitions else r.position.seen.card,cap,d⟩

def unsupported (p : Program) (cap d : Nat) : Output :=
  ⟨if p.2.2.1 then .unsupported else .unknown,none,"RR_UNSUPPORTED",
    if p.2.2.2 then some "regex" else none,0,0,0,cap,d⟩

theorem original_text :
    decode statusGrammar statusText = some original.1 ∧
    decode baseGrammar baseText = some original.2.1 ∧
    decode unsupportedGrammar unsupportedText = some original.2.2 :=
  ⟨roundtrip _ _,roundtrip _ _,roundtrip _ _⟩

theorem projection (left cap d : Nat) (s : String) (r : Report) :
    let o := render original AnalysisReport.original left cap d s r
    o.visited = r.position.seen.card ∧ o.generated = r.transitions ∧
    (o.witness = some ⟨s,"in_language",s.length⟩ ↔ r.stop = .decided true) ∧
    (o.input = some s ↔ r.stop = .decided false) ∧
    (o.id = "match.timeout" ↔ r.stop = .timeout) ∧
    (o.id = "match.state_limit" ↔ ∃ key, r.stop = .stateLimit key) := by
  cases hs : r.stop with
  | decided b => cases b <;> simp [render, original, hs, fields, AnalysisReport.exact_witness]
  | timeout | stateLimit => simp [render, original, hs, fields]

theorem front_end (cap d : Nat) :
    unsupported original cap d =
      ⟨.unsupported,none,"RR_UNSUPPORTED",some "regex",0,0,0,cap,d⟩ := rfl

end RegexRel.AnalysisDispatch
