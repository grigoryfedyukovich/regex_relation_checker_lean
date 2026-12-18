module

public import RegexRel.SliceGrammar

@[expose] public section
namespace RegexRel.AnalysisPoll

open SliceGrammar

def loopGrammar : Codec (Bool × Bool × Bool × Bool × Bool × Bool) :=
  pair (frame "fn nfa_match_input(nfa: &Nfa, input: &str, config: &Config) -> BackendResult {\n    let started = Instant::now();\n    let deadline = Duration::from_millis(config.timeout_ms);\n    let mut subset = nfa.start_subset();\n    let mut seen: HashSet<Vec<usize>> = HashSet::new();\n    seen.insert(subset.clone());\n    let mut generated = 0usize;\n    for ch in input.chars() {\n        if started.elapsed() >"
    (branch '=' ' ' " deadline" "deadline") "")
  (pair (frame " {\n            return BackendResult {\n                status: BackendStatus::Timeout,\n                witness: None,\n                relation: None,\n                visited_states: seen.len(),\n                generated_transitions: generated,\n                analysis_ms: started.elapsed().as_millis(),\n                witness_extraction_ms: 0,\n            };\n        }\n        generated += "
    (branch '1' '0' ";" ";") "")
  (pair (frame "\n        // Always compute the transition for this character first -- only\n        // *then* decide whether the resulting subset can be afforded.\n        // Revisiting an already-seen subset (e.g. a self-loop) never costs\n        // anything and must always be allowed to proceed, even exactly at\n        // the cap; checking `seen.len() >= max_product_states` before\n        // stepping (the previous behavior) rejected every non-empty input\n        // whenever the cap was already reached by the *start* subset alone\n        // -- e.g. `--max-states 1` made every non-empty match UNKNOWN,\n        // regardless of whether the pattern ever actually needed a second\n        // state. Same \"intern\" shape as `ResidualInterner::intern` /\n        // `LinearFormInterner::intern` in derivative.rs/antimirov.rs.\n        let next = nfa.step(&subset, ch);\n        if "
    (branch '!' 's' "seen.contains" "een.contains") "")
  (pair (frame "(&next) {\n            if seen.len() >"
    (branch '=' ' ' " config.max_product_states" "config.max_product_states") "")
  (pair (frame " {\n                return BackendResult {\n                    status: BackendStatus::StateLimit,\n                    witness: None,\n                    relation: None,\n                    visited_states: seen.len(),\n                    generated_transitions: generated,\n                    analysis_ms: started.elapsed().as_millis(),\n                    witness_extraction_ms: 0,\n                };\n            }\n            seen.insert("
    (branch 'n' 's' "ext.clone()" "ubset.clone()") "")
  (frame ");\n        }\n        subset = next;\n    }\n    let analysis_ms = started.elapsed().as_millis();\n    if "
    (branch 'n' '!' "fa.is_accepting" "nfa.is_accepting") "(&subset) {\n        BackendResult {\n            status: BackendStatus::Found,\n            witness: Some(input.to_owned()),\n            relation: Some(relation::IN_LANGUAGE.to_owned()),\n            visited_states: seen.len(),\n            generated_transitions: generated,\n            analysis_ms,\n            witness_extraction_ms: 0,\n        }\n    } else {\n        BackendResult {\n            status: BackendStatus::Exhausted,\n            witness: None,\n            relation: None,\n            visited_states: seen.len(),\n            generated_transitions: generated,\n            analysis_ms,\n            witness_extraction_ms: 0,\n        }\n    }\n}\n")))))

def loopText := printCode loopGrammar (true,true,true,true,true,true)

abbrev Controls := Bool × Bool × Bool × Bool × Bool × Bool
def original : Controls := (true,true,true,true,true,true)

def late (p : Controls) (now deadline : Nat) : Bool :=
  if p.1 then decide (now ≥ deadline) else decide (now > deadline)

def charge (p : Controls) (generated : Nat) := generated + if p.2.1 then 1 else 0
def enter (p : Controls) (known : Bool) := if p.2.2.1 then !known else known
def full (p : Controls) (visited cap : Nat) : Bool :=
  if p.2.2.2.1 then decide (visited ≥ cap) else decide (visited > cap)
def register {α} (p : Controls) (next current : α) := if p.2.2.2.2.1 then next else current
def finish (p : Controls) (accepted : Bool) := if p.2.2.2.2.2 then accepted else !accepted

theorem decoded (s : String) : decode loopGrammar s = some original ↔ s = loopText :=
  decode_iff _ _ _

theorem deadline (now d : Nat) : late original now d = false ↔ now < d := by
  simp [late, original]

theorem capacity (seen cap : Nat) (known : Bool) :
    (enter original known && full original seen cap) = true ↔ known = false ∧ cap ≤ seen := by
  simp [enter, full, original]

theorem guard_boundaries (n : Nat) :
    late original n n = true ∧ full original n n = true ∧
    enter original true = false ∧ charge original n = n+1 ∧
    late (false,true,true,true,true,true) n n = false ∧
    full (true,true,true,false,true,true) n n = false := by
  simp [late, full, enter, charge, original]

end RegexRel.AnalysisPoll
