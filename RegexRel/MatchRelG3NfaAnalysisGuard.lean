module

public import Std

@[expose] public section

namespace RegexRel.MatchRelG3NfaAnalysisGuard

/-- One-based source line number in pinned analysis.rs. -/
def firstLine : Nat := 1771

/-- Complete original replay validator, both Match analysis entries, and the
Match-specific verdict/report constructor. The blank lines are part of the span. -/
def guardedLines : List String := [
  r#"fn validate_match_witness(report: &mut Report, nfa: &Nfa, input: &str) -> Result<(), AnalyzeError> {"#,
  r#"    if !matches!(report.verdict, Verdict::Yes | Verdict::No) {"#,
  r#"        return Ok(());"#,
  r#"    }"#,
  r#"    let started = Instant::now();"#,
  r#"    let actually_matches = nfa.matches(input);"#,
  r#"    let claimed_matches = report.verdict == Verdict::Yes;"#,
  r#"    if actually_matches != claimed_matches {"#,
  r#"        return Err(AnalyzeError::Internal(format!("#,
  r#"            "match({input:?}) reported {claimed_matches} but independent NFA \"#,
  r#"             replay says {actually_matches}""#,
  r#"        )));"#,
  r#"    }"#,
  r#"    if let Some(witness) = report.witness.as_mut() {"#,
  r#"        witness.relation = relation::IN_LANGUAGE.to_owned();"#,
  r#"    }"#,
  r#"    report.statistics.timings.witness_validation_ms = started.elapsed().as_millis();"#,
  r#"    report.statistics.timings.refresh_total();"#,
  r#"    Ok(())"#,
  r#"}"#,
  r#""#,
  r#"pub fn analyze_match(pattern: &str, input: &str, config: &Config) -> Result<Report, AnalyzeError> {"#,
  r#"    analyze_match_with_backend(pattern, input, config, &AutomataBackend)"#,
  r#"}"#,
  r#""#,
  r#"pub fn analyze_match_with_backend("#,
  r#"    pattern: &str,"#,
  r#"    input: &str,"#,
  r#"    config: &Config,"#,
  r#"    backend: &dyn RelationBackend,"#,
  r#") -> Result<Report, AnalyzeError> {"#,
  r#"    let parse_started = Instant::now();"#,
  r#"    let expr = match parse(pattern, config) {"#,
  r#"        Ok(expr) => expr,"#,
  r#"        Err(error) if error.kind == FrontendErrorKind::Unsupported => {"#,
  r#"            return Ok(unsupported_report("#,
  r#"                Query::Match,"#,
  r#"                "regex","#,
  r#"                error,"#,
  r#"                config,"#,
  r#"                parse_started.elapsed(),"#,
  r#"                backend,"#,
  r#"            ));"#,
  r#"        }"#,
  r#"        Err(error) => return Err(error.into()),"#,
  r#"    };"#,
  r#"    let parse_elapsed = parse_started.elapsed();"#,
  r#""#,
  r#"    let build_started = Instant::now();"#,
  r#"    let nfa = Nfa::from_expr(&expr);"#,
  r#"    let build_elapsed = build_started.elapsed();"#,
  r#""#,
  r#"    let outcome = backend.match_input(&expr, &nfa, input, config);"#,
  r#"    let mut report = report_from_match_outcome("#,
  r#"        &nfa,"#,
  r#"        input,"#,
  r#"        outcome,"#,
  r#"        config,"#,
  r#"        parse_elapsed,"#,
  r#"        build_elapsed,"#,
  r#"        backend,"#,
  r#"    );"#,
  r#"    validate_match_witness(&mut report, &nfa, input)?;"#,
  r#"    Ok(report)"#,
  r#"}"#,
  r#""#,
  r#"fn report_from_match_outcome("#,
  r#"    nfa: &Nfa,"#,
  r#"    input: &str,"#,
  r#"    outcome: BackendResult,"#,
  r#"    config: &Config,"#,
  r#"    parse_elapsed: Duration,"#,
  r#"    build_elapsed: Duration,"#,
  r#"    backend: &dyn RelationBackend,"#,
  r#") -> Report {"#,
  r#"    let (verdict, witness, id, message) = match outcome.status {"#,
  r#"        BackendStatus::Found => ("#,
  r#"            Verdict::Yes,"#,
  r#"            outcome"#,
  r#"                .witness"#,
  r#"                .clone()"#,
  r#"                .map(|w| Witness::new(w, relation::IN_LANGUAGE)),"#,
  r#"            "match.yes","#,
  r#"            "input belongs to the language","#,
  r#"        ),"#,
  r#"        BackendStatus::Exhausted => ("#,
  r#"            Verdict::No,"#,
  r#"            None,"#,
  r#"            "match.no","#,
  r#"            "input does not belong to the language","#,
  r#"        ),"#,
  r#"        BackendStatus::StateLimit => ("#,
  r#"            Verdict::Unknown,"#,
  r#"            None,"#,
  r#"            "match.state_limit","#,
  r#"            "analysis reached the configured product-state limit","#,
  r#"        ),"#,
  r#"        BackendStatus::Timeout => ("#,
  r#"            Verdict::Unknown,"#,
  r#"            None,"#,
  r#"            "match.timeout","#,
  r#"            "analysis reached the configured timeout","#,
  r#"        ),"#,
  r#"        BackendStatus::Unsupported => ("#,
  r#"            Verdict::Unknown,"#,
  r#"            None,"#,
  r#"            "match.unsupported","#,
  r#"            "this backend does not implement this entry point directly (internal error)","#,
  r#"        ),"#,
  r#"    };"#,
  r#"    let mut report = base_report("#,
  r#"        Query::Match,"#,
  r#"        verdict,"#,
  r#"        witness,"#,
  r#"        id,"#,
  r#"        message,"#,
  r#"        nfa.states.len(),"#,
  r#"        None,"#,
  r#"        outcome,"#,
  r#"        config,"#,
  r#"        parse_elapsed,"#,
  r#"        build_elapsed,"#,
  r#"        backend,"#,
  r#"    );"#,
  r#"    if report.verdict == Verdict::No {"#,
  r#"        report.diagnostic.input = Some(input.to_owned());"#,
  r#"    }"#,
  r#"    report"#,
  r#"}"#]

def guard (text : List String) : Bool :=
  decide (((text.drop (firstLine - 1)).take guardedLines.length) = guardedLines)

set_option maxRecDepth 4096 in
theorem guard_passes_iff (text : List String) :
    guard text = true ↔ (text.drop (firstLine - 1)).take guardedLines.length = guardedLines := by
  unfold guard
  exact decide_eq_true_iff

theorem checked_line {text : List String} (accepted : guard text = true)
    {i : Nat} (inside : i < guardedLines.length) :
    text[firstLine - 1 + i]? = guardedLines[i]? := by
  have slice := (guard_passes_iff text).mp accepted
  have line := congrArg (fun rows : List String => rows[i]?) slice
  simpa only [List.getElem?_take_of_lt inside, List.getElem?_drop] using line

theorem rejects_wrong_line {text : List String} {i : Nat} (inside : i < guardedLines.length)
    (wrong : text[firstLine - 1 + i]? ≠ guardedLines[i]?) : guard text = false := by
  cases result : guard text with
  | false => rfl
  | true => exact False.elim (wrong (checked_line result inside))

theorem changed_line_rejected {text : List String} (accepted : guard text = true)
    {i : Nat} (inside : i < guardedLines.length) (replacement : String)
    (different : text[firstLine - 1 + i]? ≠ some replacement) :
    guard (text.set (firstLine - 1 + i) replacement) = false := by
  have same := checked_line accepted inside
  have present : firstLine - 1 + i < text.length := by
    apply (List.getElem?_eq_some_iff.mp (same.trans (List.getElem?_eq_getElem inside))).choose
  apply rejects_wrong_line inside
  rw [List.getElem?_set_self present, ← same]
  exact Ne.symm different

theorem guarded_length : guardedLines.length = 129 := by decide +kernel

theorem missing_suffix_rejected {text : List String}
    (truncated : text.length < firstLine - 1 + guardedLines.length) :
    guard text = false := by
  cases result : guard text with
  | false => rfl
  | true =>
    have size := congrArg List.length ((guard_passes_iff text).mp result)
    simp only [List.length_take, List.length_drop] at size
    rw [guarded_length] at size truncated
    omega

end RegexRel.MatchRelG3NfaAnalysisGuard
