module

public import RegexRel.AnalysisExecute

@[expose] public section
namespace RegexRel.AnalysisValidate

open SliceGrammar

def validatorGrammar : Codec (Bool × Bool × Bool) :=
  pair (frame "fn validate_match_witness(report: &mut Report, nfa: &Nfa, input: &str) -> Result<(), AnalyzeError> {\n    if !matches!(report.verdict, Verdict::Yes | Verdict::No) {\n        return Ok(());\n    }\n    let started = Instant::now();\n    let actually_matches = nfa.matches(input);\n    let claimed_matches = report.verdict == Verdict::"
    (branch 'Y' 'N' "es" "o") "")
  (pair (frame ";\n    if actually_matches "
    (branch '!' '=' "= claimed_matches" "= claimed_matches") "")
  (frame " {\n        return Err(AnalyzeError::Internal(format!(\n            \"match({input:?}) reported {claimed_matches} but independent NFA \\\n             replay says {actually_matches}\"\n        )));\n    }\n    if let Some(witness) = report.witness.as_mut() {\n        witness.relation = relation::"
    (branch 'I' 'L' "N_LANGUAGE" "EFT_ONLY") ".to_owned();\n    }\n    report.statistics.timings.witness_validation_ms = started.elapsed().as_millis();\n    report.statistics.timings.refresh_total();\n    Ok(())\n}\n"))

def validatorText := printCode validatorGrammar (true,true,true)

abbrev Program := Bool × Bool × Bool
def original : Program := (true,true,true)

theorem decoded (s : String) : decode validatorGrammar s = some original ↔ s = validatorText :=
  decode_iff _ _ _

/-- The caller projects a verdict to an optional Boolean and supplies the
independent replay as a thunk. Errors preserve both Boolean operands. -/
def check {α : Type} (p : Program) (update : α → String → α) (tag : String)
    (claim : Option Bool) (witness : Option α) (replay : Unit → Option (Bool × Nat)) :
    Option (Except (Bool × Bool) (Option α)) :=
  match claim with
  | none => some (.ok witness)
  | some yes => do
    let (actual,_) ← replay ()
    let claimed := if p.1 then yes else !yes
    if (if p.2.1 then actual != claimed else actual == claimed) then
      return .error (claimed,actual)
    else return .ok (witness.map fun w => update w (if p.2.2 then tag else "left_only"))

theorem bypass {α} (p : Program) (u : α → String → α) (tag : String) (w : Option α)
    (replay : Unit → Option (Bool × Nat)) :
    check p u tag none w replay = some (.ok w) := rfl

theorem agreement {α} (u : α → String → α) (tag : String) (w : Option α)
    (b : Bool) (replay : Unit → Option (Bool × Nat)) :
    check original u tag (some b) w replay =
      some (.ok (w.map (fun a => u a tag))) ↔ ∃ k, replay () = some (b,k) := by
  cases h : replay () with
  | none => simp [check,h]
  | some result =>
    rcases result with ⟨a,k⟩
    cases a <;> cases b <;> simp [check,h,original]

theorem disagreement {α} (u : α → String → α) (tag : String) (w : Option α)
    (b a : Bool) (replay : Unit → Option (Bool × Nat)) :
    check original u tag (some b) w replay = some (.error (b,a)) ↔
      a ≠ b ∧ ∃ k, replay () = some (a,k) := by
  cases h : replay () with
  | none => simp [check,h]
  | some result =>
    rcases result with ⟨actual,k⟩
    cases actual <;> cases a <;> cases b <;> simp [check,h,original]

theorem flipped_comparison :
    check (true,false,true) (fun (_ : Nat) _ => 0) "in_language" (some true) none
      (fun _ => some (false,0)) = some (.ok none) ∧
    check original (fun (_ : Nat) _ => 0) "in_language" (some true) none
      (fun _ => some (false,0)) = some (.error (true,false)) := ⟨rfl,rfl⟩

end RegexRel.AnalysisValidate
