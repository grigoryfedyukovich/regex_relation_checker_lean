module

public import RegexRel.SourceRelation.Checked.ClapArgumentOrder
public import RegexRel.SourceRelation.Checked.ArgumentStream

/-! Bind the ordered startup error to the selected argv and to an exact
stderr observation or strict file cut. Configuration and analysis evidence
are unreachable in this branch. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.OrderedArgumentStream

open SourceMatch SourceMatch.Trust SourceMatch.Resource RelationEvidence
open RecordCommand (Input)
open ClapRejection (Claim)
open ClapArgumentOrder (selected)
open ClapStream (observed)
open StreamLimit (cut writeAll)

def check (p : FailureRoute.Program cli) (limited : Bool) (x : Input) : Option Claim := do
  let c ← selected p x.probe x.files x.args
  guard (x.config = .defaults ∧ x.clock = .empty ∧ x.wire = none ∧ observed limited c x)
  return c

variable {p : FailureRoute.Program cli} {x : Input} {c : Claim} {limited : Bool}

theorem check_iff :
    check p limited x = some c ↔
      selected p x.probe x.files x.args = some c ∧
      x.config = .defaults ∧ x.clock = .empty ∧ x.wire = none ∧ observed limited c x := by
  constructor
  · intro h
    unfold check at h
    obtain ⟨v, sel, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, g, eq⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj eq
    refine ⟨sel, ?_⟩
    by_contra bad
    simp [guard, bad] at g
  · rintro ⟨sel, good⟩
    simp [check, guard, sel, good]

theorem paired (p : FailureRoute.Program cli) (q : FailureRoute.Program other)
    (limited : Bool) (x : Input) :
    check p limited x = check q limited x := by
  simp only [check, ClapArgumentOrder.paired_selection p q x.probe x.files x.args]

theorem before_config (ok : check p limited x = some c) :
    DiagnosticRoute.selection p x.probe x.files x.args = .ok c.argv ∧
    StartupVectors.recognize c.argv = none ∧
    x.config = .defaults ∧ x.clock = .empty ∧ x.wire = none ∧
    x.native.status = 2 ∧ x.native.out = .empty := by
  obtain ⟨sel, cfg, clk, wire, h⟩ := check_iff.mp ok
  obtain ⟨_, _, argv, diagnostic⟩ := (ClapArgumentOrder.selected_iff _ _ _ _ _).mp sel
  refine ⟨argv, ClapArgumentOrder.no_dispatch diagnostic, cfg, clk, wire, ?_⟩
  unfold observed at h
  split at h
  · exact ⟨h.1,h.2.1⟩
  · simp [h, ClapRejection.expected]

theorem later_evidence_rejected (p : FailureRoute.Program cli) (limited : Bool) (x : Input)
    (later : x.config ≠ .defaults ∨ x.clock ≠ .empty ∨ x.wire ≠ none) :
    check p limited x = none := by
  cases h : check p limited x with
  | none => rfl
  | some c =>
    obtain ⟨_, cfg, clock, wire, _⟩ := check_iff.mp h
    rcases later with bad | bad | bad <;> contradiction

theorem benchmark_failure (p : FailureRoute.Program cli) (limited : Bool) (x : Input)
    (msg : String) (stopped : DiagnosticRoute.selection p x.probe x.files x.args = .error msg) :
    check p limited x = none := by
  cases h : check p limited x with
  | none => rfl
  | some c =>
    have picked := (before_config h).1
    simp [stopped] at picked

theorem complete :
    check p false x = some c ↔
      selected p x.probe x.files x.args = some c ∧ x.config = .defaults ∧
      x.clock = .empty ∧ x.wire = none ∧ x.native = ClapRejection.expected c := by
  simp only [check_iff, observed, Bool.false_eq_true, ↓reduceIte]

theorem strict :
    check p true x = some c ↔
      selected p x.probe x.files x.args = some c ∧
      x.config = .defaults ∧ x.clock = .empty ∧ x.wire = none ∧
      x.native.status = 2 ∧ x.native.out = .empty ∧ cut c.stderr.toUTF8 x.native.err = true := by
  simp only [check_iff, observed, ↓reduceIte]

theorem inferred (ok : check p true x = some c) (k : Nat) :
    ((writeAll k [c.stderr.toUTF8]).bytes = x.native.err ∧
      (writeAll k [c.stderr.toUTF8]).failedAt ≠ none) ↔ k = x.native.err.size := by
  have short := (strict.mp ok).2.2.2.2.2.2
  rw [StreamLimit.infer]
  simp only [StreamLimit.flatten, ByteArray.append_empty, short, true_and]

theorem disjoint (ok : check p true x = some c) : check p false x = none := by
  cases h : check p false x with
  | none => rfl
  | some d =>
    obtain ⟨sel, _, _, _, _, _, short⟩ := strict.mp ok
    obtain ⟨other, _, _, _, full⟩ := complete.mp h
    obtain rfl := Option.some.inj (sel.symm.trans other)
    have cut := (StreamLimit.cut_iff _ _).mp short
    simp [full, ClapRejection.expected] at cut

/-- A capture for a different full diagnostic cannot be substituted for
the one selected by the ordered parser. This includes a diagnostic that
an inherited recognizer predicted for the same vector. -/
theorem competing_stderr_none (sel : selected p x.probe x.files x.args = some c)
    {other : Claim} (observesOther : x.native = ClapRejection.expected other)
    (different : c.stderr.toUTF8 ≠ other.stderr.toUTF8) : check p false x = none := by
  cases h : check p false x with
  | none => rfl
  | some d =>
    obtain ⟨self, _, _, _, full⟩ := complete.mp h
    obtain rfl := Option.some.inj (sel.symm.trans self)
    exact False.elim (different (congrArg InterruptedProcess.Native.err (full.symm.trans observesOther)))

theorem records_none {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
    (program : CharsetRelation.Program pg) (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir)
    (a : BudgetedHeaders.Limit)
    (ok : check program.base.base.route.original limited x = some c) :
    RecordCommand.check program help x a = none ∧ StreamRecord.check program help x a = none := by
  obtain ⟨picked, parsed, cfg, _, _, _, _⟩ := before_config ok
  have select : RecordCommand.selected program.base.base.route x = .ok c.argv := picked
  have preflight : FileCommand.preflight x.config (RecordCommand.selected program.base.base.route x) =
      false := by simp [FileCommand.preflight, select, parsed]
  have issue : RecordCommand.issue x.config (RecordCommand.selected program.base.base.route x) =
      none := by simp [RecordCommand.issue, cfg]
  constructor
  · cases h : RecordCommand.check program help x a with
    | none => rfl
    | some r =>
      obtain ⟨_, _, _, _, ran, _⟩ := (RecordCommand.check_iff program help).mp h
      simp [RecordCommand.run, preflight, RecordCommand.stop, issue] at ran
  · cases h : StreamRecord.check program help x a with
    | none => rfl
    | some r =>
      obtain ⟨_, _, _, _, _, ran, _, _⟩ := (StreamRecord.check_iff program help).mp h
      simp [StreamRecord.run, StreamRecord.gate, preflight, issue] at ran

end RegexRel.SourceRelation.Checked.OrderedArgumentStream
