module

public import RegexRel.SourceRelation.Checked.ClapArgumentRejection
public import RegexRel.SourceRelation.Checked.ClapStream
public import RegexRel.SourceRelation.Checked.StreamRecord

/-! The additional argument rejections reuse the complete and strict
prefix stream predicates. An admitted observation excludes later startup
processing and the previously supported Clap diagnostic route. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.ArgumentStream

open SourceMatch SourceMatch.Trust SourceMatch.Resource RelationEvidence
open RecordCommand (Input)
open ClapRejection (Claim)
open ClapArgumentRejection (selected)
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
    obtain ⟨v,sel,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,g,e⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj e
    refine ⟨sel,?_⟩
    by_contra bad
    simp [guard,bad] at g
  · rintro ⟨sel,good⟩
    simp [check,guard,sel,good]

theorem paired (p : FailureRoute.Program cli) (q : FailureRoute.Program other)
    (limited : Bool) (x : Input) :
    check p limited x = check q limited x := by
  simp only [check, ClapArgumentRejection.paired_selection p q x.probe x.files x.args]

theorem before_config (ok : check p limited x = some c) :
    DiagnosticRoute.selection p x.probe x.files x.args = .ok c.argv ∧
    StartupVectors.recognize c.argv = none ∧
    x.config = .defaults ∧ x.clock = .empty ∧ x.wire = none ∧
    x.native.status = 2 ∧ x.native.out = .empty := by
  obtain ⟨sel,cfg,clk,wire,h⟩ := check_iff.mp ok
  refine ⟨((ClapArgumentRejection.selected_iff _ _ _ _ _).mp sel).2.2.1,
    (ClapArgumentRejection.selected_disjoint p _ _ _ sel).1,cfg,clk,wire,?_⟩
  unfold observed at h
  split at h
  · exact ⟨h.1,h.2.1⟩
  · simp [h,ClapRejection.expected]

theorem complete :
    check p false x = some c ↔ x.config = .defaults ∧
      ClapArgumentRejection.check p x.probe x.files x.args x.clock x.wire x.native = some c := by
  rw [check_iff,ClapArgumentRejection.check_iff]
  simp only [observed,Bool.false_eq_true,↓reduceIte]
  exact and_left_comm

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
  simp only [StreamLimit.flatten,ByteArray.append_empty,short,true_and]

theorem disjoint (ok : check p true x = some c) : check p false x = none := by
  cases eq : check p false x with
  | none => rfl
  | some d =>
    obtain ⟨sel,_,_,_,_,_,small⟩ := strict.mp ok
    obtain ⟨other,_,_,_,full⟩ := check_iff.mp eq
    obtain rfl := Option.some.inj (sel.symm.trans other)
    have h := (StreamLimit.cut_iff _ _).mp small
    simp only [observed,Bool.false_eq_true,↓reduceIte] at full
    simp [full,ClapRejection.expected] at h

theorem legacy_none (ok : check p limited x = some c) (earlierLimited : Bool) :
    ClapStream.check p earlierLimited x = none := by
  have legacy := ClapArgumentRejection.legacy_selected_none p _ _ _ (check_iff.mp ok).1
  simp [ClapStream.check, legacy]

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

end RegexRel.SourceRelation.Checked.ArgumentStream
