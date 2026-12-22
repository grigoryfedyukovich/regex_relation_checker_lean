module

public import RegexRel.SourceRelation.Checked.ClapRejection
public import RegexRel.SourceRelation.Checked.RecordCommand
public import RegexRel.SourceRelation.Checked.StreamLimit

/-! A startup error precedes the configuration read. The complete and
strict-prefix protocols use disjoint observations. On a file-limited
stderr the Clap exit remains 2 even when the diagnostic is truncated. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.ClapStream
open SourceMatch
open RecordCommand (Input)
open ClapRejection (Claim selected expected)
open StreamLimit (cut writeAll)

def observed (limited : Bool) (c : Claim) (x : Input) : Prop :=
  if limited then
    x.native.status = 2 ∧ x.native.out = .empty ∧ cut c.stderr.toUTF8 x.native.err = true
  else x.native = expected c

instance (limited : Bool) (c : Claim) (x : Input) : Decidable (observed limited c x) := by
  unfold observed
  split <;> infer_instance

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
  simp only [check, ClapRejection.paired_selection p q x.probe x.files x.args]

theorem before_config (ok : check p limited x = some c) :
    DiagnosticRoute.selection p x.probe x.files x.args = .ok c.argv ∧
    StartupVectors.recognize c.argv = none ∧
    x.config = .defaults ∧ x.clock = .empty ∧ x.wire = none ∧
    x.native.status = 2 ∧ x.native.out = .empty := by
  obtain ⟨sel,cfg,clk,wire,h⟩ := check_iff.mp ok
  refine ⟨((ClapRejection.selected_iff _ _ _ _ _).mp sel).2.2.1,
    ClapRejection.selected_disjoint p _ _ _ sel,cfg,clk,wire,?_⟩
  unfold observed at h
  split at h
  · exact ⟨h.1,h.2.1⟩
  · simp [h,expected]

theorem complete :
    check p false x = some c ↔ x.config = .defaults ∧
      ClapRejection.check p x.probe x.files x.args x.clock x.wire x.native = some c := by
  rw [check_iff,ClapRejection.check_iff]
  simp only [observed,Bool.false_eq_true,↓reduceIte]
  exact and_left_comm

theorem inferred (ok : check p true x = some c) (k : Nat) :
    ((writeAll k [c.stderr.toUTF8]).bytes = x.native.err ∧
      (writeAll k [c.stderr.toUTF8]).failedAt ≠ none) ↔ k = x.native.err.size := by
  have short : cut c.stderr.toUTF8 x.native.err = true := by
    have h := (check_iff.mp ok).2.2.2.2
    simp only [observed,↓reduceIte] at h
    exact h.2.2
  rw [StreamLimit.infer]
  simp only [StreamLimit.flatten,ByteArray.append_empty,short,true_and]

theorem disjoint (ok : check p true x = some c) : check p false x = none := by
  cases eq : check p false x with
  | none => rfl
  | some d =>
    obtain ⟨sel,_,_,_,small⟩ := check_iff.mp ok
    obtain ⟨other,_,_,_,full⟩ := check_iff.mp eq
    obtain rfl := Option.some.inj (sel.symm.trans other)
    simp only [observed,↓reduceIte] at small
    have h := (StreamLimit.cut_iff _ _).mp small.2.2
    simp only [observed,Bool.false_eq_true,↓reduceIte] at full
    simp [full,expected] at h

end RegexRel.SourceRelation.Checked.ClapStream
