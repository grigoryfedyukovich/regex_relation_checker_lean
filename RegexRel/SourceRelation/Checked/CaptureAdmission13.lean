module

public import RegexRel.SourceRelation.Checked.InvocationFiles
public import RegexRel.SourceRelation.Checked.ReleaseEvidence13

/-! The returned certificate and record must come from the semantic and
exit image loaders on the actual relocated inputs. These facts are distinct
from rejection of a changed static table at recompilation time. -/
@[expose] public section
namespace RegexRel.SourceRelation.Checked.CaptureAdmission13

open SourceMatch SourceMatch.Trust

set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

variable {pin : Canonical.Capture}

theorem extend_loaded {r : Relation42.Certificate pin} {c : Command42.Certificate pin}
    (accepted : Command42.extend r = some c) :
    c.relation = r ∧
    SemanticAdmission12.load (Artifact.rows pin.mir) = some c.semantic ∧
    CommandExit13.load (Artifact.rows c.relation.command.trace.cli) = some c.exitSemantic := by
  unfold Command42.extend at accepted
  simp only at accepted
  obtain ⟨callers,hcallers,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨sem,hsem,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨ex,hex,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨routes,hroutes,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨start,hstart,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨json,hjson,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  split at accepted
  · split at accepted
    · split at accepted
      · split at accepted
        · cases accepted
          exact ⟨rfl,hsem,hex⟩
        · contradiction
      · contradiction
    · contradiction
  · contradiction

theorem command_loaded {c : Command42.Certificate pin}
    (accepted : Command42.certify pin = some c) :
    SemanticAdmission12.load (Artifact.rows pin.mir) = some c.semantic ∧
    CommandExit13.load (Artifact.rows c.relation.command.trace.cli) = some c.exitSemantic := by
  obtain ⟨r,_,hr⟩ := Command42.certify_iff.mp accepted
  exact (extend_loaded hr).2

theorem command_refuses_library (pin : Canonical.Capture)
    (refused : SemanticAdmission12.load (Artifact.rows pin.mir) = none) :
    Command42.certify pin = none := by
  cases h : Command42.certify pin with
  | none => rfl
  | some c => have loaded := (command_loaded h).1; rw [refused] at loaded; contradiction

theorem extend_refuses_exit {r : Relation42.Certificate pin}
    (refused : CommandExit13.load (Artifact.rows r.command.trace.cli) = none) :
    Command42.extend r = none := by
  cases h : Command42.extend r with
  | none => rfl
  | some c =>
    obtain ⟨same,_,loaded⟩ := extend_loaded h
    -- The certificate's CLI rows depend on its relation field.
    have eq : (Artifact.rows c.relation.command.trace.cli) = (Artifact.rows r.command.trace.cli) := by rw [same]
    have present : (CommandExit13.load (Artifact.rows r.command.trace.cli)).isSome = true := by
      have ok : (CommandExit13.load (Artifact.rows c.relation.command.trace.cli)).isSome = true := by simp [loaded]
      -- erase the dependent certificate type before changing the row index
      exact Eq.ndrec (motive := fun rows => (CommandExit13.load rows).isSome = true) ok eq
    simp [refused] at present

theorem command_refuses_exit {pin : Canonical.Capture} {r : Relation42.Certificate pin}
    (relation : Relation42.certify pin = some r)
    (refused : CommandExit13.load (Artifact.rows r.command.trace.cli) = none) :
    Command42.certify pin = none := by
  cases h : Command42.certify pin with
  | none => rfl
  | some c =>
    obtain ⟨r',hr',ok⟩ := Command42.certify_iff.mp h
    have eq := Option.some.inj (relation.symm.trans hr')
    subst r'
    rw [extend_refuses_exit refused] at ok
    contradiction

theorem record_relocation {sources : ProcessPin.Files} {lib cli supplementary : ByteArray}
    {libLayout cliLayout : String} {f : Record.Files}
    (accepted : Record.load sources lib cli supplementary libLayout cliLayout = some f) :
    ∃ (l : Fix04.Emission.Certificate .library lib libLayout)
      (c : Fix04.Emission.Certificate .command cli cliLayout),
      Fix04.Emission.load .library lib libLayout = some l ∧
      Fix04.Emission.load .command cli cliLayout = some c ∧
      f.pin.mir = l.image ∧
      f.cert.relation.command.trace.cli.toUTF8 = c.image.toUTF8 ∧
      Command42.certify f.pin = some f.cert := by
  unfold Record.load at accepted
  obtain ⟨l,hl,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨c,hc,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  dsimp only at accepted
  split at accepted
  · contradiction
  · split at accepted
    · obtain ⟨cert,hcert,accepted⟩ := Option.bind_eq_some_iff.mp accepted
      split at accepted
      · split at accepted
        · cases accepted
          exact ⟨l,c,hl,hc,rfl,(Command42.capture cert).2.2.1.symm,hcert⟩
        · contradiction
      · contradiction
    · contradiction

theorem record_loaded {sources : ProcessPin.Files} {lib cli supplementary : ByteArray}
    {libLayout cliLayout : String} {f : Record.Files}
    (accepted : Record.load sources lib cli supplementary libLayout cliLayout = some f) :
    Command42.certify f.pin = some f.cert := by
  obtain ⟨_,_,_,_,_,_,h⟩ := record_relocation accepted
  exact h

theorem record_semantic_loaded {sources : ProcessPin.Files} {lib cli supplementary : ByteArray}
    {libLayout cliLayout : String} {f : Record.Files}
    (accepted : Record.load sources lib cli supplementary libLayout cliLayout = some f) :
    SemanticAdmission12.load (Artifact.rows f.pin.mir) = some f.cert.semantic ∧
    CommandExit13.load (Artifact.rows f.cert.relation.command.trace.cli) = some f.cert.exitSemantic :=
  command_loaded (record_loaded accepted)

theorem utf8_injective {a b : String} (eq : a.toUTF8 = b.toUTF8) : a = b := by
  cases a
  cases b
  simp only [String.toUTF8] at eq
  cases eq
  rfl

theorem record_refuses_library {sources : ProcessPin.Files} {lib cli supplementary : ByteArray}
    {libLayout cliLayout : String} {l : Fix04.Emission.Certificate .library lib libLayout}
    (relocated : Fix04.Emission.load .library lib libLayout = some l)
    (refused : SemanticAdmission12.load (Artifact.rows l.image) = none) :
    Record.load sources lib cli supplementary libLayout cliLayout = none := by
  cases h : Record.load sources lib cli supplementary libLayout cliLayout with
  | none => rfl
  | some f =>
    obtain ⟨l',_,hl',_,same,_,hc⟩ := record_relocation h
    have eq := Option.some.inj (relocated.symm.trans hl')
    subst l'
    have denied : SemanticAdmission12.load (Artifact.rows f.pin.mir) = none := by rw [same,refused]
    rw [command_refuses_library f.pin denied] at hc
    contradiction

theorem record_refuses_exit {sources : ProcessPin.Files} {lib cli supplementary : ByteArray}
    {libLayout cliLayout : String} {c : Fix04.Emission.Certificate .command cli cliLayout}
    (relocated : Fix04.Emission.load .command cli cliLayout = some c)
    (refused : CommandExit13.load (Artifact.rows c.image) = none) :
    Record.load sources lib cli supplementary libLayout cliLayout = none := by
  cases h : Record.load sources lib cli supplementary libLayout cliLayout with
  | none => rfl
  | some f =>
    obtain ⟨_,c',_,hc',_,same,hcert⟩ := record_relocation h
    have eq := Option.some.inj (relocated.symm.trans hc')
    subst c'
    have same' := utf8_injective same
    have denied : CommandExit13.load (Artifact.rows f.cert.relation.command.trace.cli) = none := by rw [same',refused]
    have loaded := (command_loaded hcert).2
    rw [denied] at loaded
    contradiction

theorem record_refuses_static {sources : ProcessPin.Files} {lib cli supplementary : ByteArray}
    {libLayout cliLayout : String} (bad : SemanticAdmission12.admit Fix04.PublicPin.pinBodies = false) :
    Record.load sources lib cli supplementary libLayout cliLayout = none := by
  cases h : Record.load sources lib cli supplementary libLayout cliLayout with
  | none => rfl
  | some f =>
    have loaded := record_loaded h
    rw [ReleaseEvidence13.reject_bad_semantics f.pin bad] at loaded
    contradiction

theorem record_refuses_raw {sources : ProcessPin.Files} {lib cli supplementary : ByteArray}
    {libLayout cliLayout : String}
    (bad : Fix04.Emission.load .library lib libLayout = none ∨
      Fix04.Emission.load .command cli cliLayout = none) :
    Record.load sources lib cli supplementary libLayout cliLayout = none := by
  cases h : Record.load sources lib cli supplementary libLayout cliLayout with
  | none => rfl
  | some f =>
    obtain ⟨l,c,hl,hc,_,_,_⟩ := record_relocation h
    rcases bad with bad | bad
    · rw [bad] at hl; contradiction
    · rw [bad] at hc; contradiction

theorem record_verified {sources : ProcessPin.Files} {lib cli supplementary : ByteArray}
    {libLayout cliLayout : String} {f : Record.Files}
    (accepted : Record.load sources lib cli supplementary libLayout cliLayout = some f) :
    Command42.certify f.pin = some f.cert ∧
    SemanticAdmission12.load (Artifact.rows f.pin.mir) = some f.cert.semantic ∧
    CommandExit13.load (Artifact.rows f.cert.relation.command.trace.cli) = some f.cert.exitSemantic ∧
    ReleaseEvidence13.Verified f.cert :=
  ⟨record_loaded accepted,(record_semantic_loaded accepted).1,
    (record_semantic_loaded accepted).2,ReleaseEvidence13.verified f.cert⟩

end RegexRel.SourceRelation.Checked.CaptureAdmission13
