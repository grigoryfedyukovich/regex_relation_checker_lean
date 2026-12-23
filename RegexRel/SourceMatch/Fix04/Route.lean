module
public import RegexRel.SourceMatch.Fix04

/-! Admission of the forward component images from the same Fix 04 process.
The indices are stable positions in the versioned pin tables. -/
@[expose] public section
namespace RegexRel.SourceMatch.Fix04

def runner : RegexRel.SourceMatch.PublicPin.Body :=
  PublicPin.cliBodies[2]'(by decide)

theorem PublicPin.library_bound {f : RegexRel.SourceMatch.PublicPin.Files} {p}
    (ok : PublicPin.load f = some p) :
    RegexRel.SourceMatch.PublicPin.Image f.nfa.mir PublicPin.pinBodies :=
  (PublicPin.images ok).1

theorem ProcessPin.nfa_bound {f : RegexRel.SourceMatch.ProcessPin.Files} {p}
    (ok : ProcessPin.load f = some p) :
    NfaPin.load f.builtin.publicFiles.nfa = some p :=
  PublicPin.nfa_bound (ProcessPin.public_bound ok)

theorem ProcessPin.run_bound {f : RegexRel.SourceMatch.ProcessPin.Files} {p}
    (ok : ProcessPin.load f = some p) :
    ∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      RegexRel.SourceMatch.PublicPin.Bound runner (Artifact.rows text) := by
  obtain ⟨text, eq, yes⟩ := (PublicPin.images (ProcessPin.public_bound ok)).2
  exact ⟨text, eq, yes _ (List.mem_of_getElem? (show PublicPin.cliBodies[2]? = some runner from rfl))⟩

end RegexRel.SourceMatch.Fix04
