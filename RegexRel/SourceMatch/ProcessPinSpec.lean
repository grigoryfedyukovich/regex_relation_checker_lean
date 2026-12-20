module

public import RegexRel.SourceMatch.BuiltinPin

/-! Additional source checks on the artifacts used by the process entry and both renderers. -/

@[expose] public section
namespace RegexRel.SourceMatch.ProcessPin

structure Files where
  builtin : BuiltinPin.Files

structure File where
  name : String
  read : Files → ByteArray
  size : Nat
  digest : PublicPin.Digest.Value
  spans : List NfaPin.Span

def File.check (a : File) (f : Files) : Bool :=
  let bs := a.read f
  bs.size == a.size && NfaPin.checkSource a.spans bs && PublicPin.Digest.sha256 bs == a.digest

theorem File.check_iff {a : File} {f : Files} :
    a.check f = true ↔
    (a.read f).size = a.size ∧ NfaPin.checkSource a.spans (a.read f) = true ∧
      PublicPin.Digest.sha256 (a.read f) = a.digest := by
  simp [check, and_assoc]

theorem File.text {a : File} {f : Files} (ok : a.check f = true) :
    ∃ s : String, a.read f = s.toUTF8 ∧ ∀ t ∈ a.spans,
      Artifact.join (((Artifact.rows s).drop (t.first - 1)).take t.count) ++ "\n" = t.text := by
  exact NfaPin.source_checked (check_iff.mp ok).2.1

end RegexRel.SourceMatch.ProcessPin
