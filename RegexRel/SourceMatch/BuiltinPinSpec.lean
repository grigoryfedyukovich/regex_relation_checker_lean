module

public import RegexRel.SourceMatch.PublicPin

/-!
# Additional artifacts for the built-in Rust workers

The prior pin supplies the parser, graph, report and typed CLI projections
and both complete compiler emissions. The library binary file here is the
textual MIR output already required by that pin.
-/

@[expose] public section
namespace RegexRel.SourceMatch.BuiltinPin

structure Files where
  publicFiles : PublicPin.Files
  derivative : ByteArray
  antimirov : ByteArray
  residual : ByteArray
  antichain : ByteArray
  hkc : ByteArray
  minimize : ByteArray
  portfolio : ByteArray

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

end RegexRel.SourceMatch.BuiltinPin
