module

public import RegexRel.SourceMatch.BuiltinPinCalls

/-!
# Closed call-site certificate

The kernel checks the complete fixed list. The statement quantifies over
every listed project edge, including trait dispatch alternatives and
library callbacks. Selecting the project calls and interpreting Rust
dispatch remain frontend responsibilities.
-/

@[expose] public section
namespace RegexRel.SourceMatch.BuiltinPin.Calls

open PublicPin (Body Block Bound)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem certificate : check = true := by decide +kernel

theorem resolved {f : Files} {p} (pin : load f = some p) {s} (inside : s ∈ sites) :
    (∃ (text : String) (b : Body) (op : Block), s.source.image f = text.toUTF8 ∧
      Bound b (Artifact.rows text) ∧ b.first = s.source.line ∧
      b.blocks[s.pc]? = some op ∧ op.terminator = s.term) ∧
    s.callees ≠ [] ∧ ∀ r ∈ s.callees,
      ∃ (text : String) (b : Body), r.image f = text.toUTF8 ∧
        Bound b (Artifact.rows text) ∧ b.first = r.line :=
  ⟨Site.caller pin (checked certificate inside), Site.nonempty (checked certificate inside),
    fun _ mem => closed pin certificate inside mem⟩

end RegexRel.SourceMatch.BuiltinPin.Calls
