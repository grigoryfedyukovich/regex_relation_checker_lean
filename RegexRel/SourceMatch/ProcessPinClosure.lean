module

public import RegexRel.SourceMatch.ProcessPinCalls

/-!
# Closed call-site certificate

The kernel checks the complete fixed list. The statement quantifies over
every listed project edge, including trait dispatch alternatives and
library callbacks. Selecting the project calls and interpreting Rust
dispatch remain frontend responsibilities.
-/

@[expose] public section
namespace RegexRel.SourceMatch.ProcessPin.Calls

open PublicPin (Body Block Bound)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private theorem chunk0_ok : chunk0.all Site.check = true := by decide +kernel

private theorem chunk1_ok : chunk1.all Site.check = true := by decide +kernel

private theorem chunk2_ok : chunk2.all Site.check = true := by decide +kernel

private theorem chunk3_ok : chunk3.all Site.check = true := by decide +kernel

private theorem chunk4_ok : chunk4.all Site.check = true := by decide +kernel

private theorem chunk5_ok : chunk5.all Site.check = true := by decide +kernel

private theorem chunk6_ok : chunk6.all Site.check = true := by decide +kernel

private theorem chunk7_ok : chunk7.all Site.check = true := by decide +kernel

private theorem chunk8_ok : chunk8.all Site.check = true := by decide +kernel

private theorem chunk9_ok : chunk9.all Site.check = true := by decide +kernel

private theorem chunk10_ok : chunk10.all Site.check = true := by decide +kernel

private theorem chunk11_ok : chunk11.all Site.check = true := by decide +kernel

private theorem chunk12_ok : chunk12.all Site.check = true := by decide +kernel

private theorem chunk13_ok : chunk13.all Site.check = true := by decide +kernel

theorem certificate : check = true := by
  simp only [check, sites, List.all_append,
    chunk0_ok, chunk1_ok, chunk2_ok, chunk3_ok, chunk4_ok, chunk5_ok, chunk6_ok, chunk7_ok, chunk8_ok, chunk9_ok, chunk10_ok, chunk11_ok, chunk12_ok, chunk13_ok, Bool.and_true]

theorem resolved {f : Files} {p} (pin : load f = some p) {s} (inside : s ∈ sites) :
    (∃ (text : String) (b : Body) (op : Block), s.source.image f = text.toUTF8 ∧
      Bound b (Artifact.rows text) ∧ b.first = s.source.line ∧
      b.blocks[s.pc]? = some op ∧ op.terminator = s.term) ∧
    s.callees ≠ [] ∧ ∀ r ∈ s.callees,
      ∃ (text : String) (b : Body), r.image f = text.toUTF8 ∧
        Bound b (Artifact.rows text) ∧ b.first = r.line :=
  ⟨Site.caller pin (checked certificate inside), Site.nonempty (checked certificate inside),
    fun _ mem => closed pin certificate inside mem⟩

end RegexRel.SourceMatch.ProcessPin.Calls
