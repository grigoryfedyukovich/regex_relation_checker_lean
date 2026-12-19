module

public import RegexRel.SourceMatch.Artifact
public import RegexRel.SourceMatch.Renderer

/-!
# Source and MIR admission for the interval lookup

Admission is deliberately a singleton grammar. The wrapper also checks the
complete manifest, compiler identity and fresh emission. The logical link
below checks the method bytes at their source position, both MIR bodies
and the unique receiver and closure identities. These checks do not give
a semantics to arbitrary Rust source or validate a compiler.
-/

@[expose] public section
namespace RegexRel.SourceMatch

open MatchRelA1MirCaptured MatchRelA1MirDecode

namespace Binding

def sourceMethod : String :=
  r#"    pub fn contains(&self, ch: char) -> bool {
        let value = ch as u32;
        let insertion = self
            .intervals
            .partition_point(|interval| interval.start <= value);
        insertion > 0 && self.intervals[insertion - 1].end >= value
    }
"#

def header : String := "    pub fn contains(&self, ch: char) -> bool {"

/-- Entries refer to the exact positions in the pinned source, starting at zero. -/
def sourceLayout (lines : List String) : Prop :=
  lines[4]? = some "pub struct Interval {" ∧
  lines[5]? = some "    pub start: u32," ∧
  lines[6]? = some "    pub end: u32," ∧
  lines[21]? = some "pub struct CharSet {" ∧
  lines[22]? = some "    intervals: Vec<Interval>," ∧
  lines[25]? = some "impl CharSet {" ∧
  lines.count header = 1 ∧
  Artifact.join ((lines.drop 99).take 7) ++ "\n" = sourceMethod

instance (ls : List String) : Decidable (sourceLayout ls) := by
  unfold sourceLayout
  infer_instance

def checkSource (src : ByteArray) : Bool :=
  match String.fromUTF8? src with
  | none => false
  | some s => decide (sourceLayout (Artifact.rows s))

theorem source_checked (src : ByteArray) :
    checkSource src = true ↔ ∃ s : String, src = s.toUTF8 ∧ sourceLayout (Artifact.rows s) := by
  constructor
  · intro h
    by_cases valid : src.IsValidUTF8
    · refine ⟨String.fromUTF8 src valid, rfl, ?_⟩
      simpa only [checkSource, String.fromUTF8?, valid, ↓reduceDIte, decide_eq_true_eq] using h
    · simp [checkSource, String.fromUTF8?, valid] at h
  · rintro ⟨s, rfl, h⟩
    unfold checkSource String.fromUTF8?
    rw [dite_eq_left (show s.toUTF8.IsValidUTF8 from s.isValidUTF8)]
    exact decide_eq_true h

def load (src mir : ByteArray) : Option Lookup :=
  if checkSource src then (Artifact.selectBytes mir).bind Renderer.decode else none

theorem load_iff {src mir : ByteArray} {p : Lookup} :
    load src mir = some p ↔ checkSource src = true ∧
      Artifact.selectBytes mir = some (Renderer.render captured) ∧ p = captured := by
  unfold load
  split
  · rename_i yes
    simp only [yes, true_and, Option.bind_eq_some_iff, Renderer.decode_iff]
    constructor
    · rintro ⟨_, hs, rfl, hp⟩
      exact ⟨hs, hp⟩
    · rintro ⟨hs, hp⟩
      exact ⟨_, hs, rfl, hp⟩
  · rename_i no
    simp [no]

theorem closed_on_mismatch {src mir : ByteArray}
    (bad : checkSource src ≠ true ∨
      Artifact.selectBytes mir ≠ some (Renderer.render captured)) :
    load src mir = none := by
  cases h : load src mir with
  | none => rfl
  | some p =>
    obtain ⟨hs, hm, _⟩ := load_iff.mp h
    exact (bad.elim (· hs) (· hm)).elim

end Binding

/-- The selected caller and callee are adjacent at these exact bytes and
each signature occurs once. The claim only concerns the checked portion
of the files. Whole-file identity is verified separately by the pin check. -/
theorem lookup_body_identity {src mir : ByteArray} {p : Lookup}
    (ok : Binding.load src mir = some p) :
    (∃ s : String, src = s.toUTF8 ∧ Binding.sourceLayout (Artifact.rows s)) ∧
    (∃ t : String, mir = t.toUTF8 ∧
      (Artifact.rows t).count Artifact.methodHeader = 1 ∧
      (Artifact.rows t).count Artifact.closureHeader = 1) ∧
    (∃ pre post : ByteArray, mir = pre ++ (Renderer.render p).1.toUTF8 ++
      "\n".toUTF8 ++ (Renderer.render p).2.toUTF8 ++ post) ∧
    p = captured := by
  obtain ⟨hs, hm, rfl⟩ := Binding.load_iff.mp ok
  obtain ⟨t, ht, sel⟩ := Artifact.selectBytes_iff.mp hm
  obtain ⟨m, c, _⟩ := Artifact.select_unique sel
  exact ⟨(Binding.source_checked src).mp hs, ⟨t, ht, m, c⟩, Artifact.selectBytes_exact hm, rfl⟩

end RegexRel.SourceMatch
