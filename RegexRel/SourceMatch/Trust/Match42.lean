module

public import RegexRel.SourceMatch.Trust.RunInventory
public import RegexRel.SourceMatch.Trust.RunCertificate
public import RegexRel.SourceMatch.Trust.Reach

/-! The default forward library Match entry. The call graph and the
execution use one certificate for the same compiler capture. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.Match42

open MatchRelG3RawNfa (NativeConfig)
open LiveBuild (FirstDenial)

variable {files : PublicPin.Files}

def Coverage (files : PublicPin.Files) : Prop :=
  (∀ first, Reach.Reached first →
    ∃ text b, files.nfa.mir = text.toUTF8 ∧ Reach.bodyAt Reach.image first = some b ∧
      PublicPin.Bound b (Artifact.rows text)) ∧
  (∀ first b target, Reach.Reached first → Reach.bodyAt Reach.image first = some b →
    target ∈ Reach.bodyCallees b →
      (∃ next text callee, target = .body next ∧ files.nfa.mir = text.toUTF8 ∧
        Reach.bodyAt Reach.image next = some callee ∧ PublicPin.Bound callee (Artifact.rows text)) ∨
      target ∈ Reach.library)

theorem coverage (c : Certificate files) : Coverage files := by
  obtain ⟨lookup,loaded⟩ := FrameMatch.fix04_loaded c.live.parser.frame
  let graph : Reach.Certificate files := ⟨lookup,loaded,c.additional⟩
  exact ⟨fun _ reached => graph.reached_body reached,
    fun _ _ _ reached body call => graph.call_covered reached body call⟩

/-- Each canonical invocation either stops at the first denied request
with its live owners, or pays the entire schedule and returns a decision.
The proof derives the domain for the worker from this invocation. -/
theorem complete (c : Certificate files) {cfg : NativeConfig} {text input : String}
    {time : Public.Time} (scope : Scope.Canonical cfg [text,input])
    (clock : time.Valid input.length) (limits : Site → Nat) (bytes : Nat) :
    Coverage files ∧
    ((∃ paid cut, run c.live limits bytes time cfg text input = ⟨paid,.error (.denied cut)⟩ ∧
      FirstDenial (denied cfg limits bytes) (reference c.live bytes time cfg text input) paid cut ∧
      LiveOwners c.live limits bytes cfg text paid cut ∧
      AtCut (policy cfg bytes) text paid cut) ∨
    (∃ reply, run c.live limits bytes time cfg text input =
        ⟨reference c.live bytes time cfg text input,.ok reply⟩ ∧
      (∀ cut ∈ reference c.live bytes time cfg text input, denied cfg limits bytes cut = false) ∧
      Decision cfg text input time reply)) := by
    refine ⟨coverage c,?_⟩
    rcases execution c.live scope clock limits bytes with ⟨paid,cut,ran,first,owners⟩ | ok
    · have width : text.utf8ByteSize < 2^64 :=
        Nat.lt_of_le_of_lt (scope.bytes text (by simp)) (by decide)
      exact .inl ⟨paid,cut,ran,first,owners,inventory_exact _ _ _ _ _ width owners⟩
    · exact .inr ok

end RegexRel.SourceMatch.Trust.Match42
