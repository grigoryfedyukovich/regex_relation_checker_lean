module

public import RegexRel.MatchRelA4NumericWidths

@[expose] public section
namespace RegexRel.MatchRelA4TimingDisplay

open MatchJSON (Text lit dec sum)
open MatchRelA4CliJson (Failure pinnedJson runPatch runPatches)

abbrev Display128 := BitVec 128 → Text

/-- The pinned CLI's patch formats precisely these four typed values.
    They are produced before the find and checked replace_range sequence. -/
def PatchReads (reply : MatchCLI.Reply) : List Nat :=
  let metrics := MatchText.metrics reply
  let phases := metrics.2.1
  [0, metrics.2.2, sum phases 0, sum phases metrics.2.2]

/-- Successful decimal Display at the exact arguments of the invocation.
    The pinned Rust sysroot's formatter implementation is external here. -/
def DisplayContract (display : Display128) (reply : MatchCLI.Reply) : Prop :=
  ∀ n ∈ PatchReads reply, display (BitVec.ofNat 128 n) = dec n

def renderedPatch (display : Display128) (field : String) (old new : Nat) (draft : Text) :
    Except Failure Text :=
  let marker := MatchJSON.marker (lit field)
  let target := marker ++ display (BitVec.ofNat 128 old)
  let replacement := marker ++ display (BitVec.ofNat 128 new)
  match MatchJSON.patch target replacement draft with
  | none => .error (.missingField field)
  | some patched => .ok patched

def renderedTimingPatches (display : Display128) (reply : MatchCLI.Reply) (draft : Text) :
    Except Failure Text :=
  let metrics := MatchText.metrics reply
  let phases := metrics.2.1
  let current := metrics.2.2
  do
    let first ← renderedPatch display pinnedJson.renderingKey 0 current draft
    renderedPatch display pinnedJson.totalKey (sum phases 0) (sum phases current) first

theorem display_read_width (reply : MatchCLI.Reply) (finished : MatchCLI.FitsTime (.result reply)) :
    ∀ n ∈ PatchReads reply, (BitVec.ofNat 128 n).toNat = n := by
  obtain ⟨h0, hr, hp, ht⟩ := MatchRelA4NumericWidths.patch_casts_fit reply finished
  simp only [PatchReads, List.mem_cons, List.mem_nil_iff, or_false]
  rintro n (rfl | rfl | rfl | rfl)
  · exact h0
  · exact hr
  · exact hp
  · exact ht

theorem patch_display_only_reads_four (display : Display128) (reply : MatchCLI.Reply)
    (draft : Text) (project : DisplayContract display reply) :
    renderedTimingPatches display reply draft =
      runPatches pinnedJson 0 (MatchText.metrics reply).2.2
        (sum (MatchText.metrics reply).2.1 0)
        (sum (MatchText.metrics reply).2.1 (MatchText.metrics reply).2.2) draft := by
  have oldRender := project 0 (by simp [PatchReads])
  have newRender := project (MatchText.metrics reply).2.2 (by simp [PatchReads])
  have oldTotal := project (sum (MatchText.metrics reply).2.1 0) (by simp [PatchReads])
  have newTotal := project (sum (MatchText.metrics reply).2.1 (MatchText.metrics reply).2.2)
    (by simp [PatchReads])
  simp only [renderedTimingPatches, renderedPatch, oldRender, newRender, oldTotal, newTotal,
    runPatches, runPatch, MatchJSON.replaceNumber]
  rfl

/-- Swapping in the checked decimal writer on exactly those inputs satisfies
    the contract and yields the same two patches, whether a field is found
    or a structured missing-field error is returned. -/
theorem verified_decimal_patch_refines (reply : MatchCLI.Reply)
    (finished : MatchCLI.FitsTime (.result reply)) (draft : Text) :
    renderedTimingPatches (fun word => MatchRelA4Numeric.u128Digits MatchRelA4Numeric.pinned word.toNat)
      reply draft =
      runPatches pinnedJson 0 (MatchText.metrics reply).2.2
        (sum (MatchText.metrics reply).2.1 0)
        (sum (MatchText.metrics reply).2.1 (MatchText.metrics reply).2.2) draft := by
  apply patch_display_only_reads_four
  intro n h
  change MatchRelA4Numeric.u128Digits MatchRelA4Numeric.pinned (BitVec.ofNat 128 n).toNat = _
  rw [MatchRelA4Numeric.u128_digits_exact _ (BitVec.isLt _), display_read_width reply finished n h]

end RegexRel.MatchRelA4TimingDisplay
